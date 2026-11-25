import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.IrisWP.ITreeRefRules
import LeanDev.PL.Compilation
import LeanDev.Translation.Syntax

/-!
# Pure Static Call-Spec & Stack-Layout Infrastructure (`PureCallSpecFacts`)

`StepEval`-free, `StateWF`-free, `OwnVal`-free pure structural lemmas for:
1. `PL.compileFunDecl`, `InitSym`, and `initDataEnv` stack layout and variable distinctness.
2. `WellTypedArg`, `ProjOutput`, `ProjOutputList`, `InitExtern`, `InitExternList`,
   `ProjInput`, and `ProjInputs` size, loan-freedom, and `mutBorrowTysAt` structure.
3. `FinalSym` and `InstSig` pure state, abstraction, and freshness structure.
4. `BorrowChecksSem` / `BorrowChecksITree` region-parameter compatibility for modular calls.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-! ## 1. `PL.compileFunDecl` & `InitSym` Stack Layout -/

theorem State.bindVars_apply_of_not_mem (Ω : State) (bs : List (LLBC.Var × Val))
    {id : Ident} (hnot : ∀ p ∈ bs, id ≠ .var p.1) :
    (Ω.bindVars bs) id = Ω id := by
  induction bs generalizing Ω with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    have hne : (id == .var x) = Bool.false :=
      beq_false_of_ne (hnot (x, v) (.head _))
    dsimp [State.bindVars]
    rw [ih _ (fun q hq => hnot q (.tail _ hq)), State.set_apply, hne]
    rfl

theorem State.bindVars_apply_mem (Ω : State) (bs : List (LLBC.Var × Val))
    (hnodup : (bs.map Prod.fst).Nodup) {x : LLBC.Var} {v : Val}
    (hmem : (x, v) ∈ bs) :
    (Ω.bindVars bs) (.var x) = some v := by
  induction bs generalizing Ω with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨y, w⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hy_not, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      dsimp [State.bindVars]
      rw [State.bindVars_apply_of_not_mem _ rest (fun q hq h => hy_not (by
        have heq_x : x = q.1 := by injection h
        exact heq_x ▸ List.mem_map_of_mem hq)), State.set_apply]
      simp
    · exact ih _ hnodup_rest hrest

theorem State.bindBotVars_apply_of_not_mem (Ω : State) (vs : List (LLBC.Var × Ty))
    {id : Ident} (hnot : ∀ p ∈ vs, id ≠ .var p.1) :
    (Ω.bindBotVars vs) id = Ω id := by
  induction vs generalizing Ω with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, τ⟩
    have hne : (id == .var x) = Bool.false :=
      beq_false_of_ne (hnot (x, τ) (.head _))
    dsimp [State.bindBotVars]
    rw [ih _ (fun q hq => hnot q (.tail _ hq)), State.set_apply, hne]
    rfl

theorem State.bindBotVars_apply_mem (Ω : State) (vs : List (LLBC.Var × Ty))
    (hnodup : (vs.map Prod.fst).Nodup) {x : LLBC.Var} {τ : Ty}
    (hmem : (x, τ) ∈ vs) :
    (Ω.bindBotVars vs) (.var x) = some (.bot τ) := by
  induction vs generalizing Ω with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨y, σ⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hy_not, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      dsimp [State.bindBotVars]
      rw [State.bindBotVars_apply_of_not_mem _ rest (fun q hq h => hy_not (by
        have heq_x : x = q.1 := by injection h
        exact heq_x ▸ List.mem_map_of_mem hq)), State.set_apply]
      simp
    · exact ih _ hnodup_rest hrest

theorem ProjOutputList.length_eq {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    vs.length = τs.length := by
  induction h <;> simp [*]

theorem InitSym.params_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    paramVals.length = fd.params.length := by
  cases hinit with
  | mk _ _ _ hparams _ _ _ _ =>
    simpa [List.length_map] using ProjOutputList.length_eq hparams

theorem InitSym.regions_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    absIds.length = fd.regions.length := by
  cases hinit with | mk h _ _ _ _ _ _ _ => exact h

theorem InitSym.nodup_absIds {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) : absIds.Nodup := by
  cases hinit with | mk _ h _ _ _ _ _ _ => exact h

theorem InitSym.nodup_regions {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) : fd.regions.Nodup := by
  cases hinit with | mk _ _ _ _ _ _ _ h => exact h

theorem InitSym.nodup_vars {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by
  cases hinit with | mk _ _ _ _ _ _ h _ => exact h

private theorem map_fst_zip_eq_left {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact congrArg (x :: ·) (map_fst_zip_eq_left (Nat.succ.inj h))

theorem InitSym.bindVars_lookup? {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) {x : LLBC.Var} {v : Val}
    (hmem : (x, v) ∈ (fd.params.map Prod.fst).zip paramVals) :
    Ω₀ (.var x) = some v := by
  have hlen : (fd.params.map Prod.fst).length = paramVals.length := by
    rw [List.length_map, InitSym.params_length hinit]
  have hnd := InitSym.nodup_vars hinit
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
  rcases hnd with ⟨⟨hret_p, hret_l⟩, hp_nd, _, hdisj_pl⟩
  have hx_p : x ∈ fd.params.map Prod.fst := (List.of_mem_zip hmem).1
  have hx_ret : x ≠ fd.retVar := fun h => hret_p (h ▸ hx_p)
  have hx_l : x ∉ fd.locals.map Prod.fst := fun h => hdisj_pl x hx_p x h rfl
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hx_ret (by injection h))
  cases hinit with
  | mk _ _ _ _ _ _ _ _ =>
    simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
      Bool.false_eq_true, ↓reduceIte]
    rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
      hx_l (by cases h; exact List.mem_map_of_mem hq))]
    refine State.bindVars_apply_mem _ _ ?_ hmem
    rw [map_fst_zip_eq_left hlen]
    exact hp_nd

theorem InitSym.bindBotVars_lookup? {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) {x : LLBC.Var} {τ : Ty}
    (hmem : (x, τ) ∈ fd.locals) :
    Ω₀ (.var x) = some (.bot τ) := by
  have hnd := InitSym.nodup_vars hinit
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
  rcases hnd with ⟨⟨_, hret_l⟩, _, hl_nd, _⟩
  have hx_l : x ∈ fd.locals.map Prod.fst := List.mem_map_of_mem hmem
  have hx_ret : x ≠ fd.retVar := fun h => hret_l (h ▸ hx_l)
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hx_ret (by injection h))
  cases hinit with
  | mk _ _ _ _ _ _ _ _ =>
    simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
      Bool.false_eq_true, ↓reduceIte]
    exact State.bindBotVars_apply_mem _ _ hl_nd hmem

theorem InitSym.lookup?_retVar {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    Ω₀ (.var fd.retVar) = some (.bot fd.retTy) := by
  cases hinit; simp [FunDecl.initSymState]

theorem InitSym.lookup?_other {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) {x : LLBC.Var}
    (hret : x ≠ fd.retVar) (hp : x ∉ fd.params.map Prod.fst) (hl : x ∉ fd.locals.map Prod.fst) :
    Ω₀ (.var x) = none := by
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hret (by injection h))
  cases hinit
  simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
    Bool.false_eq_true, ↓reduceIte]
  rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
    hl (by cases h; exact List.mem_map_of_mem hq)),
    State.bindVars_apply_of_not_mem _ _ (fun q hq h =>
      hp (by cases h; exact (List.of_mem_zip hq).1))]
  rfl

theorem InitSym.lookup?_unnamed_none {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) (u : Unnamed) :
    Ω₀ (.unnamed u) = none := by
  cases hinit
  simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply]
  have hret : (Ident.unnamed u == Ident.var fd.retVar) = Bool.false := rfl
  rw [hret, State.bindBotVars_apply_of_not_mem _ _ (fun _ _ h => by cases h),
    State.bindVars_apply_of_not_mem _ _ (fun _ _ h => by cases h)]
  rfl

theorem InitSym.nodup_params_ret_locals {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    (fd.params.map Prod.fst ++ fd.retVar :: fd.locals.map Prod.fst).Nodup := by
  have hnd := InitSym.nodup_vars hinit
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd ⊢
  rcases hnd with ⟨⟨hret_p, hret_l⟩, hp_nd, hl_nd, hdisj⟩
  refine ⟨hp_nd, ⟨hret_l, hl_nd⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb_l
  · exact fun heq => hret_p (heq ▸ ha)
  · exact hdisj a ha b hb_l

theorem InitSym.nodup_plCompileFunDecl_ofSymbolic {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    (PL.compileFunDecl (ofSymbolicFunDecl fd)).params.length = paramVals.length ∧
    (PL.compileFunDecl (ofSymbolicFunDecl fd)).locals.length = fd.locals.length ∧
    ((PL.compileFunDecl (ofSymbolicFunDecl fd)).params ++
      (PL.compileFunDecl (ofSymbolicFunDecl fd)).retVar ::
        (PL.compileFunDecl (ofSymbolicFunDecl fd)).locals.map Prod.fst).Nodup := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PL.compileFunDecl, ofSymbolicFunDecl, InitSym.params_length hinit]
  · simp [PL.compileFunDecl, ofSymbolicFunDecl]
  · simpa [PL.compileFunDecl, PL.compileVarDecl, ofSymbolicFunDecl, ofSymbolicVarTy,
      List.map_map, Function.comp_def] using InitSym.nodup_params_ret_locals hinit

theorem InitSym.nodup_plCompileFunDecl {fd : LLBC.FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀) :
    (PL.compileFunDecl fd).params.length = paramVals.length ∧
    (PL.compileFunDecl fd).locals.length = fd.locals.length ∧
    ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar ::
        (PL.compileFunDecl fd).locals.map Prod.fst).Nodup := by
  have h := InitSym.nodup_plCompileFunDecl_ofSymbolic hinit
  simp only [ofSymbolicFunDecl_toSymbolicFunDecl] at h
  simpa [toSymbolicFunDecl] using h

def initDataEnv (fd : FunDecl) (argDVs : List DataVal) : DataEnv :=
  ((fd.params.map Prod.fst).zip argDVs).foldl
    (fun acc (x, dv) => acc.set (.prog x) dv) DataEnv.empty

private theorem lookup?_foldl_set (ρ : DataEnv) (bs : List (LLBC.Var × DataVal)) {y : VarKey}
    (hy : ∀ p ∈ bs, y ≠ .prog p.1) :
    (bs.foldl (fun acc (x, dv) => acc.set (.prog x) dv) ρ).lookup? y = ρ.lookup? y := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, dv⟩
    have hne : y ≠ .prog x := hy (x, dv) (.head _)
    exact (ih _ (fun p hp => hy p (.tail _ hp))).trans (by simp [DataEnv.lookup?_set, hne])

theorem initDataEnv_lookup?_of_ne_prog (fd : FunDecl) (argDVs : List DataVal)
    {y : VarKey} (hy : ∀ x, y ≠ .prog x) :
    (initDataEnv fd argDVs).lookup? y = none :=
  lookup?_foldl_set DataEnv.empty _ (fun p _ => hy p.1)

private theorem forall₂_of_map_left_inv {α β γ : Type} {f : α → β} {R : β → γ → Prop}
    {xs : List α} {ys : List γ} (h : List.Forall₂ R (xs.map f) ys) :
    List.Forall₂ (fun a c => R (f a) c) xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih => cases h with | cons hx hrest => exact .cons hx (ih hrest)

private theorem forall₂_lookup?_foldl_set_of_nodup :
    ∀ (ρ : DataEnv) {xs : List LLBC.Var} {vs : List DataVal},
      xs.Nodup → xs.length = vs.length →
      List.Forall₂ (fun x v =>
        ((xs.zip vs).foldl (fun acc (k, dv) => acc.set (.prog k) dv) ρ).lookup? (.prog x) = some v)
        xs vs
  | _, [], [], _, _ => .nil
  | ρ, x :: xs, v :: vs, hnd, hlen => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.foldl_cons]
    constructor
    · rw [lookup?_foldl_set _ _ (fun p hp h => by
        cases h
        exact hnd.1 (List.of_mem_zip hp).1)]
      simp [DataEnv.lookup?_set]
    · exact forall₂_lookup?_foldl_set_of_nodup _ hnd.2 (Nat.succ.inj hlen)

theorem initDataEnv_lookup?_params {fd : FunDecl} {argDVs : List DataVal}
    (hnodup : (fd.params.map Prod.fst).Nodup) (hlen : argDVs.length = fd.params.length) :
    List.Forall₂ (fun p dv => (initDataEnv fd argDVs).lookup? (.prog p.1) = some dv)
      fd.params argDVs := by
  have hlen' : (fd.params.map Prod.fst).length = argDVs.length := by
    rw [List.length_map, hlen]
  exact forall₂_of_map_left_inv (forall₂_lookup?_foldl_set_of_nodup DataEnv.empty hnodup hlen')

/-! ## 2. `WellTypedArg`, `ProjOutput`, `InitExtern`, and `ProjInput` Pure Structure -/

def tyNoNestedRef : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .adt _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tyNoNestedRef τ₀ && tyNoNestedRef τ₁
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => !τ.hasBorrows

theorem tyNoNestedRef_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    tyNoNestedRef τ = Bool.true := by
  induction τ <;> simp_all [Ty.hasBorrows, tyNoNestedRef]

theorem WellTypedArg.noNestedRef {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : tyNoNestedRef τ = Bool.true := by
  induction h with
  | symbolic hnoBor _ _ _ => exact tyNoNestedRef_of_hasBorrows_false hnoBor
  | pair _ _ ih₀ ih₁ => simp [tyNoNestedRef, ih₀, ih₁]
  | shared _ hnoBor _ _ _ _ | «mut» _ hnoBor _ _ _ => simp [tyNoNestedRef, hnoBor]

theorem ProjOutput.isBot_false {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    v_out.isBot = Bool.false := by
  cases h <;> rfl

def valAllSymTys : Val → List (SymId × Ty)
  | .sym σ τ => [(σ, τ)]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllSymTys v
  | .pair v₀ v₁ => valAllSymTys v₀ ++ valAllSymTys v₁
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => []

theorem ProjOutput.vals_in_abs {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    ∀ ρ, ∀ w ∈ A_out ρ,
      (∃ ℓ σ τ', w = .loanShr ℓ (.sym σ τ') ∧ τ'.hasBorrows = Bool.false ∧
        Ω.FreshLoan ℓ ∧ Ω.FreshSym σ) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | symbolic => intro _ _ hw; cases hw
  | pair _ _ _ ih₀ ih₁ =>
    intro ρ w hw
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ih₀ ρ w hw₀
    · exact ih₁ ρ w hw₁
  | @shared ρ₀ τ₀ σ₀ ℓ₀ hnoBor hfs hfl =>
    intro ρ w hw
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      exact Or.inl ⟨ℓ₀, σ₀, τ₀, hw, hnoBor, hfl, hfs⟩
    · simp [hρ] at hw
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ hnoBor _ hfl =>
    intro ρ w hw
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      exact Or.inr ⟨ℓ₀, τ₀, hw, hnoBor, hfl⟩
    · simp [hρ] at hw

theorem Ty.mutBorrowDataTysAt_eq_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.mutBorrowDataTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasBorrows, Ty.mutBorrowDataTysAt]

theorem Ty.mutBorrowDataTysAt_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) : τ.mutBorrowDataTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasMutBorrows, Ty.mutBorrowDataTysAt]

theorem Ty.mutBorrowDataTysAt_eq_nil_of_containsRegion_false {ρ : RegionVar} {τ : Ty}
    (h : τ.containsRegion ρ = Bool.false) : τ.mutBorrowDataTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.mutBorrowDataTysAt, ih₀ h.1, ih₁ h.2]
  | ref _ τ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    exact ih h.2
  | refMut _ τ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [Ty.mutBorrowDataTysAt, beq_false_of_ne h.1.symm, ih h.2]
  | unsafeCell _ ih => exact ih h

theorem ProjOutput.activeBorrowsMutData_nil {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) (ρ : RegionVar) :
    (A_out ρ).flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | symbolic => rfl
  | pair _ _ _ ih₀ ih₁ => simp [ih₀, ih₁]
  | @shared ρ₀ _ _ _ _ _ _ => by_cases hρ : ρ == ρ₀ <;> simp [hρ, Val.activeBorrowsMutData]
  | @«mut» ρ₀ _ _ _ _ _ _ => by_cases hρ : ρ == ρ₀ <;> simp [hρ, Val.activeBorrowsMutData]

theorem ProjOutput.freshLoan {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (h : ProjOutput Ω τ v_out A_out) {ℓ : Loan}
    (hc : v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ) :
    Ω.FreshLoan ℓ := by
  induction h with
  | symbolic => rcases hc with hc | ⟨_, _, ⟨⟩, _⟩; simp [Val.containsLoan] at hc
  | pair _ _ _ ih₀ ih₁ =>
    rcases hc with hc | ⟨ρ, w, hw, hc⟩
    · simp only [Val.containsLoan, Bool.or_eq_true] at hc
      exact hc.elim (fun h => ih₀ (Or.inl h)) (fun h => ih₁ (Or.inl h))
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hc⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hc⟩)
  | @shared ρ₀ _ _ ℓ₀ _ _ hfl =>
    rcases hc with hc | ⟨ρ', w, hw, hc⟩
    · simp only [Val.containsLoan, beq_iff_eq] at hc; exact hc ▸ hfl
    · by_cases hρ : ρ' == ρ₀
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hc; exact hc ▸ hfl
      · simp [hρ] at hw
  | @«mut» ρ₀ _ _ ℓ₀ _ _ hfl =>
    rcases hc with hc | ⟨ρ', w, hw, hc⟩
    · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hc; exact hc ▸ hfl
    · by_cases hρ : ρ' == ρ₀
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp only [Val.containsLoan, beq_iff_eq] at hc; exact hc ▸ hfl
      · simp [hρ] at hw

theorem ProjOutput.freshSym {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (h : ProjOutput Ω τ v_out A_out) {σ : SymId}
    (hc : v_out.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out σ) :
    Ω.FreshSym σ := by
  induction h with
  | symbolic _ hfs =>
    rcases hc with hc | ⟨_, _, ⟨⟩, _⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
  | pair _ _ _ ih₀ ih₁ =>
    rcases hc with hc | ⟨ρ, w, hw, hc⟩
    · simp only [Val.containsSym, Bool.or_eq_true] at hc
      exact hc.elim (fun h => ih₀ (Or.inl h)) (fun h => ih₁ (Or.inl h))
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hc⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hc⟩)
  | @shared ρ₀ _ σ₀ _ _ hfs _ =>
    rcases hc with hc | ⟨ρ', w, hw, hc⟩
    · simp [Val.containsSym] at hc
    · by_cases hρ : ρ' == ρ₀
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
      · simp [hρ] at hw
  | @«mut» ρ₀ _ σ₀ _ _ hfs _ =>
    rcases hc with hc | ⟨ρ', w, hw, hc⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
    · by_cases hρ : ρ' == ρ₀
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp [Val.containsSym] at hc
      · simp [hρ] at hw

theorem ProjInput.vals_in_abs {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (h : ProjInput ρ v τ v') :
    ∀ u ∈ v'.flattenProjInput,
      (∃ ℓ τ', u = .borrowShr ℓ τ' ∧ τ'.hasBorrows = Bool.false) ∨
      (∃ ℓ τ', u = .borrowMut ℓ (.ignored τ')) := by
  induction h with
  | ignore => intro _ hu; simp [Val.flattenProjInput] at hu
  | pair _ _ ih₀ ih₁ =>
    intro u hu; simp only [Val.flattenProjInput, List.mem_append] at hu
    exact hu.elim (ih₀ u) (ih₁ u)
  | @shared ℓ₀ τ₀ hnoBor =>
    intro u hu; simp only [Val.flattenProjInput, List.mem_singleton] at hu
    exact Or.inl ⟨ℓ₀, τ₀, hu, hnoBor⟩
  | @«mut» ℓ₀ _ τ₀ _ =>
    intro u hu; simp only [Val.flattenProjInput, List.mem_singleton] at hu
    exact Or.inr ⟨ℓ₀, τ₀, hu⟩

theorem ProjInput.activeBorrowsMutData_tys {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (hnn : tyNoNestedRef τ = Bool.true) (h : ProjInput ρ v τ v') :
    (v'.flattenProjInput.flatMap Val.activeBorrowsMutData).map Prod.snd = τ.mutBorrowDataTysAt ρ := by
  induction h with
  | ignore hnoReg =>
    simp [Val.flattenProjInput, Ty.mutBorrowDataTysAt_eq_nil_of_containsRegion_false hnoReg]
  | pair _ _ ih₀ ih₁ =>
    simp only [tyNoNestedRef, Bool.and_eq_true] at hnn
    simp [Val.flattenProjInput, Ty.mutBorrowDataTysAt, ih₀ hnn.1, ih₁ hnn.2]
  | shared hnoBor =>
    simp [Val.flattenProjInput, Val.activeBorrowsMutData, Ty.mutBorrowDataTysAt,
      Ty.mutBorrowDataTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | «mut» _ =>
    simp only [tyNoNestedRef, Bool.not_eq_true'] at hnn
    simp [Val.flattenProjInput, Val.activeBorrowsMutData, Val.ty, Ty.mutBorrowDataTysAt,
      Ty.mutBorrowDataTysAt_eq_nil_of_hasBorrows_false ρ hnn]

theorem ProjInputs.vals_in_abs {ρ : RegionVar} {vs : List Val} {τs : List Ty} {vs' : List Val}
    (h : ProjInputs ρ vs τs vs') :
    ∀ u ∈ vs'.flatMap Val.flattenProjInput,
      (∃ ℓ τ', u = .borrowShr ℓ τ' ∧ τ'.hasBorrows = Bool.false) ∨
      (∃ ℓ τ', u = .borrowMut ℓ (.ignored τ')) := by
  induction h with
  | nil => intro _ hu; cases hu
  | cons hh _ ih =>
    intro u hu; simp only [List.flatMap_cons, List.mem_append] at hu
    exact hu.elim (ProjInput.vals_in_abs hh u) (ih u)

theorem ProjInputs.activeBorrowsMutData_tys {Ω : State} {regions : List RegionVar}
    {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (htyped : List.Forall₂ (WellTypedArg Ω regions) vs τs)
    (h : ProjInputs ρ vs τs vs') :
    ((vs'.flatMap Val.flattenProjInput).flatMap Val.activeBorrowsMutData).map Prod.snd =
      τs.flatMap (fun τ => τ.mutBorrowDataTysAt ρ) := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    cases htyped with
    | cons harg htl =>
      simp [ProjInput.activeBorrowsMutData_tys (WellTypedArg.noNestedRef harg) hh, ih htl]

/-! ## 3. `FinalSym` and `InstSig` Pure Structure -/

@[simp]
theorem FunDecl.finalSymState_abs (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig).abs = A_sig := by
  simp [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty]

@[simp]
theorem FunDecl.finalSymState_retVar (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig) (.var fd.retVar) = some v_out := by
  simp [FunDecl.finalSymState]

theorem FunDecl.finalSymState_param_bot {fd : FunDecl}
    (hnodup : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.params) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig) (.var x) = some (.bot τ) := by
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnodup
  rcases hnodup with ⟨⟨hret_p, _⟩, hp_nd, _, hdisj_pl⟩
  have hx_p : x ∈ fd.params.map Prod.fst := List.mem_map_of_mem hmem
  have hx_ret : x ≠ fd.retVar := fun h => hret_p (h ▸ hx_p)
  have hx_l : x ∉ fd.locals.map Prod.fst := fun h => hdisj_pl x hx_p x h rfl
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hx_ret (by injection h))
  simp only [FunDecl.finalSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
    Bool.false_eq_true, ↓reduceIte]
  rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
    hx_l (by cases h; exact List.mem_map_of_mem hq))]
  exact State.bindBotVars_apply_mem _ _ hp_nd hmem

theorem FunDecl.finalSymState_local_bot {fd : FunDecl}
    (hnodup : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.locals) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig) (.var x) = some (.bot τ) := by
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnodup
  rcases hnodup with ⟨⟨_, hret_l⟩, _, hl_nd, _⟩
  have hx_l : x ∈ fd.locals.map Prod.fst := List.mem_map_of_mem hmem
  have hx_ret : x ≠ fd.retVar := fun h => hret_l (h ▸ hx_l)
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hx_ret (by injection h))
  simp only [FunDecl.finalSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
    Bool.false_eq_true, ↓reduceIte]
  exact State.bindBotVars_apply_mem _ _ hl_nd hmem

theorem FunDecl.finalSymState_other {fd : FunDecl} {x : LLBC.Var}
    (hret : x ≠ fd.retVar) (hp : x ∉ fd.params.map Prod.fst) (hl : x ∉ fd.locals.map Prod.fst)
    (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig) (.var x) = none := by
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hret (by injection h))
  simp only [FunDecl.finalSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
    Bool.false_eq_true, ↓reduceIte]
  rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
    hl (by cases h; exact List.mem_map_of_mem hq)),
    State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
      hp (by cases h; exact List.mem_map_of_mem hq))]
  rfl

theorem FunDecl.finalSymState_unnamed_none (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs)
    (u : Unnamed) :
    (fd.finalSymState v_out A_sig) (.unnamed u) = none := by
  simp only [FunDecl.finalSymState, State.pushAbsList_apply, State.set_apply]
  have hret : (Ident.unnamed u == Ident.var fd.retVar) = Bool.false := rfl
  rw [hret, State.bindBotVars_apply_of_not_mem _ _ (fun _ _ h => by cases h),
    State.bindBotVars_apply_of_not_mem _ _ (fun _ _ h => by cases h)]
  rfl

theorem FinalSym.lookup?_param_bot {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.params) :
    Ω₁ (.var x) = some (.bot τ) := by
  cases hfinal; exact FunDecl.finalSymState_param_bot (InitSym.nodup_vars hinit) hmem _ _

theorem FinalSym.lookup?_local_bot {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.locals) :
    Ω₁ (.var x) = some (.bot τ) := by
  cases hfinal; exact FunDecl.finalSymState_local_bot (InitSym.nodup_vars hinit) hmem _ _

theorem FinalSym.lookup?_unnamed_none {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) (u : Unnamed) :
    Ω₁ (.unnamed u) = none := by
  cases hfinal; exact FunDecl.finalSymState_unnamed_none fd _ _ u

theorem FinalSym.lookup?_other {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) {x : LLBC.Var}
    (hret : x ≠ fd.retVar) (hp : x ∉ fd.params.map Prod.fst) (hl : x ∉ fd.locals.map Prod.fst) :
    Ω₁ (.var x) = none := by
  cases hfinal; exact FunDecl.finalSymState_other hret hp hl _ _

theorem InstSig.abs_nodup {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    (As.map RegionAbs.absId).Nodup := by
  cases hinst with
  | @mk A_in A_out absIds _ hlen hnodupAbs _ _ _ _ _ _ =>
    have hmap : (((absIds.zip regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ],
           vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ } : RegionAbs))).map
        RegionAbs.absId) = absIds := by
      rw [List.map_map]
      exact map_fst_zip_eq_left hlen
    rw [hmap]
    exact hnodupAbs

theorem InstSig.freshAbs {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    ∀ A ∈ As, Ω.FreshAbsId A.absId := by
  cases hinst with
  | mk _ _ hfresh _ _ _ _ _ =>
    intro A hA
    rcases List.mem_map.mp hA with ⟨⟨id, ρ⟩, hz, rfl⟩
    exact hfresh id (List.of_mem_zip hz).1

theorem InstSig.abs_spec {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    ∃ (absIds : List AbsId) (A_in A_out : RegionVar → List Val),
      absIds.length = regions.length ∧ absIds.Nodup ∧
      (∀ id ∈ absIds, Ω.FreshAbsId id) ∧
      List.Forall₂ (WellTypedArg Ω regions) argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputs ρ argVals paramTys (A_in ρ)) ∧
      ProjOutput Ω retTy v_out A_out ∧
      (∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) ∧
      As = (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }) := by
  cases hinst with
  | @mk A_in A_out absIds _ hlen hnd hf ht hin hout _ hdisj =>
    exact ⟨absIds, A_in, A_out, hlen, hnd, hf, ht, hin, hout, hdisj, rfl⟩

/-! ## 4. `BorrowChecksSem` & `BorrowChecksITree` Region Compatibility -/

theorem BorrowChecksSem.fd_sig {E : LeanDev.ITree.Effect} {prog : Prog}
    {fnEnv : FnEnv E} {fd : FunDecl} {fnSem : FnSem E}
    (hbc : BorrowChecksSem prog fnEnv fd fnSem) :
    (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) ∧
    (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) := by
  rcases hbc with ⟨_, _, _, _, _, _, _, _, _, _, hregs_p, hregs_r, _⟩
  exact ⟨hregs_p, hregs_r⟩

theorem BorrowChecksITree.fd_sig {E : LeanDev.ITree.Effect} {prog : Prog}
    {fnEnv : FnEnv E} {fd : FunDecl} {f_lean : FnLean E fd}
    (hbc : BorrowChecksITree prog fnEnv fd f_lean) :
    (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) ∧
    (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) :=
  BorrowChecksSem.fd_sig hbc

end LeanDev.LLBCSharp.IrisWP
