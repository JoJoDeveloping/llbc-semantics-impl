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
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A_out) :
    vs.length = τs.length := by
  induction h <;> simp [*]

theorem InitSym.params_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    paramVals.length = fd.params.length := by
  cases hinit with
  | mk _ _ _ hparams _ _ _ _ _ =>
    simpa [List.length_map] using ProjOutputList.length_eq hparams
  | mkNested _ _ _ _ _ _ hparams _ _ _ _ _ =>
    simpa [List.length_map] using ProjOutputNestedList.length_eq hparams

theorem InitSym.regions_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    absIds.length = fd.regions.length := by
  cases hinit with
  | mk h _ _ _ _ _ _ _ _ => exact h
  | mkNested _ _ h _ _ _ _ _ _ _ _ _ => exact h

theorem InitSym.nodup_absIds {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) : absIds.Nodup := by
  cases hinit with
  | mk _ h _ _ _ _ _ _ _ => exact h
  | mkNested _ _ _ _ h _ _ _ _ _ _ _ => exact (List.nodup_append.mp h).1

theorem InitSym.nodup_regions {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) : fd.regions.Nodup := by
  cases hinit with
  | mk _ _ _ _ _ _ _ _ h => exact h
  | mkNested _ _ _ _ _ _ _ _ _ _ _ h => exact h

theorem InitSym.nodup_vars {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by
  cases hinit with
  | mk _ _ _ _ _ _ _ h _ => exact h
  | mkNested _ _ _ _ _ _ _ _ _ _ h _ => exact h

private theorem map_fst_zip_eq_left {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact congrArg (x :: ·) (map_fst_zip_eq_left (Nat.succ.inj h))

theorem InitSym.bindVars_lookup? {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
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
  cases hinit <;> ·
    simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
      Bool.false_eq_true, ↓reduceIte]
    rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
      hx_l (by cases h; exact List.mem_map_of_mem hq))]
    refine State.bindVars_apply_mem _ _ ?_ hmem
    rw [map_fst_zip_eq_left hlen]
    exact hp_nd

theorem InitSym.bindBotVars_lookup? {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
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
  cases hinit <;> ·
    simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
      Bool.false_eq_true, ↓reduceIte]
    exact State.bindBotVars_apply_mem _ _ hl_nd hmem

theorem InitSym.lookup?_retVar {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    Ω₀ (.var fd.retVar) = some (.bot fd.retTy) := by
  cases hinit <;> simp [FunDecl.initSymState]

theorem InitSym.lookup?_other {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) {x : LLBC.Var}
    (hret : x ≠ fd.retVar) (hp : x ∉ fd.params.map Prod.fst) (hl : x ∉ fd.locals.map Prod.fst) :
    Ω₀ (.var x) = none := by
  have hne_ret : (Ident.var x == Ident.var fd.retVar) = Bool.false :=
    beq_false_of_ne (fun h => hret (by injection h))
  cases hinit <;> ·
    simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply, hne_ret,
      Bool.false_eq_true, ↓reduceIte]
    rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
      hl (by cases h; exact List.mem_map_of_mem hq)),
      State.bindVars_apply_of_not_mem _ _ (fun q hq h =>
        hp (by cases h; exact (List.of_mem_zip hq).1))]
    rfl

theorem InitSym.lookup?_unnamed_none {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) (u : Unnamed) :
    Ω₀ (.unnamed u) = none := by
  cases hinit <;> ·
    simp only [FunDecl.initSymState, State.pushAbsList_apply, State.set_apply]
    have hret : (Ident.unnamed u == Ident.var fd.retVar) = Bool.false := rfl
    rw [hret, State.bindBotVars_apply_of_not_mem _ _ (fun _ _ h => by cases h),
      State.bindVars_apply_of_not_mem _ _ (fun _ _ h => by cases h)]
    rfl

theorem InitSym.nodup_params_ret_locals {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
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
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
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
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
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

theorem Ty.flatMut_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    τ.flatMut = Bool.true := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | unsafeCell _ ih =>
    simp only [Ty.hasBorrows] at h
    simp [Ty.flatMut, h]
  | adt s =>
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

theorem ProjOutput.isBot_false {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) :
    v_out.isBot = Bool.false := by
  cases h <;> rfl

def valAllSymTys : Val → List (SymId × Ty)
  | .sym σ τ | .symB σ τ => [(σ, τ)]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllSymTys v
  | .pair v₀ v₁ => valAllSymTys v₀ ++ valAllSymTys v₁
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => []

theorem ProjOutput.flatMut {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) :
    τ.flatMut = Bool.true := by
  induction h with
  | symbolic hnoBor _ => exact Ty.flatMut_of_hasBorrows_false hnoBor
  | pair _ _ _ ih₀ ih₁ => simp [Ty.flatMut, ih₀, ih₁]
  | shared hflat _ _ => exact hflat
  | sharedUnfold _ hunf _ _ _ => exact Ty.canUnfoldShared_flatMut hunf
  | «mut» hnoBor _ _ => simp [Ty.flatMut, hnoBor]
  | symProj _ hflat _ _ => exact hflat

private theorem ProjOutput.val_activeBorrowsMutData_nil {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out)
    (hnoMut : τ.hasMutBorrows = Bool.false) :
    v_out.activeBorrowsMutData = [] := by
  induction h with
  | symbolic | shared | sharedUnfold | symProj => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [Val.activeBorrowsMutData, ih₀ hnoMut.1, ih₁ hnoMut.2]
  | «mut» _ => simp [Ty.hasMutBorrows] at hnoMut

theorem ProjOutput.vals_in_abs {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) :
    ∀ ρ, ∀ w ∈ (A_out ρ).1,
      (∃ ℓ σ τ', w = .loanShr ℓ (Val.mkSym σ τ') ∧ τ'.flatMut = Bool.true ∧
        Ω.FreshLoan ℓ ∧ Ω.FreshSym σ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω.FreshLoan ℓ ∧
        v_in.isBot = Bool.false ∧ v_in.activeBorrowsMutData = []) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | symbolic => intro _ _ hw; cases hw
  | pair _ _ _ ih₀ ih₁ =>
    intro ρ w hw
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ih₀ ρ w hw₀
    · exact ih₁ ρ w hw₁
  | @shared ρ₀ τ₀ σ₀ ℓ₀ hflat hfs hfl =>
    intro ρ w hw
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      exact Or.inl ⟨ℓ₀, σ₀, τ₀, hw, hflat, hfl, hfs⟩
    · simp [hρ] at hw
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in _ hunf hfl hinner _ ih =>
    intro ρ w hw
    rcases List.mem_append.mp hw with hw_hd | hw_in
    · split at hw_hd
      · simp only [List.mem_singleton] at hw_hd
        exact Or.inr (Or.inl ⟨ℓ₀, v_in, hw_hd, hfl, ProjOutput.isBot_false hinner,
          ProjOutput.val_activeBorrowsMutData_nil hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)⟩)
      · cases hw_hd
    · exact ih ρ w hw_in
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ hnoBor _ hfl =>
    intro ρ w hw
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      exact Or.inr (Or.inr ⟨ℓ₀, τ₀, hw, hnoBor, hfl⟩)
    · simp [hρ] at hw
  | symProj =>
    intro ρ w hw
    dsimp only at hw
    split at hw <;> cases hw

theorem ProjOutput.projs_in_abs {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) :
    ∀ ρ, ∀ p ∈ (A_out ρ).2,
      ∃ σ τ', p = .projLoans σ τ' [ρ] ∧ τ'.hasBorrows = Bool.true ∧
        τ'.flatMut = Bool.true ∧ τ'.containsRegion ρ = Bool.true ∧ Ω.FreshSym σ := by
  induction h with
  | symbolic | shared | «mut» => intro _ _ hp; cases hp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    intro ρ p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ ρ p hp₀
    · exact ih₁ ρ p hp₁
  | @symProj τ₀ σ₀ hbor hflat hfresh _ =>
    intro ρ p hp
    dsimp only at hp
    split at hp
    · rename_i hreg
      simp only [List.mem_singleton] at hp
      exact ⟨σ₀, τ₀, hp, hbor, hflat, hreg, hfresh⟩
    · cases hp

private theorem foldl_combinePairBackTy_eq_none {R : List RegionVar} {name : LLBC.AdtName}
    {rs : List RegionVar} {bms : List (Option LLBC.ModelTy)}
    (hno : ∀ p ∈ rs.zip bms, p.2.isSome = Bool.true → R.contains p.1 = Bool.false) :
    (rs.zip bms).foldl (fun acc x =>
      match x.2 with
      | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
      | none => acc) none = none := by
  suffices h : ∀ (acc : Option DataTy) (xs : List (RegionVar × Option LLBC.ModelTy)),
      (∀ p ∈ xs, p.2.isSome = Bool.true → R.contains p.1 = Bool.false) →
      xs.foldl (fun acc x =>
        match x.2 with
        | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) acc = acc from h none (rs.zip bms) hno
  intro acc xs hxs
  induction xs generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ρ, bm⟩
    cases bm with
    | none => exact ih acc (fun p hp => hxs p (.tail _ hp))
    | some m =>
      have hfalse := hxs (ρ, some m) (.head _) rfl
      simp only [List.foldl_cons, hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ih acc (fun p hp => hxs p (.tail _ hp))

private theorem giveBackDataTyLLBC_eq_none_of_noReg (R : List RegionVar) :
    ∀ (τ : LLBC.Ty), (∀ ρ ∈ R, τ.containsRegion ρ = Bool.false) → giveBackDataTyLLBC? R τ = none :=
  @LLBC.Ty.rec
    (motive_1 := fun τs => (∀ ρ ∈ R, τs.containsRegion ρ = Bool.false) → giveBackDataTyList? R τs = none)
    (motive_2 := fun s => (∀ ρ ∈ R, s.containsRegion ρ = Bool.false) → combineAdtBackTys R s = none)
    (motive_3 := fun τ => (∀ ρ ∈ R, τ.containsRegion ρ = Bool.false) → giveBackDataTyLLBC? R τ = none)
    (fun _ => rfl)
    (fun τ τs ih₀ ih₁ h => by
      have h₀ : ∀ ρ ∈ R, τ.containsRegion ρ = Bool.false := fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.TyList.containsRegion] at this; exact this.1
      have h₁ : ∀ ρ ∈ R, τs.containsRegion ρ = Bool.false := fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.TyList.containsRegion] at this; exact this.2
      simp [giveBackDataTyList?, ih₀ h₀, ih₁ h₁, combinePairBackTy])
    (fun name args _ _ _ rs bms ih h => by
      have hargs : ∀ ρ ∈ R, args.containsRegion ρ = Bool.false := fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.AdtSpec.containsRegion] at this; exact this.2
      have hreg := foldl_combinePairBackTy_eq_none (R := R) (name := name) (rs := rs) (bms := bms)
        (fun p hp _ => Bool.eq_false_iff.mpr fun hm => by
          have := h p.1 (List.contains_iff_mem.mp hm)
          simp only [LLBC.AdtSpec.containsRegion, Bool.or_eq_false_iff] at this
          have h1 : rs.contains p.1 = Bool.true := List.contains_iff_mem.mpr (List.of_mem_zip hp).1
          rw [this.1] at h1; cases h1)
      simp only [combineAdtBackTys]
      have h1 : combinePairBackTy ((rs.zip bms).foldl (fun acc x =>
          match x.2 with
          | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) none) (giveBackDataTyList? R args) =
          combinePairBackTy none (giveBackDataTyList? R args) := by
        congr 1
      exact Eq.trans h1 (by simp [ih hargs, combinePairBackTy]))
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun τ₀ τ₁ ih₀ ih₁ h => by
      have h₀ : ∀ ρ ∈ R, τ₀.containsRegion ρ = Bool.false := fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.Ty.containsRegion] at this; exact this.1
      have h₁ : ∀ ρ ∈ R, τ₁.containsRegion ρ = Bool.false := fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.Ty.containsRegion] at this; exact this.2
      simp [giveBackDataTyLLBC?, ih₀ h₀, ih₁ h₁, combinePairBackTy])
    (fun τ₀ τ₁ ih₀ ih₁ h => by
      have h₀ : ∀ ρ ∈ R, τ₀.containsRegion ρ = Bool.false := fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.Ty.containsRegion] at this; exact this.1
      have h₁ : ∀ ρ ∈ R, τ₁.containsRegion ρ = Bool.false := fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.Ty.containsRegion] at this; exact this.2
      simp [giveBackDataTyLLBC?, ih₀ h₀, ih₁ h₁])
    (fun _ _ _ _ => rfl)
    (fun ρ₀ _ ih h => by
      have hρ₀ : R.contains ρ₀ = Bool.false :=
        Bool.eq_false_iff.mpr fun hm => by
          have := h ρ₀ (List.contains_iff_mem.mp hm)
          simp [LLBC.Ty.containsRegion] at this
      simp only [giveBackDataTyLLBC?, hρ₀, Bool.false_eq_true, ↓reduceIte]
      exact ih fun ρ hρ => by
        have := h ρ hρ; simp [LLBC.Ty.containsRegion] at this; exact this.2)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ ih h => ih h)

private theorem giveBackDataTyList_eq_none_of_noReg (R : List RegionVar) :
    ∀ (τs : LLBC.TyList), (∀ ρ ∈ R, τs.containsRegion ρ = Bool.false) → giveBackDataTyList? R τs = none
  | .nil, _ => rfl
  | .cons τ τs, h => by
    have h₀ : ∀ ρ ∈ R, τ.containsRegion ρ = Bool.false := fun ρ hρ => by
      have := h ρ hρ; simp [LLBC.TyList.containsRegion] at this; exact this.1
    have h₁ : ∀ ρ ∈ R, τs.containsRegion ρ = Bool.false := fun ρ hρ => by
      have := h ρ hρ; simp [LLBC.TyList.containsRegion] at this; exact this.2
    simp [giveBackDataTyList?, giveBackDataTyLLBC_eq_none_of_noReg R τ h₀,
      giveBackDataTyList_eq_none_of_noReg R τs h₁, combinePairBackTy]

private theorem combineAdtBackTys_eq_none_of_noReg (R : List RegionVar) (s : LLBC.AdtSpec)
    (h : ∀ ρ ∈ R, s.containsRegion ρ = Bool.false) : combineAdtBackTys R s = none := by
  cases s with
  | mk name args _ _ _ rs bms =>
    have hargs : ∀ ρ ∈ R, args.containsRegion ρ = Bool.false := fun ρ hρ => by
      have := h ρ hρ; simp [LLBC.AdtSpec.containsRegion] at this; exact this.2
    have hreg := foldl_combinePairBackTy_eq_none (R := R) (name := name) (rs := rs) (bms := bms)
      (fun p hp _ => Bool.eq_false_iff.mpr fun hm => by
        have := h p.1 (List.contains_iff_mem.mp hm)
        simp only [LLBC.AdtSpec.containsRegion, Bool.or_eq_false_iff] at this
        have h1 : rs.contains p.1 = Bool.true := List.contains_iff_mem.mpr (List.of_mem_zip hp).1
        rw [this.1] at h1; cases h1)
    simp only [combineAdtBackTys]
    have h1 : combinePairBackTy ((rs.zip bms).foldl (fun acc x =>
        match x.2 with
        | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) none) (giveBackDataTyList? R args) =
        combinePairBackTy none (giveBackDataTyList? R args) := by
      congr 1
    exact Eq.trans h1 (by simp [giveBackDataTyList_eq_none_of_noReg R args hargs, combinePairBackTy])

theorem giveBackDataTy?_eq_none_of_containsAnyRegion_false {R : List RegionVar} {τ : Ty}
    (h : τ.containsAnyRegion R = Bool.false) : giveBackDataTy? R τ = none := by
  have hall : ∀ ρ ∈ R, τ.containsRegion ρ = Bool.false := by
    intro ρ hρ
    simp only [Ty.containsAnyRegion, List.any_eq_false] at h
    exact Bool.eq_false_iff.mpr (h ρ hρ)
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => rfl
  | refMut ρ τ ih =>
    have hnot : R.contains ρ = Bool.false :=
      Bool.eq_false_iff.mpr fun hm => by
        have := hall ρ (List.contains_iff_mem.mp hm)
        simp [Ty.containsRegion] at this
    have hτ : τ.containsAnyRegion R = Bool.false := by
      simp only [Ty.containsAnyRegion, List.any_eq_false] at h ⊢
      intro ρ' hρ' hc; exact h ρ' hρ' (by simp [Ty.containsRegion, hc])
    simp only [giveBackDataTy?, hnot, Bool.false_eq_true, ↓reduceIte]
    exact ih hτ (fun ρ' hρ' => by have := hall ρ' hρ'; simp [Ty.containsRegion] at this; exact this.2)
  | pair τ₀ τ₁ ih₀ ih₁ =>
    have h₀ : τ₀.containsAnyRegion R = Bool.false := by
      simp only [Ty.containsAnyRegion, List.any_eq_false] at h ⊢
      intro ρ hρ hc; exact h ρ hρ (by simp [Ty.containsRegion, hc])
    have h₁ : τ₁.containsAnyRegion R = Bool.false := by
      simp only [Ty.containsAnyRegion, List.any_eq_false] at h ⊢
      intro ρ hρ hc; exact h ρ hρ (by simp [Ty.containsRegion, hc])
    simp [giveBackDataTy?, ih₀ h₀ (fun ρ hρ => by have := hall ρ hρ; simp [Ty.containsRegion] at this; exact this.1),
      ih₁ h₁ (fun ρ hρ => by have := hall ρ hρ; simp [Ty.containsRegion] at this; exact this.2), combinePairBackTy]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    have h₀ : τ₀.containsAnyRegion R = Bool.false := by
      simp only [Ty.containsAnyRegion, List.any_eq_false] at h ⊢
      intro ρ hρ hc; exact h ρ hρ (by simp [Ty.containsRegion, hc])
    have h₁ : τ₁.containsAnyRegion R = Bool.false := by
      simp only [Ty.containsAnyRegion, List.any_eq_false] at h ⊢
      intro ρ hρ hc; exact h ρ hρ (by simp [Ty.containsRegion, hc])
    simp [giveBackDataTy?, ih₀ h₀ (fun ρ hρ => by have := hall ρ hρ; simp [Ty.containsRegion] at this; exact this.1),
      ih₁ h₁ (fun ρ hρ => by have := hall ρ hρ; simp [Ty.containsRegion] at this; exact this.2)]
  | adt s =>
    exact combineAdtBackTys_eq_none_of_noReg R s hall

private theorem llbc_containsRegion_false_of_hasBorrows_false (ρ : RegionVar) :
    ∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → τ.containsRegion ρ = Bool.false :=
  @LLBC.Ty.rec
    (motive_1 := fun τs => τs.hasBorrows = Bool.false → τs.containsRegion ρ = Bool.false)
    (motive_2 := fun s => s.hasBorrows = Bool.false → s.containsRegion ρ = Bool.false)
    (motive_3 := fun τ => τ.hasBorrows = Bool.false → τ.containsRegion ρ = Bool.false)
    (fun _ => rfl)
    (fun _ _ ih₀ ih₁ h => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.TyList.containsRegion, ih₀ h.1, ih₁ h.2])
    (fun _ _ _ _ _ rs _ ih h => by
      simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
        List.isEmpty_iff] at h
      simp [LLBC.AdtSpec.containsRegion, h.1, ih h.2])
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ ih₀ ih₁ h => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.containsRegion, ih₀ h.1, ih₁ h.2])
    (fun _ _ ih₀ ih₁ h => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.containsRegion, ih₀ h.1, ih₁ h.2])
    (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
    (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
    (fun _ _ _ => rfl)
    (fun _ ih h => ih h)
    (fun _ ih h => ih h)

private theorem llbc_tyList_containsRegion_false_of_hasBorrows_false (ρ : RegionVar) :
    ∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → τs.containsRegion ρ = Bool.false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.containsRegion, llbc_containsRegion_false_of_hasBorrows_false ρ hd h.1,
      llbc_tyList_containsRegion_false_of_hasBorrows_false ρ tl h.2]

private theorem llbc_adt_containsRegion_false_of_hasBorrows_false (ρ : RegionVar) (s : LLBC.AdtSpec)
    (h : s.hasBorrows = Bool.false) : s.containsRegion ρ = Bool.false := by
  cases s with
  | mk _ args _ _ _ rs _ =>
    simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
      List.isEmpty_iff] at h
    simp [LLBC.AdtSpec.containsRegion, h.1,
      llbc_tyList_containsRegion_false_of_hasBorrows_false ρ args h.2]

theorem Ty.containsRegion_false_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.containsRegion ρ = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.containsRegion, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | adt s => exact llbc_adt_containsRegion_false_of_hasBorrows_false ρ s h

theorem giveBackDataTy?_eq_none_of_hasBorrows_false (R : List RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : giveBackDataTy? R τ = none := by
  apply giveBackDataTy?_eq_none_of_containsAnyRegion_false
  simp only [Ty.containsAnyRegion, List.any_eq_false]
  intro ρ _
  exact Bool.ne_true_of_eq_false (Ty.containsRegion_false_of_hasBorrows_false ρ h)

theorem Ty.slotDataTysAt_eq_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.slotDataTysAt ρ = [] := by
  simp [Ty.slotDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [ρ] h]

theorem Ty.slotDataTysAt_eq_nil_of_containsRegion_false {ρ : RegionVar} {τ : Ty}
    (h : τ.containsRegion ρ = Bool.false) : τ.slotDataTysAt ρ = [] := by
  have hnone := giveBackDataTy?_eq_none_of_containsAnyRegion_false (R := [ρ]) (τ := τ) (by
    simp [Ty.containsAnyRegion, h])
  simp [Ty.slotDataTysAt, hnone]

private theorem combineAdtBackTys_eq_none_of_hasMutBorrowsIn_false (ρ : RegionVar) (R : List RegionVar) :
    ∀ (s : LLBC.AdtSpec), (∀ r ∈ s.allRegions, r ∈ R) →
      s.hasMutBorrowsIn R = Bool.false → combineAdtBackTys [ρ] s = none := by
  have hrec := @LLBC.Ty.rec
    (motive_1 := fun τs => (∀ r ∈ τs.allRegions, r ∈ R) →
      τs.hasMutBorrowsIn R = Bool.false → giveBackDataTyList? [ρ] τs = none)
    (motive_2 := fun s => (∀ r ∈ s.allRegions, r ∈ R) →
      s.hasMutBorrowsIn R = Bool.false → combineAdtBackTys [ρ] s = none)
    (motive_3 := fun τ => (∀ r ∈ τ.allRegions, r ∈ R) →
      τ.hasMutBorrowsIn R = Bool.false → giveBackDataTyLLBC? [ρ] τ = none)
    (fun _ _ => rfl)
    (fun τ τs ih₀ ih₁ hsub hm => by
      simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm
      have h₀ : ∀ r ∈ τ.allRegions, r ∈ R := fun r hr =>
        hsub r (by simp [LLBC.TyList.allRegions, hr])
      have h₁ : ∀ r ∈ τs.allRegions, r ∈ R := fun r hr =>
        hsub r (by simp [LLBC.TyList.allRegions, hr])
      simp [giveBackDataTyList?, ih₀ h₀ hm.1, ih₁ h₁ hm.2, combinePairBackTy])
    (fun name args _ _ _ rs bms ih hsub hm => by
      simp only [LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff, List.any_eq_false,
        Bool.and_eq_true] at hm
      have hargs : ∀ r ∈ args.allRegions, r ∈ R := fun r hr =>
        hsub r (by simp [LLBC.AdtSpec.allRegions, hr])
      have hreg := foldl_combinePairBackTy_eq_none (R := [ρ]) (name := name) (rs := rs) (bms := bms)
        (fun p hp hsome => by
          have hr : p.1 ∈ R := hsub p.1 (by simp [LLBC.AdtSpec.allRegions, (List.of_mem_zip hp).1])
          have hnot := hm.1 p hp ⟨List.contains_iff_mem.mpr hr, hsome⟩
          cases hnot)
      simp only [combineAdtBackTys]
      have h1 : combinePairBackTy ((rs.zip bms).foldl (fun acc x =>
          match x.2 with
          | some m => if [ρ].contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) none) (giveBackDataTyList? [ρ] args) =
          combinePairBackTy none (giveBackDataTyList? [ρ] args) := by
        congr 1
      exact Eq.trans h1 (by simp [ih hargs hm.2, combinePairBackTy]))
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun τ₀ τ₁ ih₀ ih₁ hsub hm => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm
      have h₀ : ∀ r ∈ τ₀.allRegions, r ∈ R := fun r hr =>
        hsub r (by simp [LLBC.Ty.allRegions, hr])
      have h₁ : ∀ r ∈ τ₁.allRegions, r ∈ R := fun r hr =>
        hsub r (by simp [LLBC.Ty.allRegions, hr])
      simp [giveBackDataTyLLBC?, ih₀ h₀ hm.1, ih₁ h₁ hm.2, combinePairBackTy])
    (fun τ₀ τ₁ ih₀ ih₁ hsub hm => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hm
      have h₀ : ∀ r ∈ τ₀.allRegions, r ∈ R := fun r hr =>
        hsub r (by simp [LLBC.Ty.allRegions, hr])
      have h₁ : ∀ r ∈ τ₁.allRegions, r ∈ R := fun r hr =>
        hsub r (by simp [LLBC.Ty.allRegions, hr])
      simp [giveBackDataTyLLBC?, ih₀ h₀ hm.1, ih₁ h₁ hm.2])
    (fun _ _ _ _ _ => rfl)
    (fun ρ₀ τ₀ _ hsub hm => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff, List.contains_eq_mem,
        decide_eq_false_iff_not] at hm
      exact absurd (hsub ρ₀ (by simp [LLBC.Ty.allRegions])) hm.1)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ ih hsub hm => ih hsub hm)
  exact fun s hsub hm => hrec (.adt s) hsub hm

theorem giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) : giveBackDataTy? [ρ] τ = none := by
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => rfl
  | refMut _ _ => simp [Ty.hasMutBorrows] at h
  | adt s =>
    have hnone := combineAdtBackTys_eq_none_of_hasMutBorrowsIn_false ρ s.allRegions s
      (fun _ hr => hr) h
    simp [giveBackDataTy?, hnone]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTy?, combinePairBackTy, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [giveBackDataTy?, ih₀ h.1, ih₁ h.2]

theorem Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.directMutDataTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | sum _ _ | ref _ _ | unsafeCell _ => rfl
  | refMut _ _ => simp [Ty.hasBorrows] at h
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.directMutDataTysAt, ih₀ h.1, ih₁ h.2]

theorem Ty.projMutDataTysAt_eq_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.projMutDataTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ => rfl
  | adt s =>
    simp [Ty.projMutDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [ρ] h]
  | sum τ₀ τ₁ _ _ =>
    simp [Ty.projMutDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [ρ] h]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.projMutDataTysAt, ih₀ h.1, ih₁ h.2]

theorem Ty.mutBorrowDataTysAt_eq_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.mutBorrowDataTysAt ρ = [] := by
  simp [Ty.mutBorrowDataTysAt,
    Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false ρ h,
    Ty.projMutDataTysAt_eq_nil_of_hasBorrows_false ρ h]

theorem Ty.directMutDataTysAt_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) : τ.directMutDataTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | sum _ _ | ref _ _ | unsafeCell _ => rfl
  | refMut _ _ => simp [Ty.hasMutBorrows] at h
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.directMutDataTysAt, ih₀ h.1, ih₁ h.2]

theorem Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) : τ.projMutDataTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ => rfl
  | adt s =>
    simp [Ty.projMutDataTysAt, giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false ρ h]
  | sum τ₀ τ₁ _ _ =>
    simp [Ty.projMutDataTysAt, giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false ρ h]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.projMutDataTysAt, ih₀ h.1, ih₁ h.2]

theorem Ty.mutBorrowDataTysAt_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) : τ.mutBorrowDataTysAt ρ = [] := by
  simp [Ty.mutBorrowDataTysAt,
    Ty.directMutDataTysAt_eq_nil_of_hasMutBorrows_false ρ h,
    Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false ρ h]

theorem Ty.directMutDataTysAt_eq_nil_of_containsRegion_false {ρ : RegionVar} {τ : Ty}
    (h : τ.containsRegion ρ = Bool.false) : τ.directMutDataTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | sum _ _ | ref _ _ | unsafeCell _ => rfl
  | refMut _ τ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [Ty.directMutDataTysAt, beq_false_of_ne h.1.symm]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.directMutDataTysAt, ih₀ h.1, ih₁ h.2]

theorem Ty.projMutDataTysAt_eq_nil_of_containsRegion_false {ρ : RegionVar} {τ : Ty}
    (h : τ.containsRegion ρ = Bool.false) : τ.projMutDataTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ => rfl
  | adt s =>
    have hnone := giveBackDataTy?_eq_none_of_containsAnyRegion_false (R := [ρ]) (τ := .adt s)
      (by simp [Ty.containsAnyRegion, h])
    simp [Ty.projMutDataTysAt, hnone]
  | sum τ₀ τ₁ _ _ =>
    have hnone := giveBackDataTy?_eq_none_of_containsAnyRegion_false (R := [ρ]) (τ := .sum τ₀ τ₁)
      (by simp [Ty.containsAnyRegion, h])
    simp [Ty.projMutDataTysAt, hnone]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.projMutDataTysAt, ih₀ h.1, ih₁ h.2]

theorem Ty.mutBorrowDataTysAt_eq_nil_of_containsRegion_false {ρ : RegionVar} {τ : Ty}
    (h : τ.containsRegion ρ = Bool.false) : τ.mutBorrowDataTysAt ρ = [] := by
  simp [Ty.mutBorrowDataTysAt,
    Ty.directMutDataTysAt_eq_nil_of_containsRegion_false h,
    Ty.projMutDataTysAt_eq_nil_of_containsRegion_false h]

theorem FunDecl.backOutDataTysAt_eq_nil_of_hasMutBorrows_false {fd : FunDecl}
    (h : ∀ p ∈ fd.params, p.2.hasMutBorrows = Bool.false) (ρ : RegionVar) :
    fd.backOutDataTysAt ρ = [] := by
  simp only [FunDecl.backOutDataTysAt, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun p hp => Ty.directMutDataTysAt_eq_nil_of_hasMutBorrows_false ρ (h p hp),
         fun p hp => Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false ρ (h p hp)⟩

private theorem list_map_append_eq_iff {α β γ : Type} {f : α → γ} {g : β → γ}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β} (hlen : xs₁.length = ys₁.length)
    (h : (xs₁ ++ xs₂).map f = (ys₁ ++ ys₂).map g) :
    xs₁.map f = ys₁.map g ∧ xs₂.map f = ys₂.map g := by
  simp only [List.map_append] at h
  have hlen' : (xs₁.map f).length = (ys₁.map g).length := by simp [hlen]
  exact List.append_inj h hlen'

private theorem llbc_allRegions_length_eq_of_eqUpToRegions :
    ∀ τ₁ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁.allRegions.length = τ₂.allRegions.length :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁.allRegions.length = τs₂.allRegions.length)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.allRegions.length = s₂.allRegions.length)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁.allRegions.length = τ₂.allRegions.length)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | cons hhd htl => simp [LLBC.TyList.allRegions, ih₀ _ hhd, ih₁ _ htl])
    (fun _ _ _ _ _ _ _ ih _ h => by cases h with | mk hlen hargs => simp [LLBC.AdtSpec.allRegions, hlen, ih _ hargs])
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | pair h₀ h₁ => simp [LLBC.Ty.allRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ h => by cases h with | sum h₀ h₁ => simp [LLBC.Ty.allRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih _ h => by cases h with | ref _ _ h₀ => simp [LLBC.Ty.allRegions, ih _ h₀])
    (fun _ _ ih _ h => by cases h with | refMut _ _ h₀ => simp [LLBC.Ty.allRegions, ih _ h₀])
    (fun _ _ _ h => by cases h with | rawPtr _ => simp [LLBC.Ty.allRegions])
    (fun _ ih _ h => by cases h with | unsafeCell h₀ => simp [LLBC.Ty.allRegions, ih _ h₀])
    (fun _ ih _ h => by cases h with | adt h₀ => exact ih _ h₀)

private theorem llbc_tyList_allRegions_length_eq_of_eqUpToRegions :
    ∀ {τs₁ τs₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁.allRegions.length = τs₂.allRegions.length
  | .nil, .nil, .nil => rfl
  | .cons _ _, .cons _ _, .cons hhd htl => by
    simp [LLBC.TyList.allRegions, llbc_allRegions_length_eq_of_eqUpToRegions _ _ hhd,
      llbc_tyList_allRegions_length_eq_of_eqUpToRegions htl]

private theorem llbc_adt_allRegions_length_eq_of_eqUpToRegions {s₁ s₂ : LLBC.AdtSpec}
    (h : LLBC.AdtSpec.EqUpToRegions s₁ s₂) : s₁.allRegions.length = s₂.allRegions.length := by
  cases h with
  | mk hlen hargs =>
    simp [LLBC.AdtSpec.allRegions, hlen, llbc_tyList_allRegions_length_eq_of_eqUpToRegions hargs]

theorem Ty.allRegions_length_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    τ₁.allRegions.length = τ₂.allRegions.length := by
  induction h with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [Ty.allRegions, ih₀, ih₁]
  | ref _ _ _ ih | refMut _ _ _ ih => simp [Ty.allRegions, ih]
  | rawPtr _ ih | unsafeCell _ ih => simp [Ty.allRegions, ih]
  | adt hadt => exact llbc_adt_allRegions_length_eq_of_eqUpToRegions hadt

private theorem llbc_eraseTyData_eq_of_eqUpToRegions :
    ∀ τ₁ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      LLBC.eraseTyDataLLBC τ₁ = LLBC.eraseTyDataLLBC τ₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → True)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.name = s₂.name ∧ s₁.model = s₂.model)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      LLBC.eraseTyDataLLBC τ₁ = LLBC.eraseTyDataLLBC τ₂)
    (fun _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by cases h with | pair h₀ h₁ => simp [LLBC.eraseTyDataLLBC, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ h => by cases h with | sum h₀ h₁ => simp [LLBC.eraseTyDataLLBC, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih _ h => by cases h with | ref _ _ h₀ => simp [LLBC.eraseTyDataLLBC, ih _ h₀])
    (fun _ _ ih _ h => by cases h with | refMut _ _ h₀ => simp [LLBC.eraseTyDataLLBC, ih _ h₀])
    (fun _ _ _ h => by cases h; rfl)
    (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by cases h with | adt ha => obtain ⟨hn, hm⟩ := ih _ ha; simp [LLBC.eraseTyDataLLBC, hn, hm])

private theorem foldl_adtBack_eq_of_mask {R R' : List RegionVar} {name : LLBC.AdtName} :
    ∀ (acc : Option DataTy) (rs rs' : List RegionVar) (bms : List (Option LLBC.ModelTy)),
      rs.length = rs'.length →
      rs.map (fun ρ => R.contains ρ) = rs'.map (fun ρ => R'.contains ρ) →
      (rs.zip bms).foldl (fun acc x =>
        match x.2 with
        | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) acc =
      (rs'.zip bms).foldl (fun acc x =>
        match x.2 with
        | some m => if R'.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) acc
  | _, [], [], _, _, _ => rfl
  | _, _ :: _, _ :: _, [], _, _ => rfl
  | acc, _ :: rs, _ :: rs', bm :: bms, hlen, hmap => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    simp only [List.zip_cons_cons, List.foldl_cons]
    cases bm with
    | none => exact foldl_adtBack_eq_of_mask acc rs rs' bms (Nat.succ.inj hlen) hmap.2
    | some m =>
      rw [hmap.1]
      exact foldl_adtBack_eq_of_mask _ rs rs' bms (Nat.succ.inj hlen) hmap.2

private theorem llbc_giveBackDataTy_eq_of_maskMatch (R R' : List RegionVar) :
    ∀ τ₁ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.allRegions.map (fun ρ => R.contains ρ) = τ₂.allRegions.map (fun ρ => R'.contains ρ) →
      giveBackDataTyLLBC? R τ₁ = giveBackDataTyLLBC? R' τ₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.allRegions.map (fun ρ => R.contains ρ) = τs₂.allRegions.map (fun ρ => R'.contains ρ) →
      giveBackDataTyList? R τs₁ = giveBackDataTyList? R' τs₂)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.allRegions.map (fun ρ => R.contains ρ) = s₂.allRegions.map (fun ρ => R'.contains ρ) →
      combineAdtBackTys R s₁ = combineAdtBackTys R' s₂)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.allRegions.map (fun ρ => R.contains ρ) = τ₂.allRegions.map (fun ρ => R'.contains ρ) →
      giveBackDataTyLLBC? R τ₁ = giveBackDataTyLLBC? R' τ₂)
    (fun _ h _ => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h hmap => by
      cases h with
      | cons hhd htl =>
        have hlen := llbc_allRegions_length_eq_of_eqUpToRegions _ _ hhd
        rcases list_map_append_eq_iff hlen hmap with ⟨hm₀, hm₁⟩
        simp [giveBackDataTyList?, ih₀ _ hhd hm₀, ih₁ _ htl hm₁])
    (fun _ _ _ _ _ rs bms ih _ h hmap => by
      cases h with
      | mk hlen hargs =>
        simp only [LLBC.AdtSpec.allRegions] at hmap
        rcases list_map_append_eq_iff hlen hmap with ⟨hm_rs, hm_args⟩
        simp only [combineAdtBackTys]
        congr 1
        · exact foldl_adtBack_eq_of_mask none rs _ bms hlen hm_rs
        · exact ih _ hargs hm_args)
    (fun _ h _ => by cases h; rfl)
    (fun _ h _ => by cases h; rfl)
    (fun _ h _ => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h hmap => by
      cases h with
      | pair h₀ h₁ =>
        have hlen := llbc_allRegions_length_eq_of_eqUpToRegions _ _ h₀
        rcases list_map_append_eq_iff hlen hmap with ⟨hm₀, hm₁⟩
        simp [giveBackDataTyLLBC?, ih₀ _ h₀ hm₀, ih₁ _ h₁ hm₁])
    (fun _ _ ih₀ ih₁ _ h hmap => by
      cases h with
      | sum h₀ h₁ =>
        have hlen := llbc_allRegions_length_eq_of_eqUpToRegions _ _ h₀
        rcases list_map_append_eq_iff hlen hmap with ⟨hm₀, hm₁⟩
        simp [giveBackDataTyLLBC?, ih₀ _ h₀ hm₀, ih₁ _ h₁ hm₁])
    (fun _ _ _ _ h _ => by cases h; rfl)
    (fun _ _ ih _ h hmap => by
      cases h with
      | refMut _ _ h₀ =>
        simp only [LLBC.Ty.allRegions, List.map_cons, List.cons.injEq] at hmap
        simp only [giveBackDataTyLLBC?, hmap.1, llbc_eraseTyData_eq_of_eqUpToRegions _ _ h₀]
        split
        · rfl
        · exact ih _ h₀ hmap.2)
    (fun _ _ _ h _ => by cases h; rfl)
    (fun _ _ _ h _ => by cases h; rfl)
    (fun _ ih _ h hmap => by cases h with | adt hadt => exact ih _ hadt hmap)

private theorem llbc_giveBackDataTyList_eq_of_maskMatch (R R' : List RegionVar) :
    ∀ {xs ys : LLBC.TyList}, LLBC.TyList.EqUpToRegions xs ys →
      xs.allRegions.map (fun ρ => R.contains ρ) = ys.allRegions.map (fun ρ => R'.contains ρ) →
      giveBackDataTyList? R xs = giveBackDataTyList? R' ys
  | .nil, .nil, .nil, _ => rfl
  | .cons _ _, .cons _ _, .cons hhd htl, hmap => by
    have hlen0 := llbc_allRegions_length_eq_of_eqUpToRegions _ _ hhd
    rcases list_map_append_eq_iff hlen0 hmap with ⟨hm₀, hm₁⟩
    simp [giveBackDataTyList?, llbc_giveBackDataTy_eq_of_maskMatch R R' _ _ hhd hm₀,
      llbc_giveBackDataTyList_eq_of_maskMatch R R' htl hm₁]

private theorem llbc_combineAdtBackTys_eq_of_maskMatch (R R' : List RegionVar)
    {s₁ s₂ : LLBC.AdtSpec} (h : LLBC.AdtSpec.EqUpToRegions s₁ s₂)
    (hmap : s₁.allRegions.map (fun ρ => R.contains ρ) = s₂.allRegions.map (fun ρ => R'.contains ρ)) :
    combineAdtBackTys R s₁ = combineAdtBackTys R' s₂ := by
  cases h with
  | mk hlen hargs =>
    simp only [LLBC.AdtSpec.allRegions] at hmap
    rcases list_map_append_eq_iff hlen hmap with ⟨hm_rs, hm_args⟩
    simp only [combineAdtBackTys]
    congr 1
    · exact foldl_adtBack_eq_of_mask none _ _ _ hlen hm_rs
    · exact llbc_giveBackDataTyList_eq_of_maskMatch R R' hargs hm_args

theorem giveBackDataTy?_eq_of_projMaskMatch {τ τ' : Ty} {R R' : List RegionVar}
    (h : projMaskMatch τ R τ' R' = Bool.true) :
    giveBackDataTy? R τ = giveBackDataTy? R' τ' := by
  simp only [projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨heq, hmap⟩
  induction heq with
  | bool | int | unit | rawPtr _ | unsafeCell _ => rfl
  | pair h₀ h₁ ih₀ ih₁ =>
    have hlen := Ty.allRegions_length_eq_of_eqUpToRegions h₀
    rcases list_map_append_eq_iff hlen hmap with ⟨hm₀, hm₁⟩
    simp [giveBackDataTy?, ih₀ hm₀, ih₁ hm₁]
  | sum h₀ h₁ ih₀ ih₁ =>
    have hlen := Ty.allRegions_length_eq_of_eqUpToRegions h₀
    rcases list_map_append_eq_iff hlen hmap with ⟨hm₀, hm₁⟩
    simp [giveBackDataTy?, ih₀ hm₀, ih₁ hm₁]
  | ref _ _ _ => rfl
  | refMut _ _ h₀ ih =>
    simp only [Ty.allRegions, List.map_cons, List.cons.injEq] at hmap
    simp only [giveBackDataTy?, hmap.1, eraseTyData_eq_of_eqUpToRegions h₀]
    split
    · rfl
    · exact ih hmap.2
  | adt hadt =>
    exact llbc_combineAdtBackTys_eq_of_maskMatch R R' hadt hmap

theorem ProjOutput.activeBorrowsMutData_nil {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) (ρ : RegionVar) :
    (A_out ρ).1.flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | symbolic => rfl
  | pair _ _ _ ih₀ ih₁ => simp [ih₀, ih₁]
  | @shared ρ₀ τ₀ σ₀ _ _ _ _ =>
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold Val.mkSym; split <;> rfl
    · simp [hρ]
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in _ hunf _ hinner _ ih =>
    dsimp only
    rw [List.flatMap_append, ih, List.append_nil]
    split
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.activeBorrowsMutData]
      exact ProjOutput.val_activeBorrowsMutData_nil hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    · rfl
  | @«mut» ρ₀ _ _ _ _ _ _ => by_cases hρ : ρ == ρ₀ <;> simp [hρ, Val.activeBorrowsMutData]
  | symProj => dsimp only; split <;> rfl

theorem ProjOutput.projBorrowsData_nil {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) (ρ : RegionVar) :
    (A_out ρ).2.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | symbolic | shared | «mut» => rfl
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [List.filterMap_append, ih₀, ih₁]
  | symProj => dsimp only; split <;> rfl

theorem ProjOutput.freshLoan {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v_out A_out) {ℓ : Loan}
    (hc : v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ) :
    Ω.FreshLoan ℓ := by
  rcases hc with hvc | habs
  · exact h.freshLoan_of_containsLoan_abs ℓ (h.containsLoan_abs_of_val ℓ hvc)
  · exact h.freshLoan_of_containsLoan_abs ℓ habs

theorem ProjOutput.freshSym {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v_out A_out) {σ : SymId}
    (hc : v_out.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out σ) :
    Ω.FreshSym σ := by
  induction h with
  | symbolic _ hfs =>
    rcases hc with hc | ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
    · cases hw
    · cases hp
  | pair _ _ _ ih₀ ih₁ =>
    rcases hc with hc | ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩
    · simp only [Val.containsSym, Bool.or_eq_true] at hc
      exact hc.elim (fun h => ih₀ (Or.inl h)) (fun h => ih₁ (Or.inl h))
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, Or.inl ⟨w, hw₀, hc⟩⟩)
      · exact ih₁ (Or.inr ⟨ρ, Or.inl ⟨w, hw₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ (Or.inr ⟨ρ, Or.inr ⟨p, hp₀, hc⟩⟩)
      · exact ih₁ (Or.inr ⟨ρ, Or.inr ⟨p, hp₁, hc⟩⟩)
  | @shared ρ₀ _ σ₀ _ _ hfs _ =>
    rcases hc with hc | ⟨ρ', ⟨w, hw, hc⟩ | ⟨_, hp, _⟩⟩
    · simp [Val.containsSym] at hc
    · by_cases hρ : ρ' == ρ₀
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp only [Val.containsSym, Val.mkSym_containsSym, beq_iff_eq] at hc
        exact hc ▸ hfs
      · simp [hρ] at hw
    · cases hp
  | @sharedUnfold ρ₀ _ _ v_in A_in _ _ _ _ _ ih =>
    rcases hc with hc | ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩
    · simp [Val.containsSym] at hc
    · rcases List.mem_append.mp hw with hw_hd | hw_in
      · split at hw_hd
        · simp only [List.mem_singleton] at hw_hd; subst hw_hd
          simp only [Val.containsSym] at hc
          exact ih (Or.inl hc)
        · cases hw_hd
      · exact ih (Or.inr ⟨ρ', Or.inl ⟨w, hw_in, hc⟩⟩)
    · exact ih (Or.inr ⟨ρ', Or.inr ⟨p, hp, hc⟩⟩)
  | @«mut» ρ₀ _ σ₀ _ _ hfs _ =>
    rcases hc with hc | ⟨ρ', ⟨w, hw, hc⟩ | ⟨_, hp, _⟩⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
    · by_cases hρ : ρ' == ρ₀
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp [Val.containsSym] at hc
      · simp [hρ] at hw
    · cases hp
  | @symProj τ₀ σ₀ _ _ hfs _ =>
    rcases hc with hc | ⟨ρ', ⟨_, hw, _⟩ | ⟨p, hp, hc⟩⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
    · dsimp only at hw; split at hw <;> cases hw
    · dsimp only at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [AbsProj.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
      · cases hp

theorem ProjOutputList.vals_in_abs {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A_out) :
    ∀ ρ, ∀ w ∈ (A_out ρ).1,
      (∃ ℓ σ τ', w = .loanShr ℓ (Val.mkSym σ τ') ∧ τ'.flatMut = Bool.true ∧
        Ω.FreshLoan ℓ ∧ Ω.FreshSym σ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω.FreshLoan ℓ ∧
        v_in.isBot = Bool.false ∧ v_in.activeBorrowsMutData = []) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | nil => intro _ _ hw; cases hw
  | cons hh _ _ ih =>
    intro ρ w hw
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ProjOutput.vals_in_abs hh ρ w hw₀
    · exact ih ρ w hw₁

theorem ProjOutputList.projs_in_abs {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A_out) :
    ∀ ρ, ∀ p ∈ (A_out ρ).2,
      ∃ σ τ', p = .projLoans σ τ' [ρ] ∧ τ'.hasBorrows = Bool.true ∧
        τ'.flatMut = Bool.true ∧ τ'.containsRegion ρ = Bool.true ∧ Ω.FreshSym σ := by
  induction h with
  | nil => intro _ _ hp; cases hp
  | cons hh _ _ ih =>
    intro ρ p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ProjOutput.projs_in_abs hh ρ p hp₀
    · exact ih ρ p hp₁

theorem ProjOutputList.activeBorrowsMutData_nil {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A_out)
    (ρ : RegionVar) :
    (A_out ρ).1.flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | nil => rfl
  | cons hh _ _ ih => simp [ProjOutput.activeBorrowsMutData_nil hh ρ, ih]

theorem ProjOutputList.projBorrowsData_nil {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A_out)
    (ρ : RegionVar) :
    (A_out ρ).2.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | nil => rfl
  | cons hh _ _ ih => simp [List.filterMap_append, ProjOutput.projBorrowsData_nil hh ρ, ih]

theorem ProjOutputList.freshLoan {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A_out) {ℓ : Loan}
    (hc : (∃ v ∈ vs, v.containsLoan ℓ = Bool.true) ∨ AbsMap.containsLoan A_out ℓ) :
    Ω.FreshLoan ℓ := by
  induction h with
  | nil =>
    rcases hc with ⟨_, hv, _⟩ | ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩
    · cases hv
    · cases hw
    · cases hp
  | cons hh _ _ ih =>
    rcases hc with ⟨v, hv, hvc⟩ | ⟨ρ, ⟨w, hw, hwc⟩ | ⟨p, hp, hpc⟩⟩
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact ProjOutput.freshLoan hh (Or.inl hvc)
      · exact ih (Or.inl ⟨v, hv', hvc⟩)
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ProjOutput.freshLoan hh (Or.inr ⟨ρ, Or.inl ⟨w, hw₀, hwc⟩⟩)
      · exact ih (Or.inr ⟨ρ, Or.inl ⟨w, hw₁, hwc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ProjOutput.freshLoan hh (Or.inr ⟨ρ, Or.inr ⟨p, hp₀, hpc⟩⟩)
      · exact ih (Or.inr ⟨ρ, Or.inr ⟨p, hp₁, hpc⟩⟩)

theorem ProjOutputList.freshSym {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A_out) {σ : SymId}
    (hc : (∃ v ∈ vs, v.containsSym σ = Bool.true) ∨ AbsMap.containsSym A_out σ) :
    Ω.FreshSym σ := by
  induction h with
  | nil =>
    rcases hc with ⟨_, hv, _⟩ | ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩
    · cases hv
    · cases hw
    · cases hp
  | cons hh _ _ ih =>
    rcases hc with ⟨v, hv, hvc⟩ | ⟨ρ, ⟨w, hw, hwc⟩ | ⟨p, hp, hpc⟩⟩
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact ProjOutput.freshSym hh (Or.inl hvc)
      · exact ih (Or.inl ⟨v, hv', hvc⟩)
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ProjOutput.freshSym hh (Or.inr ⟨ρ, Or.inl ⟨w, hw₀, hwc⟩⟩)
      · exact ih (Or.inr ⟨ρ, Or.inl ⟨w, hw₁, hwc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ProjOutput.freshSym hh (Or.inr ⟨ρ, Or.inr ⟨p, hp₀, hpc⟩⟩)
      · exact ih (Or.inr ⟨ρ, Or.inr ⟨p, hp₁, hpc⟩⟩)

theorem InitExtern.flatMut {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExtern Ω τ A_ext) :
    τ.flatMut = Bool.true := by
  induction h with
  | symbolic hnoBor => exact Ty.flatMut_of_hasBorrows_false hnoBor
  | pair _ _ _ _ ih₀ ih₁ => simp [Ty.flatMut, ih₀, ih₁]
  | shared hnoBor _ => simp [Ty.flatMut, Ty.flatMut_of_hasBorrows_false hnoBor]
  | sharedOpaque _ hflat _ _ _ => simp [Ty.flatMut, hflat]
  | sharedUnfold _ hunf _ _ _ => simp [Ty.flatMut, Ty.canUnfoldShared_flatMut hunf]
  | «mut» hnoBor _ => simp [Ty.flatMut, hnoBor]
  | symProj _ hflat _ _ _ => exact hflat

theorem InitExtern.vals_in_abs {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExtern Ω τ A_ext) :
    ∀ ρ, ∀ w ∈ (A_ext ρ).1,
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧
        (τ'.hasBorrows = Bool.false ∨
         (τ'.hasBorrows = Bool.true ∧ τ'.flatMut = Bool.true ∧
           (τ'.noRefInRef = Bool.true ∨ τ'.canUnfoldShared = Bool.true))) ∧
        Ω.FreshLoan ℓ) ∨
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | symbolic => intro _ _ hw; cases hw
  | pair _ _ _ _ ih₀ ih₁ =>
    intro ρ w hw
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ih₀ ρ w hw₀
    · exact ih₁ ρ w hw₁
  | @shared ρ₀ τ₀ ℓ₀ hnoBor hfl =>
    intro ρ w hw
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; exact Or.inl ⟨ℓ₀, τ₀, hw, Or.inl hnoBor, hfl⟩
    · cases hw
  | @sharedOpaque ρ₀ τ₀ ℓ₀ hbor hflat hfl hnr _ =>
    intro ρ w hw
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw
      exact Or.inl ⟨ℓ₀, τ₀, hw, Or.inr ⟨hbor, hflat, Or.inl hnr⟩, hfl⟩
    · cases hw
  | @sharedUnfold ρ₀ τ₀ ℓ₀ A_in hbor hunf hfl _ _ ih =>
    intro ρ w hw
    rcases List.mem_append.mp hw with hw_hd | hw_in
    · split at hw_hd
      · simp only [List.mem_singleton] at hw_hd
        exact Or.inl ⟨ℓ₀, τ₀, hw_hd,
          Or.inr ⟨hbor, Ty.canUnfoldShared_flatMut hunf, Or.inr hunf⟩, hfl⟩
      · cases hw_hd
    · exact ih ρ w hw_in
  | @«mut» ρ₀ τ₀ ℓ₀ hnoBor hfl =>
    intro ρ w hw
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; exact Or.inr ⟨ℓ₀, τ₀, hw, hnoBor, hfl⟩
    · cases hw
  | symProj =>
    intro ρ w hw
    dsimp only at hw; split at hw <;> cases hw

theorem InitExtern.projs_in_abs {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExtern Ω τ A_ext) :
    ∀ ρ, ∀ p ∈ (A_ext ρ).2,
      ∃ σ_ext τ', p = .projBorrows σ_ext τ' [ρ] ∧ τ'.hasBorrows = Bool.true ∧
        τ'.flatMut = Bool.true ∧ τ'.containsRegion ρ = Bool.true ∧ Ω.FreshSym σ_ext ∧
        τ'.isSymProjHead = Bool.true ∧ τ'.noRefInRef = Bool.true := by
  induction h with
  | symbolic => intro _ _ hp; cases hp
  | pair _ _ _ _ ih₀ ih₁ =>
    intro ρ p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ ρ p hp₀
    · exact ih₁ ρ p hp₁
  | shared | sharedOpaque | «mut» =>
    intro _ p hp; dsimp only at hp; split at hp <;> cases hp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | @symProj τ₀ σ_ext hbor hflat hfresh hhead hnr =>
    intro ρ p hp
    dsimp only at hp; split at hp
    · rename_i hreg
      simp only [List.mem_singleton] at hp
      exact ⟨σ_ext, τ₀, hp, hbor, hflat, hreg, hfresh, hhead, hnr⟩
    · cases hp

theorem InitExtern.freshLoan {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExtern Ω τ A_ext) {ℓ : Loan}
    (hc : AbsMap.containsLoan A_ext ℓ) : Ω.FreshLoan ℓ := by
  rcases hc with ⟨ρ, ⟨w, hw, hwc⟩ | ⟨p, hp, hpc⟩⟩
  · rcases InitExtern.vals_in_abs h ρ w hw with ⟨ℓ₀, τ', rfl, _, hfl⟩ | ⟨ℓ₀, τ', rfl, _, hfl⟩
    · simp only [Val.containsLoan, beq_iff_eq] at hwc; exact hwc ▸ hfl
    · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hwc; exact hwc ▸ hfl
  · obtain ⟨_, _, rfl, _⟩ := InitExtern.projs_in_abs h ρ p hp
    simp [AbsProj.containsLoan] at hpc

theorem InitExtern.freshSym {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExtern Ω τ A_ext) {σ : SymId}
    (hc : AbsMap.containsSym A_ext σ) : Ω.FreshSym σ := by
  rcases hc with ⟨ρ, ⟨w, hw, hwc⟩ | ⟨p, hp, hpc⟩⟩
  · rcases InitExtern.vals_in_abs h ρ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
      simp [Val.containsSym] at hwc
  · obtain ⟨σ_ext, _, rfl, _, _, _, hfs, _⟩ := InitExtern.projs_in_abs h ρ p hp
    simp only [AbsProj.containsSym, beq_iff_eq] at hpc; exact hpc ▸ hfs

theorem InitExtern.loansMut_nil {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExtern Ω τ A_ext) (ρ : RegionVar) :
    (A_ext ρ).1.flatMap Val.activeLoansMutData = [] ∧
    (A_ext ρ).2.filterMap AbsProj.projLoansSlotData? = [] := by
  constructor
  · rw [List.flatMap_eq_nil_iff]
    intro w hw
    rcases InitExtern.vals_in_abs h ρ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  · rw [List.filterMap_eq_nil_iff]
    intro p hp
    obtain ⟨_, _, rfl, _⟩ := InitExtern.projs_in_abs h ρ p hp
    rfl

theorem InitExternList.vals_in_abs {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExternList Ω τs A_ext) :
    ∀ ρ, ∀ w ∈ (A_ext ρ).1,
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧
        (τ'.hasBorrows = Bool.false ∨
         (τ'.hasBorrows = Bool.true ∧ τ'.flatMut = Bool.true ∧
           (τ'.noRefInRef = Bool.true ∨ τ'.canUnfoldShared = Bool.true))) ∧
        Ω.FreshLoan ℓ) ∨
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | nil => intro _ _ hw; cases hw
  | cons hh _ _ _ ih =>
    intro ρ w hw
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact InitExtern.vals_in_abs hh ρ w hw₀
    · exact ih ρ w hw₁

theorem InitExternList.projs_in_abs {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExternList Ω τs A_ext) :
    ∀ ρ, ∀ p ∈ (A_ext ρ).2,
      ∃ σ_ext τ', p = .projBorrows σ_ext τ' [ρ] ∧ τ'.hasBorrows = Bool.true ∧
        τ'.flatMut = Bool.true ∧ τ'.containsRegion ρ = Bool.true ∧ Ω.FreshSym σ_ext ∧
        τ'.isSymProjHead = Bool.true ∧ τ'.noRefInRef = Bool.true := by
  induction h with
  | nil => intro _ _ hp; cases hp
  | cons hh _ _ _ ih =>
    intro ρ p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact InitExtern.projs_in_abs hh ρ p hp₀
    · exact ih ρ p hp₁

theorem InitExternList.freshLoan {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExternList Ω τs A_ext) {ℓ : Loan}
    (hc : AbsMap.containsLoan A_ext ℓ) : Ω.FreshLoan ℓ := by
  rcases hc with ⟨ρ, ⟨w, hw, hwc⟩ | ⟨p, hp, hpc⟩⟩
  · rcases InitExternList.vals_in_abs h ρ w hw with ⟨_, _, rfl, _, hfl⟩ | ⟨_, _, rfl, _, hfl⟩
    · simp only [Val.containsLoan, beq_iff_eq] at hwc; exact hwc ▸ hfl
    · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hwc; exact hwc ▸ hfl
  · obtain ⟨_, _, rfl, _⟩ := InitExternList.projs_in_abs h ρ p hp
    simp [AbsProj.containsLoan] at hpc

theorem InitExternList.freshSym {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExternList Ω τs A_ext) {σ : SymId}
    (hc : AbsMap.containsSym A_ext σ) : Ω.FreshSym σ := by
  rcases hc with ⟨ρ, ⟨w, hw, hwc⟩ | ⟨p, hp, hpc⟩⟩
  · rcases InitExternList.vals_in_abs h ρ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
      simp [Val.containsSym] at hwc
  · obtain ⟨σ_ext, _, rfl, _, _, _, hfs, _⟩ := InitExternList.projs_in_abs h ρ p hp
    simp only [AbsProj.containsSym, beq_iff_eq] at hpc; exact hpc ▸ hfs

theorem InitExternList.loansMut_nil {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} (h : InitExternList Ω τs A_ext) (ρ : RegionVar) :
    (A_ext ρ).1.flatMap Val.activeLoansMutData = [] ∧
    (A_ext ρ).2.filterMap AbsProj.projLoansSlotData? = [] := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hh _ _ _ ih =>
    have h₁ := InitExtern.loansMut_nil hh ρ
    simp [List.flatMap_append, List.filterMap_append, h₁.1, h₁.2, ih.1, ih.2]

private theorem Val.findSharedLoan?_containsLoan {ℓ₀ ℓ : Loan} :
    ∀ {v w : Val}, Val.findSharedLoan? ℓ₀ v = some w →
      w.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.true
  | .loanShr ℓ' u, w, hf, hw => by
      simp only [Val.findSharedLoan?] at hf
      split at hf
      · simp only [Option.some.injEq] at hf; subst hf
        simp [Val.containsLoan, hw]
      · simp only [Val.containsLoan, Bool.or_eq_true]
        exact Or.inr (Val.findSharedLoan?_containsLoan hf hw)
  | .pair v₀ v₁, w, hf, hw => by
      simp only [Val.findSharedLoan?] at hf
      cases hf₀ : v₀.findSharedLoan? ℓ₀ with
      | some w₀ =>
          rw [hf₀] at hf; change some w₀ = some w at hf
          simp only [Option.some.injEq] at hf; subst hf
          simp [Val.containsLoan, Val.findSharedLoan?_containsLoan hf₀ hw]
      | none =>
          rw [hf₀] at hf; change v₁.findSharedLoan? ℓ₀ = some w at hf
          simp [Val.containsLoan, Val.findSharedLoan?_containsLoan hf hw]
  | .left v₀ _, w, hf, hw | .right v₀ _, w, hf, hw | .borrowMut _ v₀, w, hf, hw => by
      simp only [Val.findSharedLoan?] at hf
      simp [Val.containsLoan, Val.findSharedLoan?_containsLoan hf hw]

private theorem State.findSharedLoanVal?_containsLoan {Ω : State} {ℓ₀ ℓ : Loan} {w : Val}
    (hf : Ω.findSharedLoanVal? ℓ₀ = some w) (hw : w.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  simp only [State.findSharedLoanVal?] at hf
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ₀) with
  | some w' =>
      rw [henv] at hf; change some w' = some w at hf
      simp only [Option.some.injEq] at hf; subst hf
      obtain ⟨l₁, ⟨k, v⟩, l₂, heq, hvf, _⟩ := List.findSome?_eq_some_iff.mp henv
      have hmem : (k, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
        heq ▸ List.mem_append_right _ (.head _)
      have hkid : Ω k = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := k) (v := v)).mp hmem
      exact Or.inl ⟨k, v, hkid, Val.findSharedLoan?_containsLoan hvf hw⟩
  | none =>
      rw [henv] at hf
      change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ₀)) = some w at hf
      obtain ⟨l₁, A, l₂, heqA, hAf, _⟩ := List.findSome?_eq_some_iff.mp hf
      obtain ⟨m₁, v, m₂, heqv, hvf, _⟩ := List.findSome?_eq_some_iff.mp hAf
      have hA : A ∈ Ω.abs := heqA ▸ List.mem_append_right _ (.head _)
      have hv : v ∈ A.vals := heqv ▸ List.mem_append_right _ (.head _)
      exact Or.inr ⟨A, hA, by
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inl ⟨v, hv, Val.findSharedLoan?_containsLoan hvf hw⟩⟩

private theorem ProjInput.vals_canUnfoldShared_of_canUnfoldShared
    {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ v τ vals projs) (hunf : τ.canUnfoldShared = Bool.true) :
    ∀ u ∈ vals, ∃ ℓ τ', u = .borrowShr ℓ τ' ∧ τ'.canUnfoldShared = Bool.true := by
  induction h with
  | ignore => intro _ hu; cases hu
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    intro u hu; rcases List.mem_append.mp hu with hu₀ | hu₁
    · exact ih₀ hunf.1 u hu₀
    · exact ih₁ hunf.2 u hu₁
  | sumLeft | sumRight | «mut» => simp [Ty.canUnfoldShared] at hunf
  | @symProj _ _ τ₀ _ _ _ hhead _ =>
    cases τ₀ <;> simp [Ty.isSymProjHead] at hhead <;> simp [Ty.canUnfoldShared] at hunf
  | @shared ℓ₀ τ₀ _ =>
    dsimp only [Ty.canUnfoldShared] at hunf
    intro u hu; simp only [List.mem_singleton] at hu
    exact ⟨ℓ₀, τ₀, hu, hunf⟩
  | @sharedOpaque _ _ _ τ_in _ _ hbor _ hnoTop =>
    dsimp only [Ty.canUnfoldShared] at hunf
    have hno := Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTop
    rw [hno] at hunf; cases hunf
  | @sharedNested ℓ₀ ρ_b _ τ_in _ _ _ _ hunf_in _ _ _ ih =>
    intro u hu; rcases List.mem_append.mp hu with hu_hd | hu_in
    · split at hu_hd
      · simp only [List.mem_singleton] at hu_hd
        exact ⟨ℓ₀, τ_in, hu_hd, hunf_in⟩
      · cases hu_hd
    · exact ih hunf_in u hu_in

private theorem ProjInput.projs_eq_nil_of_canUnfoldShared
    {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ v τ vals projs) (hunf : τ.canUnfoldShared = Bool.true) :
    projs = [] := by
  induction h with
  | ignore | shared | sharedOpaque => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [ih₀ hunf.1, ih₁ hunf.2]
  | sumLeft | sumRight | «mut» => simp [Ty.canUnfoldShared] at hunf
  | @symProj _ _ τ₀ _ _ _ hhead _ =>
    cases τ₀ <;> simp [Ty.isSymProjHead] at hhead <;> simp [Ty.canUnfoldShared] at hunf
  | sharedNested _ hunf_in _ _ _ ih => exact ih hunf_in

theorem ProjInput.vals_in_abs {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj} (h : ProjInput Ω ρ v τ vals projs) :
    ∀ u ∈ vals,
      (∃ ℓ τ', u = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
      (∃ ℓ τ', u = .borrowMut ℓ (.ignored τ')) := by
  induction h with
  | ignore | symProj => intro _ hu; cases hu
  | pair _ _ ih₀ ih₁ =>
    intro u hu; simp only [List.mem_append] at hu
    exact hu.elim (ih₀ u) (ih₁ u)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | @shared ℓ₀ τ₀ hnoBor =>
    intro u hu; simp only [List.mem_singleton] at hu
    exact Or.inl ⟨ℓ₀, τ₀, hu, Ty.flatMut_of_hasBorrows_false hnoBor⟩
  | @sharedOpaque ℓ₀ ρ_b _ τ_in _ hflat _ _ _ =>
    intro u hu
    split at hu
    · simp only [List.mem_singleton] at hu
      exact Or.inl ⟨ℓ₀, τ_in, hu, hflat⟩
    · cases hu
  | @sharedNested ℓ₀ ρ_b _ τ_in _ _ _ _ hunf _ _ _ ih =>
    intro u hu; rcases List.mem_append.mp hu with hu_hd | hu_in
    · split at hu_hd
      · simp only [List.mem_singleton] at hu_hd
        exact Or.inl ⟨ℓ₀, τ_in, hu_hd, Ty.canUnfoldShared_flatMut hunf⟩
      · cases hu_hd
    · exact ih u hu_in
  | @«mut» ℓ₀ _ τ₀ _ =>
    intro u hu; simp only [List.mem_singleton] at hu
    exact Or.inr ⟨ℓ₀, τ₀, hu⟩

theorem ProjInput.projs_in_abs {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj} (h : ProjInput Ω ρ v τ vals projs) :
    ∀ p ∈ projs,
      ∃ σ τ', p = .projBorrows σ τ' [ρ] ∧ τ'.flatMut = Bool.true ∧ τ'.containsRegion ρ = Bool.true := by
  induction h with
  | ignore | shared | sharedOpaque | «mut» => intro _ hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp; simp only [List.mem_append] at hp
    exact hp.elim (ih₀ p) (ih₁ p)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | sharedNested _ _ _ _ _ ih => exact ih
  | @symProj σ₀ _ τ₀ hreg hflat _ _ =>
    intro p hp; simp only [List.mem_singleton] at hp
    exact ⟨σ₀, τ₀, hp, hflat, hreg⟩

private theorem ProjInput.vals_eq_nil_of_isPlainVal {Ω : State} {ρ : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ v τ vals projs) (hplain : v.isPlainVal = Bool.true) :
    vals = [] := by
  induction h with
  | ignore | symProj => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp [ih₀ hplain.1, ih₁ hplain.2]
  | sumLeft _ _ _ ih | sumRight _ _ _ ih =>
    simp only [Val.isPlainVal] at hplain
    exact ih hplain
  | shared | sharedOpaque | sharedNested | «mut» => simp [Val.isPlainVal] at hplain

theorem ProjInput.vals_in_abs_of_wellTyped {Ω : State} {regions : List RegionVar}
    {ρ : RegionVar} {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (ht : WellTypedArg Ω regions v τ) (h : ProjInput Ω ρ v τ vals projs) :
    ∀ u ∈ vals,
      (∃ ℓ τ', u = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true ∧
        ((τ'.hasBorrows = Bool.false ∧ ∃ h_l v_shr,
          Ω.lookup h_l = some (.loanShr ℓ v_shr) ∧
          v_shr.isPlainVal = Bool.true ∧ v_shr.ty = τ') ∨
         (τ'.hasBorrows = Bool.true ∧ ∃ h_l σ τ_sv, Ω.lookup h_l = some (.loanShr ℓ (.symB σ τ_sv)) ∧
          EqUpToRegions τ_sv τ') ∨
         τ'.canUnfoldShared = Bool.true)) ∨
      (∃ ℓ τ', u = .borrowMut ℓ (.ignored τ') ∧ τ'.flatMut = Bool.true ∧ τ'.hasBorrows = Bool.false) := by
  induction h with
  | ignore | symProj => intro _ hu; cases hu
  | @pair v₀ v₁ τ₀ τ₁ vals₀ vals₁ _ _ h₀ h₁ ih₀ ih₁ =>
    cases ht with
    | symbolic _ hplain _ _ =>
      intro u hu
      have hnil₀ : vals₀ = [] := ProjInput.vals_eq_nil_of_isPlainVal h₀ (by simp [Val.isPlainVal] at hplain; exact hplain.1)
      have hnil₁ : vals₁ = [] := ProjInput.vals_eq_nil_of_isPlainVal h₁ (by simp [Val.isPlainVal] at hplain; exact hplain.2)
      simp [hnil₀, hnil₁] at hu
    | pair ht₀ ht₁ =>
      intro u hu; simp only [List.mem_append] at hu
      exact hu.elim (ih₀ ht₀ u) (ih₁ ht₁ u)
  | @sumLeft v_in τ₁' τ₀ τ₁ vals_in projs_in h_in heq₁ _ ih =>
    cases ht with
    | symbolic _ hplain _ _ =>
      intro u hu
      have hnil : vals_in = [] := ProjInput.vals_eq_nil_of_isPlainVal h_in (by simp [Val.isPlainVal] at hplain; exact hplain)
      simp [hnil] at hu
    | sumLeft hti _ => exact ih hti
  | @sumRight v_in τ₀' τ₀ τ₁ vals_in projs_in h_in heq₀ _ ih =>
    cases ht with
    | symbolic _ hplain _ _ =>
      intro u hu
      have hnil : vals_in = [] := ProjInput.vals_eq_nil_of_isPlainVal h_in (by simp [Val.isPlainVal] at hplain; exact hplain)
      simp [hnil] at hu
    | sumRight hti _ => exact ih hti
  | @shared ℓ₀ τ₀ hnoBor =>
    cases ht with
    | symbolic hnoBorTy _ _ _ => simp [Ty.hasBorrows] at hnoBorTy
    | shared _ _ hloan hplain _ hty =>
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      exact Or.inl ⟨ℓ₀, τ₀, rfl, Ty.flatMut_of_hasBorrows_false hnoBor,
        Or.inl ⟨hnoBor, _, _, hloan, hplain, hty⟩⟩
    | staticShared _ _ hloan hplain _ hty =>
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      exact Or.inl ⟨ℓ₀, τ₀, rfl, Ty.flatMut_of_hasBorrows_false hnoBor,
        Or.inl ⟨hnoBor, _, _, hloan, hplain, hty⟩⟩
    | sharedOpaque _ hbor => rw [hbor] at hnoBor; cases hnoBor
    | sharedNested _ hbor => rw [hbor] at hnoBor; cases hnoBor
  | @sharedOpaque ℓ₀ ρ_b _ τ_in _ hflat hbor _ hnoTop =>
    cases ht with
    | symbolic hnoBorTy _ _ _ => simp [Ty.hasBorrows] at hnoBorTy
    | shared _ hnoBor => rw [hnoBor] at hbor; cases hbor
    | staticShared hnoBor => rw [hnoBor] at hbor; cases hbor
    | sharedOpaque _ _ _ hloan _ heq_sv =>
      intro u hu
      split at hu
      · simp only [List.mem_singleton] at hu; subst hu
        exact Or.inl ⟨ℓ₀, τ_in, rfl, hflat, Or.inr (Or.inl ⟨hbor, _, _, _, hloan, heq_sv⟩)⟩
      · cases hu
    | sharedNested _ _ hunf =>
      have hno := Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTop
      rw [hno] at hunf; cases hunf
  | @sharedNested ℓ₀ ρ_b _ τ_in _ _ _ hbor hunf _ _ hinner =>
    cases ht with
    | symbolic hnoBorTy _ _ _ => simp [Ty.hasBorrows] at hnoBorTy
    | shared _ hnoBor => rw [hnoBor] at hbor; cases hbor
    | staticShared hnoBor => rw [hnoBor] at hbor; cases hbor
    | sharedOpaque _ _ _ _ _ _ _ hnoTop =>
      have hno := Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTop
      rw [hno] at hunf; cases hunf
    | sharedNested =>
      intro u hu; rcases List.mem_append.mp hu with hu_hd | hu_in
      · split at hu_hd
        · simp only [List.mem_singleton] at hu_hd; subst hu_hd
          exact Or.inl ⟨ℓ₀, τ_in, rfl, Ty.canUnfoldShared_flatMut hunf, Or.inr (Or.inr hunf)⟩
        · cases hu_hd
      · obtain ⟨ℓ₁, τ₁, rfl, hunf₁⟩ :=
          ProjInput.vals_canUnfoldShared_of_canUnfoldShared hinner hunf u hu_in
        exact Or.inl ⟨ℓ₁, τ₁, rfl, Ty.canUnfoldShared_flatMut hunf₁, Or.inr (Or.inr hunf₁)⟩
  | @«mut» ℓ₀ _ τ₀ hnoBor =>
    cases ht with
    | symbolic hnoBorTy _ _ _ => simp [Ty.hasBorrows] at hnoBorTy
    | «mut» _ hnoBorTy _ _ _ =>
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      exact Or.inr ⟨ℓ₀, τ₀, rfl, Ty.flatMut_of_hasBorrows_false hnoBorTy, hnoBorTy⟩
    | staticMut hnoBorTy _ _ _ _ _ _ =>
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      exact Or.inr ⟨ℓ₀, τ₀, rfl, Ty.flatMut_of_hasBorrows_false hnoBorTy, hnoBorTy⟩

theorem ProjInput.activeBorrowsMutData_eq_nil_of_hasMutBorrows_false
    {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ v τ vals projs) (hnoMut : τ.hasMutBorrows = Bool.false) :
    vals.flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | ignore | symProj => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [List.flatMap_append, ih₀ hnoMut.1, ih₁ hnoMut.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.2
  | shared _ => rfl
  | sharedOpaque _ _ _ _ _ => split <;> rfl
  | sharedNested _ _ _ _ _ ih =>
    dsimp only [Ty.hasMutBorrows] at hnoMut
    rw [List.flatMap_append, ih hnoMut, List.append_nil]
    split <;> rfl
  | «mut» _ => simp [Ty.hasMutBorrows] at hnoMut

theorem ProjInput.containsLoan_vals {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj} (h : ProjInput Ω ρ v τ vals projs)
    {ℓ : Loan} :
    (∃ u ∈ vals, u.containsLoan ℓ = Bool.true) →
    v.containsLoan ℓ = Bool.true ∨ Ω.containsLoan ℓ := by
  induction h with
  | ignore | symProj => rintro ⟨_, hu, _⟩; cases hu
  | pair _ _ ih₀ ih₁ =>
    rintro ⟨u, hu, huc⟩
    rcases List.mem_append.mp hu with hu₀ | hu₁
    · rcases ih₀ ⟨u, hu₀, huc⟩ with hv | hΩ
      · exact Or.inl (by simp [Val.containsLoan, hv])
      · exact Or.inr hΩ
    · rcases ih₁ ⟨u, hu₁, huc⟩ with hv | hΩ
      · exact Or.inl (by simp [Val.containsLoan, hv])
      · exact Or.inr hΩ
  | sumLeft _ _ _ ih | sumRight _ _ _ ih =>
    rintro ⟨u, hu, huc⟩
    rcases ih ⟨u, hu, huc⟩ with hv | hΩ
    · exact Or.inl (by simpa [Val.containsLoan] using hv)
    · exact Or.inr hΩ
  | shared _ =>
    rintro ⟨u, hu, huc⟩; simp only [List.mem_singleton] at hu; subst hu; exact Or.inl huc
  | sharedOpaque _ _ _ _ _ =>
    rintro ⟨u, hu, huc⟩
    split at hu
    · simp only [List.mem_singleton] at hu; subst hu; exact Or.inl huc
    · cases hu
  | sharedNested _ _ _ hfind _ ih =>
    rintro ⟨u, hu, huc⟩
    rcases List.mem_append.mp hu with hu_hd | hu_in
    · split at hu_hd
      · simp only [List.mem_singleton] at hu_hd; subst hu_hd; exact Or.inl huc
      · cases hu_hd
    · rcases ih ⟨u, hu_in, huc⟩ with hv | hΩ
      · exact Or.inr (State.findSharedLoanVal?_containsLoan hfind hv)
      · exact Or.inr hΩ
  | «mut» _ =>
    rintro ⟨u, hu, huc⟩; simp only [List.mem_singleton] at hu; subst hu
    simp only [Val.containsLoan, Bool.or_false] at huc
    exact Or.inl (by simp [Val.containsLoan, huc])

theorem ProjInput.containsLoan_projs {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj} (h : ProjInput Ω ρ v τ vals projs)
    {ℓ : Loan} :
    (∃ p ∈ projs, p.containsLoan ℓ = Bool.true) → v.containsLoan ℓ = Bool.true := by
  induction h with
  | ignore | shared | sharedOpaque | «mut» => rintro ⟨_, hp, _⟩; cases hp
  | sharedNested _ hunf _ _ hinner =>
    rintro ⟨p, hp, _⟩
    rw [ProjInput.projs_eq_nil_of_canUnfoldShared hinner hunf] at hp
    cases hp
  | pair _ _ ih₀ ih₁ =>
    rintro ⟨p, hp, hpc⟩
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · simp [Val.containsLoan, ih₀ ⟨p, hp₀, hpc⟩]
    · simp [Val.containsLoan, ih₁ ⟨p, hp₁, hpc⟩]
  | sumLeft _ _ _ ih | sumRight _ _ _ ih =>
    rintro ⟨p, hp, hpc⟩
    simpa [Val.containsLoan] using ih ⟨p, hp, hpc⟩
  | symProj _ _ _ _ =>
    rintro ⟨p, hp, hpc⟩; simp only [List.mem_singleton] at hp; subst hp
    simp [AbsProj.containsLoan] at hpc

theorem ProjInput.containsSym_projs {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj} (h : ProjInput Ω ρ v τ vals projs)
    {σ : SymId} :
    (∃ p ∈ projs, p.containsSym σ = Bool.true) → v.containsSym σ = Bool.true := by
  induction h with
  | ignore | shared | sharedOpaque | «mut» => rintro ⟨_, hp, _⟩; cases hp
  | sharedNested _ hunf _ _ hinner =>
    rintro ⟨p, hp, _⟩
    rw [ProjInput.projs_eq_nil_of_canUnfoldShared hinner hunf] at hp
    cases hp
  | pair _ _ ih₀ ih₁ =>
    rintro ⟨p, hp, hpc⟩
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · simp [Val.containsSym, ih₀ ⟨p, hp₀, hpc⟩]
    · simp [Val.containsSym, ih₁ ⟨p, hp₁, hpc⟩]
  | sumLeft _ _ _ ih | sumRight _ _ _ ih =>
    rintro ⟨p, hp, hpc⟩
    simpa [Val.containsSym] using ih ⟨p, hp, hpc⟩
  | symProj _ _ _ _ =>
    rintro ⟨p, hp, hpc⟩; simp only [List.mem_singleton] at hp; subst hp
    exact hpc

theorem ProjInputs.vals_in_abs {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs) :
    ∀ u ∈ vals,
      (∃ ℓ τ', u = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
      (∃ ℓ τ', u = .borrowMut ℓ (.ignored τ')) := by
  induction h with
  | nil => intro _ hu; cases hu
  | cons hh _ ih =>
    intro u hu; simp only [List.mem_append] at hu
    exact hu.elim (ProjInput.vals_in_abs hh u) (ih u)

theorem ProjInputs.projs_in_abs {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs) :
    ∀ p ∈ projs,
      ∃ σ τ', p = .projBorrows σ τ' [ρ] ∧ τ'.flatMut = Bool.true ∧ τ'.containsRegion ρ = Bool.true := by
  induction h with
  | nil => intro _ hp; cases hp
  | cons hh _ ih =>
    intro p hp; simp only [List.mem_append] at hp
    exact hp.elim (ProjInput.projs_in_abs hh p) (ih p)

theorem ProjInputs.activeBorrowsMutData_eq_nil_of_hasMutBorrows_false
    {Ω : State} {ρ : RegionVar} {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs)
    (hnoMut : ∀ τ ∈ τs, τ.hasMutBorrows = Bool.false) :
    vals.flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    simp [List.flatMap_append,
      ProjInput.activeBorrowsMutData_eq_nil_of_hasMutBorrows_false hh (hnoMut _ (.head _)),
      ih (fun τ hτ => hnoMut τ (.tail _ hτ))]

theorem ProjInputs.containsLoan_vals {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs) {ℓ : Loan}
    (hu : ∃ u ∈ vals, u.containsLoan ℓ = Bool.true) :
    (∃ v ∈ vs, v.containsLoan ℓ = Bool.true) ∨ Ω.containsLoan ℓ := by
  induction h with
  | nil => obtain ⟨_, hm, _⟩ := hu; cases hm
  | cons hh _ ih =>
    obtain ⟨u, hm, huc⟩ := hu
    rcases List.mem_append.mp hm with hm₁ | hm₂
    · rcases ProjInput.containsLoan_vals hh ⟨u, hm₁, huc⟩ with hv | hΩ
      · exact Or.inl ⟨_, .head _, hv⟩
      · exact Or.inr hΩ
    · rcases ih ⟨u, hm₂, huc⟩ with ⟨v, hv, hvc⟩ | hΩ
      · exact Or.inl ⟨v, .tail _ hv, hvc⟩
      · exact Or.inr hΩ

theorem ProjInputs.containsLoan_projs {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs) {ℓ : Loan}
    (hp : ∃ p ∈ projs, p.containsLoan ℓ = Bool.true) :
    ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
  induction h with
  | nil => obtain ⟨_, hm, _⟩ := hp; cases hm
  | cons hh _ ih =>
    obtain ⟨p, hm, hpc⟩ := hp
    rcases List.mem_append.mp hm with hm₁ | hm₂
    · exact ⟨_, .head _, ProjInput.containsLoan_projs hh ⟨p, hm₁, hpc⟩⟩
    · obtain ⟨v, hv, hvc⟩ := ih ⟨p, hm₂, hpc⟩
      exact ⟨v, .tail _ hv, hvc⟩

theorem ProjInputs.containsSym_projs {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs) {σ : SymId}
    (hp : ∃ p ∈ projs, p.containsSym σ = Bool.true) :
    ∃ v ∈ vs, v.containsSym σ = Bool.true := by
  induction h with
  | nil => obtain ⟨_, hm, _⟩ := hp; cases hm
  | cons hh _ ih =>
    obtain ⟨p, hm, hpc⟩ := hp
    rcases List.mem_append.mp hm with hm₁ | hm₂
    · exact ⟨_, .head _, ProjInput.containsSym_projs hh ⟨p, hm₁, hpc⟩⟩
    · obtain ⟨v, hv, hvc⟩ := ih ⟨p, hm₂, hpc⟩
      exact ⟨v, .tail _ hv, hvc⟩

/-! ### `InstSig.projPartitionOk` & `opaqueSharedRetOk` Pure Structural Lemmas -/

private theorem perm_cons_eraseIdx_of_lt {α : Type} :
    ∀ {xs : List α} {i : Nat} (hi : i < xs.length), xs.Perm (xs[i] :: xs.eraseIdx i)
  | x :: xs, 0, _ => by simp
  | x :: xs, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (perm_cons_eraseIdx_of_lt (Nat.lt_of_succ_lt_succ hi)).cons x |>.trans
      (List.Perm.swap _ _ _)

private theorem findIdx?_eq_some_iff {α : Type} {p : α → Bool} {xs : List α} {i : Nat}
    (h : xs.findIdx? p = some i) :
    ∃ hi : i < xs.length, p (xs[i]'hi) = Bool.true := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findIdx?_cons] at h
    cases hx : p x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      obtain ⟨hj_lt, hj_p⟩ := ih hj
      exact ⟨Nat.succ_lt_succ hj_lt, hj_p⟩
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_lt_succ _, hx⟩

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | cons hhd htl ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, .head _, hhd⟩
    · obtain ⟨b, hb, hr⟩ := ih ha'
      exact ⟨b, .tail _ hb, hr⟩

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {b : β} (hb : b ∈ ys) : ∃ a ∈ xs, R a b := by
  induction h with
  | nil => cases hb
  | cons hhd htl ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, .head _, hhd⟩
    · obtain ⟨a, ha, hr⟩ := ih hb'
      exact ⟨a, .tail _ ha, hr⟩

theorem matchProjLists_exists_perm {bs ls : List (Ty × List RegionVar)}
    (h : matchProjLists bs ls = Bool.true) :
    ∃ ls', ls.Perm ls' ∧ List.Forall₂ (fun b l => projMaskMatch l.1 l.2 b.1 b.2 = Bool.true) bs ls' := by
  induction bs generalizing ls with
  | nil =>
    cases ls with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons _ _ => simp [matchProjLists] at h
  | cons b bs ih =>
    rcases b with ⟨τ', R'⟩
    simp only [matchProjLists] at h
    cases hfind : ls.findIdx? (fun (τ, R) => projMaskMatch τ R τ' R') with
    | none => simp [hfind] at h
    | some idx =>
      simp only [hfind] at h
      obtain ⟨hi, hp⟩ := findIdx?_eq_some_iff hfind
      obtain ⟨ls'', hperm, hfa⟩ := ih h
      refine ⟨ls[idx] :: ls'', (perm_cons_eraseIdx_of_lt hi).trans (hperm.cons _), .cons hp hfa⟩

theorem matchProjLists_length_eq {bs ls : List (Ty × List RegionVar)}
    (h : matchProjLists bs ls = Bool.true) : bs.length = ls.length := by
  obtain ⟨ls', hperm, hfa⟩ := matchProjLists_exists_perm h
  exact hfa.length_eq.trans hperm.length_eq.symm

theorem matchProjLists_mem_left {bs ls : List (Ty × List RegionVar)}
    (h : matchProjLists bs ls = Bool.true) {b : Ty × List RegionVar} (hb : b ∈ bs) :
    ∃ l ∈ ls, projMaskMatch l.1 l.2 b.1 b.2 = Bool.true := by
  obtain ⟨ls', hperm, hfa⟩ := matchProjLists_exists_perm h
  obtain ⟨l, hl', hmatch⟩ := forall₂_mem_left hfa hb
  exact ⟨l, hperm.mem_iff.mpr hl', hmatch⟩

theorem matchProjLists_mem_right {bs ls : List (Ty × List RegionVar)}
    (h : matchProjLists bs ls = Bool.true) {l : Ty × List RegionVar} (hl : l ∈ ls) :
    ∃ b ∈ bs, projMaskMatch l.1 l.2 b.1 b.2 = Bool.true := by
  obtain ⟨ls', hperm, hfa⟩ := matchProjLists_exists_perm h
  obtain ⟨b, hb, hmatch⟩ := forall₂_mem_right hfa (hperm.mem_iff.mp hl)
  exact ⟨b, hb, hmatch⟩

theorem InstSig.projPartitionOk_mem {Ω : State} {inProjs : List AbsProj}
    (h : InstSig.projPartitionOk Ω inProjs = Bool.true)
    {σ : SymId} {τ' : Ty} {R' : List RegionVar}
    (hmem : .projBorrows σ τ' R' ∈ inProjs) :
    maskCoverEq
      (inProjs.filterMap fun | .projBorrows σ' τ' R' => if σ' == σ then some (τ', R') else none | _ => none)
      (Ω.abs.flatMap fun A => A.projs.filterMap fun | .projLoans σ' τ R => if σ' == σ then some (τ, R) else none | _ => none) = Bool.true := by
  simp only [InstSig.projPartitionOk, List.all_eq_true, mem_dedupSymsAux, List.mem_filterMap,
    List.not_mem_nil, not_false_eq_true, and_true] at h
  apply h σ
  exact ⟨.projBorrows σ τ' R', hmem, rfl⟩

theorem opaqueSharedRetOk_forall₂ {argVals : List Val} {paramTys : List Ty} {retTy : Ty}
    (h : opaqueSharedRetOk argVals paramTys retTy = Bool.true) :
    List.Forall₂ (fun v τ => opaqueSharedRetArgOk v τ retTy = Bool.true) argVals paramTys := by
  induction argVals generalizing paramTys with
  | nil =>
    cases paramTys with
    | nil => exact .nil
    | cons _ _ => simp [opaqueSharedRetOk] at h
  | cons v vs ih =>
    cases paramTys with
    | nil => simp [opaqueSharedRetOk] at h
    | cons τ τs =>
      simp only [opaqueSharedRetOk, Bool.and_eq_true] at h
      exact .cons h.1 (ih h.2)

theorem opaqueSharedRetArgOk_sharedOpaque {ℓ : Loan} {τ_b τ_in retTy : Ty} {ρ_b : RegionVar}
    (h : opaqueSharedRetArgOk (.borrowShr ℓ τ_b) (.ref ρ_b τ_in) retTy = Bool.true)
    (hbor : τ_in.hasBorrows = Bool.true)
    (hnoTopRef : τ_in.hasTopRef = Bool.false) :
    ∀ r ∈ τ_in.allRegions, r = ρ_b ∨ retTy.containsRegion r = Bool.false := by
  have hnoUnf := Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTopRef
  simp only [opaqueSharedRetArgOk, hbor, hnoUnf, Bool.not_false, Bool.and_true, ↓reduceIte,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact h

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
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.params) :
    Ω₁ (.var x) = some (.bot τ) := by
  cases hfinal <;> exact FunDecl.finalSymState_param_bot (InitSym.nodup_vars hinit) hmem _ _

theorem FinalSym.lookup?_local_bot {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.locals) :
    Ω₁ (.var x) = some (.bot τ) := by
  cases hfinal <;> exact FunDecl.finalSymState_local_bot (InitSym.nodup_vars hinit) hmem _ _

theorem FinalSym.lookup?_unnamed_none {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) (u : Unnamed) :
    Ω₁ (.unnamed u) = none := by
  cases hfinal <;> exact FunDecl.finalSymState_unnamed_none fd _ _ u

theorem FinalSym.lookup?_other {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) {x : LLBC.Var}
    (hret : x ≠ fd.retVar) (hp : x ∉ fd.params.map Prod.fst) (hl : x ∉ fd.locals.map Prod.fst) :
    Ω₁ (.var x) = none := by
  cases hfinal <;> exact FunDecl.finalSymState_other hret hp hl _ _

theorem FinalSymPanic.lookup?_retVar_bot {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁) :
    Ω₁ (.var fd.retVar) = some (.bot fd.retTy) := by
  cases hfinal <;> exact FunDecl.finalSymState_retVar fd (.bot fd.retTy) _

theorem FinalSymPanic.lookup?_param_bot {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.params) :
    Ω₁ (.var x) = some (.bot τ) := by
  cases hfinal <;> exact FunDecl.finalSymState_param_bot (InitSym.nodup_vars hinit) hmem _ _

theorem FinalSymPanic.lookup?_local_bot {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁)
    {x : LLBC.Var} {τ : Ty} (hmem : (x, τ) ∈ fd.locals) :
    Ω₁ (.var x) = some (.bot τ) := by
  cases hfinal <;> exact FunDecl.finalSymState_local_bot (InitSym.nodup_vars hinit) hmem _ _

theorem FinalSymPanic.lookup?_unnamed_none {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁) (u : Unnamed) :
    Ω₁ (.unnamed u) = none := by
  cases hfinal <;> exact FunDecl.finalSymState_unnamed_none fd _ _ u

theorem FinalSymPanic.lookup?_other {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁) {x : LLBC.Var}
    (hret : x ≠ fd.retVar) (hp : x ∉ fd.params.map Prod.fst) (hl : x ∉ fd.locals.map Prod.fst) :
    Ω₁ (.var x) = none := by
  cases hfinal <;> exact FunDecl.finalSymState_other hret hp hl _ _

private theorem lookupRegionAbsId?_mem_inj :
    ∀ {ids : List AbsId} {rs : List RegionVar},
      ids.length = rs.length → ids.Nodup → rs.Nodup →
      (∀ r ∈ rs, ∃ id ∈ ids, lookupRegionAbsId? (ids.zip rs) r = some id) ∧
      (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, ∀ id,
        lookupRegionAbsId? (ids.zip rs) r₁ = some id →
        lookupRegionAbsId? (ids.zip rs) r₂ = some id → r₁ = r₂)
  | [], [], _, _, _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | id :: ids, r :: rs, hlen, hidNd, hrNd => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.nodup_cons] at hidNd hrNd
    have ih := lookupRegionAbsId?_mem_inj hlen hidNd.2 hrNd.2
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_rs
      · exact ⟨id, List.mem_cons_self, by simp [lookupRegionAbsId?]⟩
      · have hne : (r == x) = Bool.false := beq_false_of_ne (fun h => hrNd.1 (h ▸ hx_rs))
        obtain ⟨id', hid', hlk⟩ := ih.1 x hx_rs
        refine ⟨id', List.mem_cons_of_mem _ hid', ?_⟩
        simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons, hne,
          Bool.false_eq_true, ↓reduceIte]
        exact hlk
    · intro x₁ hx₁ x₂ hx₂ id₀ hlk₁ hlk₂
      rcases List.mem_cons.mp hx₁ with rfl | hx₁_rs <;> rcases List.mem_cons.mp hx₂ with rfl | hx₂_rs
      · rfl
      · have hne : (x₁ == x₂) = Bool.false := beq_false_of_ne (fun h => hrNd.1 (h ▸ hx₂_rs))
        simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons, beq_self_eq_true,
          ↓reduceIte, Option.some.injEq] at hlk₁
        simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons, hne,
          Bool.false_eq_true, ↓reduceIte] at hlk₂
        obtain ⟨id', hid', hlk'⟩ := ih.1 x₂ hx₂_rs
        dsimp only [lookupRegionAbsId?] at hlk'
        rw [hlk'] at hlk₂; cases hlk₂; cases hlk₁; exact False.elim (hidNd.1 hid')
      · have hne : (x₂ == x₁) = Bool.false := beq_false_of_ne (fun h => hrNd.1 (h ▸ hx₁_rs))
        simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons, hne,
          Bool.false_eq_true, ↓reduceIte] at hlk₁
        simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons, beq_self_eq_true,
          ↓reduceIte, Option.some.injEq] at hlk₂
        obtain ⟨id', hid', hlk'⟩ := ih.1 x₁ hx₁_rs
        dsimp only [lookupRegionAbsId?] at hlk'
        rw [hlk'] at hlk₁; cases hlk₁; cases hlk₂; exact False.elim (hidNd.1 hid')
      · have hne₁ : (r == x₁) = Bool.false := beq_false_of_ne (fun h => hrNd.1 (h ▸ hx₁_rs))
        have hne₂ : (r == x₂) = Bool.false := beq_false_of_ne (fun h => hrNd.1 (h ▸ hx₂_rs))
        simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons, hne₁,
          Bool.false_eq_true, ↓reduceIte] at hlk₁
        simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons, hne₂,
          Bool.false_eq_true, ↓reduceIte] at hlk₂
        exact ih.2 x₁ hx₁_rs x₂ hx₂_rs id₀ hlk₁ hlk₂

theorem buildNestedAbsList_absId_mem
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlen : absIds.length = regions.length) (hlenPipe : pipeIds.length = nestedInner.length)
    (hnd : (absIds ++ pipeIds).Nodup) (hndReg : regions.Nodup) (hndNested : nestedInner.Nodup)
    {A : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr) :
    A.absId ∈ absIds ++ pipeIds := by
  have hndSplit := List.nodup_append.mp hnd
  have hm := (lookupRegionAbsId?_mem_inj hlen hndSplit.1 hndReg).1
  have hp := (lookupRegionAbsId?_mem_inj hlenPipe hndSplit.2.1 hndNested).1
  simp only [buildNestedAbsList, List.mem_flatMap] at hA
  rcases hA with ⟨ρ, hρ, hmem⟩
  split at hmem
  · rename_i hnest
    have hρ_nest : ρ ∈ nestedInner := List.contains_iff_mem.mp hnest
    obtain ⟨id_m, hid_m, hlk_m⟩ := hm ρ hρ
    obtain ⟨id_p, hid_p, hlk_p⟩ := hp ρ hρ_nest
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [hlk_m, hlk_p, hid_m, hid_p]
  · obtain ⟨id_m, hid_m, hlk_m⟩ := hm ρ hρ
    simp only [List.mem_singleton] at hmem; subst hmem
    simp [hlk_m, hid_m]

private theorem flatMap_nodup_of_nodup {α β : Type} {f : α → List β} :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, (f x).Nodup) →
    (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b ∈ f x, b ∉ f y) →
    (xs.flatMap f).Nodup
  | [], _, _, _ => .nil
  | x :: xs, hnd, hfx, hdisj => by
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hfx x List.mem_cons_self, flatMap_nodup_of_nodup hnd.2
        (fun y hy => hfx y (List.mem_cons_of_mem _ hy))
        (fun a ha b hb hne => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hne),
      ?_⟩
    intro b hbx c hcy heq
    subst heq
    rw [List.mem_flatMap] at hcy
    rcases hcy with ⟨y, hy, hby⟩
    exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
      (fun heq => hnd.1 (heq ▸ hy)) b hbx hby

private theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => .nil
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => hnd.1 (List.mem_filter.mp h).1, list_nodup_filter p hnd.2⟩
    · exact list_nodup_filter p hnd.2

theorem buildNestedAbsList_absId_nodup
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (hlen : absIds.length = regions.length) (hlenPipe : pipeIds.length = nestedInner.length)
    (hnd : (absIds ++ pipeIds).Nodup) (hndReg : regions.Nodup) (hndNested : nestedInner.Nodup)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    ((buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr).map
      RegionAbs.absId).Nodup := by
  have hndSplit := List.nodup_append.mp hnd
  have hm := lookupRegionAbsId?_mem_inj hlen hndSplit.1 hndReg
  have hp := lookupRegionAbsId?_mem_inj hlenPipe hndSplit.2.1 hndNested
  have hdisj := hndSplit.2.2
  rw [buildNestedAbsList, List.map_flatMap]
  refine flatMap_nodup_of_nodup hndReg ?_ ?_
  · intro ρ hρ
    obtain ⟨id_m, hid_m, hlk_m⟩ := hm.1 ρ hρ
    split
    · rename_i hnest
      have hρ_nest : ρ ∈ nestedInner := List.contains_iff_mem.mp hnest
      obtain ⟨id_p, hid_p, hlk_p⟩ := hp.1 ρ hρ_nest
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        List.nodup_nil, not_false_eq_true, and_true, hlk_m, hlk_p, Option.getD_some]
      exact fun (heq : id_p = id_m) => hdisj id_m hid_m id_p hid_p heq.symm
    · simp
  · intro ρ₁ hρ₁ ρ₂ hρ₂ hne a ha₁ ha₂
    obtain ⟨id_m₁, hid_m₁, hlk_m₁⟩ := hm.1 ρ₁ hρ₁
    obtain ⟨id_m₂, hid_m₂, hlk_m₂⟩ := hm.1 ρ₂ hρ₂
    have parseElem : ∀ {ρ : RegionVar} {id_m : AbsId},
        ρ ∈ regions → id_m ∈ absIds → lookupRegionAbsId? (absIds.zip regions) ρ = some id_m →
        a ∈ (if nestedInner.contains ρ = Bool.true then
            [{ absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0, regions := [ρ],
               vals := pipeVals ρ, projs := pipeProjs ρ,
               waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)),
               edgeOutTys := [((lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, pipeChildTys ρ)],
               noPureShr := noPureShr },
             { absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, regions := [ρ],
               vals := mainVals ρ, projs := mainProjs ρ,
               waitsOn := [(lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0],
               edgeOutTys := [],
               noPureShr := noPureShr }]
          else
            [{ absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, regions := [ρ],
               vals := mainVals ρ, projs := mainProjs ρ, waitsOn := [],
               edgeOutTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
                 fun r_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map
                   fun id_pipe => (id_pipe, outerEdgeTys ρ r_in),
               noPureShr := noPureShr }]).map RegionAbs.absId →
        (a = id_m ∧ id_m ∈ absIds ∧ lookupRegionAbsId? (absIds.zip regions) ρ = some id_m) ∨
        (∃ id_p ∈ pipeIds, ρ ∈ nestedInner ∧ a = id_p ∧
          lookupRegionAbsId? (pipeIds.zip nestedInner) ρ = some id_p) := by
      intro ρ id_m _ hid_m hlk_m ha
      split at ha
      · rename_i hnest
        have hρn : ρ ∈ nestedInner := List.contains_iff_mem.mp hnest
        obtain ⟨id_p, hid_p, hlk_p⟩ := hp.1 ρ hρn
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
          hlk_m, hlk_p, Option.getD_some] at ha
        rcases ha with rfl | rfl
        · exact .inr ⟨a, hid_p, hρn, rfl, hlk_p⟩
        · exact .inl ⟨rfl, hid_m, hlk_m⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hlk_m, Option.getD_some] at ha
        exact .inl ⟨ha, hid_m, hlk_m⟩
    rcases parseElem hρ₁ hid_m₁ hlk_m₁ ha₁ with ⟨rfl, hid₁, hlk₁⟩ | ⟨id_p₁, hid_p₁, hρn₁, rfl, hlk_p₁⟩ <;>
    rcases parseElem hρ₂ hid_m₂ hlk_m₂ ha₂ with ⟨heq, hid₂, hlk₂⟩ | ⟨id_p₂, hid_p₂, hρn₂, heq, hlk_p₂⟩
    · subst heq; exact hne (hm.2 ρ₁ hρ₁ ρ₂ hρ₂ a hlk₁ hlk₂)
    · subst heq; exact hdisj a hid₁ a hid_p₂ rfl
    · subst heq; exact hdisj a hid₂ a hid_p₁ rfl
    · subst heq; exact hne (hp.2 ρ₁ hρn₁ ρ₂ hρn₂ a hlk_p₁ hlk_p₂)

private theorem nodup_filterMap_of_inj {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, xs.Nodup →
    (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, ∀ b, f x₁ = some b → f x₂ = some b → x₁ = x₂) →
    (xs.filterMap f).Nodup
  | [], _, _ => .nil
  | x :: xs, hnd, hinj => by
    simp only [List.nodup_cons] at hnd
    have hrest : (xs.filterMap f).Nodup :=
      nodup_filterMap_of_inj hnd.2 (fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact hrest
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hb => ?_, hrest⟩
      rw [List.mem_filterMap] at hb
      rcases hb with ⟨y, hy, hfy⟩
      have hxy := hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) b hfx hfy
      exact hnd.1 (hxy ▸ hy)

theorem buildNestedAbsList_consumers_nodup
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hnd : (absIds ++ pipeIds).Nodup) (hndNested : nestedInner.Nodup)
    {A : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr) :
    A.consumers.Nodup := by
  have hp := lookupRegionAbsId?_mem_inj hlenPipe (List.nodup_append.mp hnd).2.1 hndNested
  simp only [buildNestedAbsList, List.mem_flatMap] at hA
  rcases hA with ⟨ρ, _, hmem⟩
  split at hmem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [RegionAbs.consumers]
  · simp only [List.mem_singleton] at hmem
    subst hmem
    have hmap :
        (RegionAbs.consumers
          { absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
            regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ, waitsOn := []
            edgeOutTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
              fun r_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map
                fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
            noPureShr := noPureShr }) =
        (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
          (lookupRegionAbsId? (pipeIds.zip nestedInner)) := by
      simp only [RegionAbs.consumers]
      induction nestedInner.filter (fun r_in => (outerOf r_in).contains ρ) with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.filterMap_cons]
        cases hlk : lookupRegionAbsId? (pipeIds.zip nestedInner) r with
        | none => exact ih
        | some id_p => simp [ih]
    rw [hmap]
    refine nodup_filterMap_of_inj (list_nodup_filter _ hndNested) ?_
    intro x₁ hx₁ x₂ hx₂
    exact hp.2 x₁ (List.mem_filter.mp hx₁).1 x₂ (List.mem_filter.mp hx₂).1

theorem buildNestedAbsList_consumers_subset_absId
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlen : absIds.length = regions.length) (hlenPipe : pipeIds.length = nestedInner.length)
    (hnd : (absIds ++ pipeIds).Nodup) (hndReg : regions.Nodup) (hndNested : nestedInner.Nodup)
    (hnestedSub : ∀ r ∈ nestedInner, r ∈ regions)
    {A : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr)
    {cid : AbsId} (hcid : cid ∈ A.consumers) :
    ∃ C ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr, C.absId = cid := by
  have hndSplit := List.nodup_append.mp hnd
  have hm := (lookupRegionAbsId?_mem_inj hlen hndSplit.1 hndReg).1
  have hp := (lookupRegionAbsId?_mem_inj hlenPipe hndSplit.2.1 hndNested).1
  have hA' := hA
  simp only [buildNestedAbsList, List.mem_flatMap] at hA'
  rcases hA' with ⟨ρ, hρ, hmem⟩
  split at hmem
  · rename_i hnest
    have hρn : ρ ∈ nestedInner := List.contains_iff_mem.mp hnest
    obtain ⟨id_m, _, hlk_m⟩ := hm ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [RegionAbs.consumers, List.map_cons, List.map_nil, List.mem_singleton, hlk_m,
        Option.getD_some] at hcid
      subst hcid
      refine ⟨{ absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, regions := [ρ],
                vals := mainVals ρ, projs := mainProjs ρ,
                waitsOn := [(lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0],
                edgeOutTys := [], noPureShr := noPureShr }, ?_, by simp [hlk_m]⟩
      rw [buildNestedAbsList, List.mem_flatMap]
      refine ⟨ρ, hρ, ?_⟩
      simp only [hnest, ↓reduceIte]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · simp [RegionAbs.consumers] at hcid
  · simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [RegionAbs.consumers, List.mem_map, List.mem_filterMap, List.mem_filter,
      Option.map_eq_some_iff] at hcid
    rcases hcid with ⟨⟨_, _⟩, ⟨r_in, ⟨hr_in, _⟩, id_p, hlk_p, heq_pair⟩, heq_cid⟩
    cases heq_pair; cases heq_cid
    have hr_reg : r_in ∈ regions := hnestedSub r_in hr_in
    have hr_nest : nestedInner.contains r_in = Bool.true := List.contains_iff_mem.mpr hr_in
    refine ⟨{ absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).getD 0, regions := [r_in],
              vals := pipeVals r_in, projs := pipeProjs r_in,
              waitsOn := (outerOf r_in).filterMap (lookupRegionAbsId? (absIds.zip regions)),
              edgeOutTys := [((lookupRegionAbsId? (absIds.zip regions) r_in).getD 0, pipeChildTys r_in)],
              noPureShr := noPureShr }, ?_, by simp [hlk_p]⟩
    rw [buildNestedAbsList, List.mem_flatMap]
    refine ⟨r_in, hr_reg, ?_⟩
    simp only [hr_nest, ↓reduceIte]
    exact List.mem_cons_self

theorem buildNestedAbsList_transpose_coherence
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlen : absIds.length = regions.length) (hlenPipe : pipeIds.length = nestedInner.length)
    (hnd : (absIds ++ pipeIds).Nodup) (hndReg : regions.Nodup) (hndNested : nestedInner.Nodup)
    (houterSub : ∀ r_in ∈ nestedInner, ∀ r_out ∈ outerOf r_in, r_out ∈ regions ∧ r_out ∉ nestedInner)
    {A C : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr)
    (hC : C ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr) :
    C.absId ∈ A.consumers ↔ A.absId ∈ C.waitsOn := by
  have hndSplit := List.nodup_append.mp hnd
  have hm := lookupRegionAbsId?_mem_inj hlen hndSplit.1 hndReg
  have hp := lookupRegionAbsId?_mem_inj hlenPipe hndSplit.2.1 hndNested
  have hdisj := hndSplit.2.2
  simp only [buildNestedAbsList, List.mem_flatMap] at hA hC
  rcases hA with ⟨ρA, hρA, hmemA⟩
  rcases hC with ⟨ρC, hρC, hmemC⟩
  obtain ⟨id_mA, hid_mA, hlk_mA⟩ := hm.1 ρA hρA
  obtain ⟨id_mC, hid_mC, hlk_mC⟩ := hm.1 ρC hρC
  split at hmemA
  · rename_i hnestA
    have hρAn : ρA ∈ nestedInner := List.contains_iff_mem.mp hnestA
    obtain ⟨id_pA, hid_pA, hlk_pA⟩ := hp.1 ρA hρAn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemA
    rcases hmemA with rfl | rfl
    · split at hmemC
      · rename_i hnestC
        have hρCn : ρC ∈ nestedInner := List.contains_iff_mem.mp hnestC
        obtain ⟨id_pC, hid_pC, hlk_pC⟩ := hp.1 ρC hρCn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemC
        rcases hmemC with rfl | rfl
        · constructor
          · intro hc
            simp only [RegionAbs.consumers, List.map_cons, List.map_nil, List.mem_singleton,
              hlk_pC, hlk_mA, Option.getD_some] at hc
            exact False.elim (hdisj id_mA hid_mA id_pC hid_pC hc.symm)
          · intro hw
            simp only [List.mem_filterMap, hlk_pA, Option.getD_some] at hw
            rcases hw with ⟨r_out, hr_out, hlk_out⟩
            have hr_reg := (houterSub ρC hρCn r_out hr_out).1
            obtain ⟨id_out, hid_out, hlk_out'⟩ := hm.1 r_out hr_reg
            rw [hlk_out'] at hlk_out
            cases hlk_out
            exact False.elim (hdisj _ hid_out _ hid_pA rfl)
        · simp only [RegionAbs.consumers, List.map_cons, List.map_nil, List.mem_singleton,
            hlk_mC, hlk_mA, hlk_pA, hlk_pC, Option.getD_some]
          constructor
          · intro heq
            have hρeq := hm.2 ρC hρC ρA hρA id_mC hlk_mC (heq ▸ hlk_mA)
            subst hρeq
            rw [hlk_pC] at hlk_pA
            cases hlk_pA; rfl
          · intro heq
            have hρeq := hp.2 ρA hρAn ρC hρCn id_pA hlk_pA (heq ▸ hlk_pC)
            subst hρeq
            rw [hlk_mC] at hlk_mA
            cases hlk_mA; rfl
      · rename_i hnotC
        simp only [List.mem_singleton] at hmemC
        subst hmemC
        simp only [RegionAbs.consumers, List.map_cons, List.map_nil, List.mem_singleton,
          hlk_mC, hlk_mA, Option.getD_some, List.not_mem_nil, iff_false]
        intro heq
        have hρeq := hm.2 ρC hρC ρA hρA id_mC hlk_mC (heq ▸ hlk_mA)
        subst hρeq
        exact hnotC hnestA
    · simp only [RegionAbs.consumers, List.map_nil, List.not_mem_nil, false_iff]
      intro hw
      split at hmemC
      · rename_i hnestC
        have hρCn : ρC ∈ nestedInner := List.contains_iff_mem.mp hnestC
        obtain ⟨id_pC, hid_pC, hlk_pC⟩ := hp.1 ρC hρCn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemC
        rcases hmemC with rfl | rfl
        · simp only [List.mem_filterMap, hlk_mA, Option.getD_some] at hw
          rcases hw with ⟨r_out, hr_out, hlk_out⟩
          have hr_spec := houterSub ρC hρCn r_out hr_out
          have hρeq := hm.2 r_out hr_spec.1 ρA hρA id_mA hlk_out hlk_mA
          exact hr_spec.2 (hρeq ▸ hρAn)
        · simp only [List.mem_singleton, hlk_pC, hlk_mA, Option.getD_some] at hw
          exact hdisj id_mA hid_mA id_pC hid_pC hw
      · simp only [List.mem_singleton] at hmemC
        subst hmemC
        simp at hw
  · rename_i hnotA
    simp only [List.mem_singleton] at hmemA
    subst hmemA
    split at hmemC
    · rename_i hnestC
      have hρCn : ρC ∈ nestedInner := List.contains_iff_mem.mp hnestC
      obtain ⟨id_pC, hid_pC, hlk_pC⟩ := hp.1 ρC hρCn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemC
      rcases hmemC with rfl | rfl
      · constructor
        · intro hc
          simp only [RegionAbs.consumers, List.mem_map, List.mem_filterMap, List.mem_filter,
            Option.map_eq_some_iff, hlk_pC, Option.getD_some] at hc
          rcases hc with ⟨⟨_, _⟩, ⟨r_in, ⟨hr_in, hr_cont⟩, id_p, hlk_p, heq_pair⟩, heq_id⟩
          cases heq_pair; cases heq_id
          have hρeq := hp.2 r_in hr_in ρC hρCn _ hlk_p hlk_pC
          subst hρeq
          simp only [List.mem_filterMap, hlk_mA, Option.getD_some]
          exact ⟨ρA, List.contains_iff_mem.mp hr_cont, hlk_mA⟩
        · intro hw
          simp only [List.mem_filterMap, hlk_mA, Option.getD_some] at hw
          rcases hw with ⟨r_out, hr_out, hlk_out⟩
          have hr_spec := houterSub ρC hρCn r_out hr_out
          have hρeq := hm.2 r_out hr_spec.1 ρA hρA id_mA hlk_out hlk_mA
          subst hρeq
          simp only [RegionAbs.consumers, List.mem_map, List.mem_filterMap, List.mem_filter,
            Option.map_eq_some_iff, hlk_pC, Option.getD_some]
          exact ⟨(id_pC, outerEdgeTys r_out ρC),
            ⟨ρC, ⟨hρCn, List.contains_iff_mem.mpr hr_out⟩, id_pC, hlk_pC, rfl⟩, rfl⟩
      · constructor
        · intro hc
          simp only [RegionAbs.consumers, List.mem_map, List.mem_filterMap, List.mem_filter,
            Option.map_eq_some_iff, hlk_mC, Option.getD_some] at hc
          rcases hc with ⟨⟨_, _⟩, ⟨r_in, ⟨hr_in, _⟩, id_p, hlk_p, heq_pair⟩, heq_id⟩
          cases heq_pair; cases heq_id
          obtain ⟨id_p', hid_p', hlk_p'⟩ := hp.1 r_in hr_in
          rw [hlk_p'] at hlk_p; cases hlk_p
          exact False.elim (hdisj _ hid_mC _ hid_p' rfl)
        · intro hw
          simp only [List.mem_singleton, hlk_pC, hlk_mA, Option.getD_some] at hw
          exact False.elim (hdisj id_mA hid_mA id_pC hid_pC hw)
    · rename_i hnotC
      simp only [List.mem_singleton] at hmemC
      subst hmemC
      simp only [RegionAbs.consumers, List.mem_map, List.mem_filterMap, List.mem_filter,
        Option.map_eq_some_iff, hlk_mC, Option.getD_some, List.not_mem_nil,
        iff_false]
      rintro ⟨⟨_, _⟩, ⟨r_in, ⟨hr_in, _⟩, id_p, hlk_p, heq_pair⟩, heq_id⟩
      cases heq_pair; cases heq_id
      obtain ⟨id_p', hid_p', hlk_p'⟩ := hp.1 r_in hr_in
      rw [hlk_p'] at hlk_p; cases hlk_p
      exact hdisj _ hid_mC _ hid_p' rfl

@[simp] theorem mkStaticOutAbs_filter_not_isStatic (staticId : AbsId) (vals : List Val) :
    (mkStaticOutAbs staticId vals).filter (!·.isStatic) = [] := by
  dsimp only [mkStaticOutAbs]
  split
  · rfl
  · simp [RegionAbs.isStatic]

theorem mkStaticOutAbs_absId_nodup (staticId : AbsId) (vals : List Val) :
    ((mkStaticOutAbs staticId vals).map RegionAbs.absId).Nodup := by
  dsimp only [mkStaticOutAbs]
  split <;> simp

theorem mem_mkStaticOutAbs_absId {staticId : AbsId} {vals : List Val} {A : RegionAbs}
    (hA : A ∈ mkStaticOutAbs staticId vals) :
    A.absId = staticId ∧ A.regions = [staticRegion] ∧ A.vals = vals ∧ A.projs = [] := by
  dsimp only [mkStaticOutAbs] at hA
  split at hA
  · simp at hA
  · simp only [List.mem_singleton] at hA
    subst hA
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem filter_not_isStatic_zip_map {absIds : List AbsId} {regions : List RegionVar}
    (f : AbsId × RegionVar → RegionAbs)
    (hnoStatic : regions.contains staticRegion = Bool.false)
    (hreg : ∀ p ∈ absIds.zip regions, (f p).regions = [p.2]) :
    ((absIds.zip regions).map f).filter (!·.isStatic) = (absIds.zip regions).map f := by
  rw [List.filter_eq_self]
  intro A hA
  rcases List.mem_map.mp hA with ⟨p, hp, rfl⟩
  have hr : p.2 ∈ regions := (List.of_mem_zip hp).2
  have hne : p.2 ≠ staticRegion := fun heq => by
    rw [heq] at hr
    rw [List.contains_iff_mem.mpr hr] at hnoStatic
    cases hnoStatic
  simp [RegionAbs.isStatic, hreg p hp, hne]

theorem InstSig.abs_nodup {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    (As.map RegionAbs.absId).Nodup := by
  cases hinst with
  | @mk A_in A_out absIds _ hlen hnodupAbs _ _ _ _ _ _ _ _ _ _ noPureShr staticId hstaticDisj _ _ _ _ =>
    have hmap : (((absIds.zip regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ],
           vals := (A_in ρ).1 ++ (A_out ρ).1,
           projs := (A_in ρ).2 ++ (A_out ρ).2,
           noPureShr := noPureShr } : RegionAbs))).map
        RegionAbs.absId) = absIds := by
      rw [List.map_map]
      exact map_fst_zip_eq_left hlen
    rw [List.map_append, hmap, List.nodup_append]
    refine ⟨hnodupAbs, mkStaticOutAbs_absId_nodup _ _, ?_⟩
    intro a ha b hb heq
    rcases List.mem_map.mp hb with ⟨B, hB, rfl⟩
    rw [(mem_mkStaticOutAbs_absId hB).1] at heq
    exact hstaticDisj (heq ▸ ha)
  | @mkNested _ _ _ _ _ _ absIds pipeIds _ _ _ hndReg hlen hlenPipe hndAbs _ _ _ _ _ _ _ _ _ _ _ pipeChildTys outerEdgeTys noPureShr staticId hstaticDisj _ _ _ _ =>
    rw [List.map_append, List.nodup_append]
    refine ⟨buildNestedAbsList_absId_nodup regions _ absIds pipeIds _ _ _ _ _
      hlen hlenPipe hndAbs hndReg (list_nodup_filter _ hndReg) pipeChildTys outerEdgeTys noPureShr,
      mkStaticOutAbs_absId_nodup _ _, ?_⟩
    intro a ha b hb heq
    rcases List.mem_map.mp ha with ⟨A, hA, rfl⟩
    rcases List.mem_map.mp hb with ⟨B, hB, rfl⟩
    have hmemA := buildNestedAbsList_absId_mem (pipeChildTys := pipeChildTys)
      (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) hlen hlenPipe hndAbs hndReg
      (list_nodup_filter _ hndReg) hA
    rw [(mem_mkStaticOutAbs_absId hB).1] at heq
    exact hstaticDisj (heq ▸ hmemA)

theorem InstSig.freshAbs {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    ∀ A ∈ As, Ω.FreshAbsId A.absId := by
  cases hinst with
  | mk _ _ hfresh _ _ _ _ _ _ _ _ _ _ _ _ hstaticFresh _ _ _ =>
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · rcases List.mem_map.mp hA with ⟨⟨id, ρ⟩, hz, rfl⟩
      exact hfresh id (List.of_mem_zip hz).1
    · rw [(mem_mkStaticOutAbs_absId hA).1]; exact hstaticFresh
  | @mkNested _ _ _ _ _ _ absIds pipeIds _ _ _ hndReg hlen hlenPipe hndAbs hfresh _ _ _ _ _ _ _ _ _ _ pipeChildTys outerEdgeTys noPureShr _ _ hstaticFresh _ _ _ =>
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · exact hfresh A.absId (buildNestedAbsList_absId_mem (pipeChildTys := pipeChildTys)
        (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr) hlen hlenPipe hndAbs hndReg
        (list_nodup_filter _ hndReg) hA)
    · rw [(mem_mkStaticOutAbs_absId hA).1]; exact hstaticFresh

theorem InstSig.abs_spec {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hnested : nestedInnerRegionsOf regions paramTys retTy = []) :
    ∃ (absIds : List AbsId) (A_in A_out : RegionVar → List Val × List AbsProj)
      (noPureShr : Bool) (staticId : AbsId),
      absIds.length = regions.length ∧ absIds.Nodup ∧
      (∀ id ∈ absIds, Ω.FreshAbsId id) ∧
      WellTypedArgs Ω regions argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputs Ω ρ argVals paramTys (A_in ρ).1 (A_in ρ).2) ∧
      ProjOutput Ω retTy v_out A_out ∧
      (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr)) ∧
      (∀ v ∈ argVals, ∀ ℓ,
        (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ) →
        v.containsLoan ℓ = Bool.false) ∧
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      opaqueSharedRetOk argVals paramTys retTy = Bool.true ∧
      staticId ∉ absIds ∧ Ω.FreshAbsId staticId ∧
      regions.contains staticRegion = Bool.false ∧
      paramTys.all Ty.staticShapeOk = Bool.true ∧
      retTy.staticShapeOk = Bool.true ∧
      As = (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_in ρ).1 ++ (A_out ρ).1
          projs := (A_in ρ).2 ++ (A_out ρ).2
          noPureShr := noPureShr }) ++
        mkStaticOutAbs staticId (A_out staticRegion).1 := by
  cases hinst with
  | @mk A_in A_out absIds _ hlen hnd hf ht hin hout hshr hdisj hpart hopaque _ _ noPureShr staticId hsd hsf hns hps hrs =>
    exact ⟨absIds, A_in, A_out, noPureShr, staticId, hlen, hnd, hf, ht, hin, hout, hshr, hdisj,
      hpart, hopaque, hsd, hsf, hns, hps, hrs, rfl⟩
  | @mkNested _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact False.elim (hne hnested)

theorem InstSig.abs_nested_spec {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hnested : nestedInnerRegionsOf regions paramTys retTy ≠ []) :
    ∃ (absIds pipeIds : List AbsId) (A_in A_out : RegionVar → List Val × List AbsProj)
      (A_in_dir A_in_nest : RegionVar → List Val)
      (P_in P_out : RegionVar → List AbsProj)
      (pipeChildTys : RegionVar → List DataTy)
      (outerEdgeTys : RegionVar → RegionVar → List DataTy)
      (noPureShr : Bool) (staticId : AbsId),
      hasSelfNestedMutTys paramTys retTy = Bool.false ∧
      regions.Nodup ∧
      absIds.length = regions.length ∧
      pipeIds.length = (nestedInnerRegionsOf regions paramTys retTy).length ∧
      (absIds ++ pipeIds).Nodup ∧
      (∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id) ∧
      WellTypedArgsNested Ω regions argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputsNested Ω ρ argVals paramTys
        (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ)) ∧
      (∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ) ∧
      ProjOutputNested Ω retTy v_out A_out P_out ∧
      (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr)) ∧
      (∀ v ∈ argVals, ∀ ℓ,
        (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ) →
        v.containsLoan ℓ = Bool.false) ∧
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      opaqueSharedRetOk argVals paramTys retTy = Bool.true ∧
      wellShapedNested2Sig regions paramTys retTy = Bool.true ∧
      nestedArgMutOrderOk regions argVals paramTys = Bool.true ∧
      staticId ∉ absIds ++ pipeIds ∧ Ω.FreshAbsId staticId ∧
      regions.contains staticRegion = Bool.false ∧
      paramTys.all Ty.staticShapeOk = Bool.true ∧
      retTy.staticShapeOk = Bool.true ∧
      As = buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
        (outerRegionsOfInnerTys paramTys retTy)
        (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
        (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        pipeChildTys outerEdgeTys noPureShr ++
        mkStaticOutAbs staticId (A_out staticRegion).1 := by
  cases hinst with
  | @mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnil _ _ _ _ _ _ _ _ =>
    exact False.elim (hnested hnil)
  | @mkNested A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _ _ hself hndReg hlen hlenPipe hndAbs
      hf ht hin hA_in_vals hout hshr hdisj hpart hopaque hws2 hord pipeChildTys outerEdgeTys noPureShr
      staticId hsd hsf hns hps hrs =>
      exact ⟨absIds, pipeIds, A_in, A_out, A_in_dir, A_in_nest, P_in, P_out, pipeChildTys, outerEdgeTys,
      noPureShr, staticId, hself, hndReg, hlen, hlenPipe, hndAbs,
      hf, ht, hin, hA_in_vals, hout, hshr, hdisj, hpart, hopaque, hws2, hord,
      hsd, hsf, hns, hps, hrs, rfl⟩

theorem InstSigPanic.abs_nodup {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As_panic : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As_panic) :
    (As_panic.map RegionAbs.absId).Nodup := by
  cases hinst with
  | @mk A_in absIds hlen hnodupAbs _ _ _ _ _ _ _ noPureShr _ _ _ =>
    have hmap : (((absIds.zip regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ],
           vals := (A_in ρ).1, projs := (A_in ρ).2, noPureShr := noPureShr } : RegionAbs))).map
        RegionAbs.absId) = absIds := by
      rw [List.map_map]
      exact map_fst_zip_eq_left hlen
    rw [hmap]; exact hnodupAbs
  | @mkNested _ _ _ _ absIds pipeIds _ _ hndReg hlen hlenPipe hndAbs _ _ _ _ _ _ _ _ pipeChildTys noPureShr _ _ _ =>
    exact buildNestedAbsList_absId_nodup regions _ absIds pipeIds _ _ _ _ _
      hlen hlenPipe hndAbs hndReg (list_nodup_filter _ hndReg) pipeChildTys (fun _ _ => []) noPureShr

theorem InstSigPanic.freshAbs {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As_panic : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As_panic) :
    ∀ A ∈ As_panic, Ω.FreshAbsId A.absId := by
  cases hinst with
  | mk _ _ hfresh _ _ _ _ _ _ _ _ _ _ =>
    intro A hA
    rcases List.mem_map.mp hA with ⟨⟨id, ρ⟩, hz, rfl⟩
    exact hfresh id (List.of_mem_zip hz).1
  | @mkNested _ _ _ _ absIds pipeIds _ _ hndReg hlen hlenPipe hndAbs hfresh _ _ _ _ _ _ _ pipeChildTys noPureShr _ _ _ =>
    intro A hA
    exact hfresh A.absId (buildNestedAbsList_absId_mem (pipeChildTys := pipeChildTys)
      (outerEdgeTys := fun _ _ => []) (noPureShr := noPureShr) hlen hlenPipe hndAbs hndReg
      (list_nodup_filter _ hndReg) hA)

theorem InstSigPanic.abs_spec {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As_panic : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As_panic)
    (hnested : nestedInnerRegionsOf regions paramTys retTy = []) :
    ∃ (absIds : List AbsId) (A_in : RegionVar → List Val × List AbsProj) (noPureShr : Bool),
      absIds.length = regions.length ∧ absIds.Nodup ∧
      (∀ id ∈ absIds, Ω.FreshAbsId id) ∧
      WellTypedArgs Ω regions argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputs Ω ρ argVals paramTys (A_in ρ).1 (A_in ρ).2) ∧
      (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr)) ∧
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      regions.contains staticRegion = Bool.false ∧
      paramTys.all Ty.staticShapeOk = Bool.true ∧
      retTy.staticShapeOk = Bool.true ∧
      As_panic = (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_in ρ).1
          projs := (A_in ρ).2
          noPureShr := noPureShr }) := by
  cases hinst with
  | @mk A_in absIds hlen hnd hf ht hin hshr hpart _ _ noPureShr hns hps hrs =>
    exact ⟨absIds, A_in, noPureShr, hlen, hnd, hf, ht, hin, hshr, hpart, hns, hps, hrs, rfl⟩
  | mkNested hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact False.elim (hne hnested)

theorem InstSigPanic.abs_nested_spec {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As_panic : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As_panic)
    (hnested : nestedInnerRegionsOf regions paramTys retTy ≠ []) :
    ∃ (absIds pipeIds : List AbsId) (A_in : RegionVar → List Val × List AbsProj)
      (A_in_dir A_in_nest : RegionVar → List Val) (P_in : RegionVar → List AbsProj)
      (pipeChildTys : RegionVar → List DataTy) (noPureShr : Bool),
      hasSelfNestedMutTys paramTys retTy = Bool.false ∧
      regions.Nodup ∧
      absIds.length = regions.length ∧
      pipeIds.length = (nestedInnerRegionsOf regions paramTys retTy).length ∧
      (absIds ++ pipeIds).Nodup ∧
      (∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id) ∧
      WellTypedArgsNested Ω regions argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputsNested Ω ρ argVals paramTys
        (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ)) ∧
      (∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ) ∧
      (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr)) ∧
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      wellShapedNested2Sig regions paramTys retTy = Bool.true ∧
      nestedArgMutOrderOk regions argVals paramTys = Bool.true ∧
      regions.contains staticRegion = Bool.false ∧
      paramTys.all Ty.staticShapeOk = Bool.true ∧
      retTy.staticShapeOk = Bool.true ∧
      As_panic = buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
        (outerRegionsOfInnerTys paramTys retTy)
        (fun _ => []) P_in
        (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
        pipeChildTys (fun _ _ => []) noPureShr := by
  cases hinst with
  | mk _ _ _ _ _ _ _ hnil _ _ _ _ _ =>
    exact False.elim (hnested hnil)
  | @mkNested A_in A_in_dir A_in_nest P_in absIds pipeIds _ hself hndReg hlen hlenPipe hndAbs
      hf ht hin hA_in_vals hshr hpart hws2 hord pipeChildTys noPureShr hns hps hrs =>
    exact ⟨absIds, pipeIds, A_in, A_in_dir, A_in_nest, P_in, pipeChildTys, noPureShr,
      hself, hndReg, hlen, hlenPipe, hndAbs, hf, ht, hin, hA_in_vals, hshr, hpart,
      hws2, hord, hns, hps, hrs, rfl⟩

/-! ## 4. `BorrowChecksSem` & `BorrowChecksITree` Region Compatibility -/

theorem BorrowChecksSem.fd_sig {E : LeanDev.ITree.Effect} {prog : Prog}
    {fnEnv : FnEnv E} {fd : FunDecl} {fnSem : FnSem E}
    (hbc : BorrowChecksSem prog fnEnv fd fnSem) :
    fd.regionsStaticWF = Bool.true := by
  rcases hbc with ⟨_, _, _, _, _, _, _, _, _, _, hwf, _⟩
  exact hwf

theorem BorrowChecksITree.fd_sig {E : LeanDev.ITree.Effect} {prog : Prog}
    {fnEnv : FnEnv E} {fd : FunDecl} {f_lean : FnLean E fd}
    (hbc : BorrowChecksITree prog fnEnv fd f_lean) :
    fd.regionsStaticWF = Bool.true :=
  BorrowChecksSem.fd_sig hbc

theorem BorrowChecksITreePanic.fd_sig {E : LeanDev.ITree.Effect} {prog : Prog}
    {fnEnv : FnEnv E} {fd : FunDecl} {f_lean : FnLeanPanic E fd}
    (hbc : BorrowChecksITreePanic prog fnEnv fd f_lean) :
    fd.regionsStaticWF = Bool.true :=
  BorrowChecksSem.fd_sig hbc

end LeanDev.LLBCSharp.IrisWP
