import LeanDev.LLBCSharp.IrisWP.HLLCReorgRefRules
import LeanDev.PL.Compilation
import LeanDev.Translation.Syntax

/-!
# Pure Static Call-Spec & Stack-Layout Infrastructure (`PureCallSpecFacts`)

`StepEval`-free, `StateWF`-free, `OwnVal`-free pure structural lemmas for:
1. `PL.compileFunDecl`, `InitSym`, and `initHLLCEnv` stack layout and variable distinctness.
2. `WellTypedArg`, `ProjOutput`, `ProjOutputList`, `InitExtern`, `InitExternList`,
   `ProjInput`, and `ProjInputs` size, loan-freedom, and `mutBorrowTysAt` structure.
3. `FinalSym` and `InstSig` pure state, abstraction, and freshness structure.
4. Type erasure (`eraseTySharp`, `eraseReturnTy`, `mkTupleTy`) and `HLLC.ValHasType []`
   compatibility for modular calls.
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

theorem InitSym.abs_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    ∃ A_out_params, ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out_params ∧
      Ω₀.abs = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_params ρ }) := by
  cases hinit with
  | mk _ _ _ hparams _ hA _ _ =>
    exact ⟨_, hparams, by simp [hA]⟩

theorem InitSym.abs_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    Ω₀.abs.length = fd.regions.length := by
  rcases InitSym.abs_eq hinit with ⟨_, _, hA⟩
  rw [hA, List.length_map, List.length_zip, InitSym.regions_length hinit, Nat.min_self]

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

def initHLLCEnv (fd : FunDecl) (argHVs : List HLLC.Val) : HLLCEnv :=
  setList HLLCEnv.empty ((fd.params.map (fun p => progVar p.1)).zip argHVs)

theorem initHLLCEnv_lookup?_of_ne_progVar (fd : FunDecl) (argHVs : List HLLC.Val)
    {y : LLBC.Var} (hy : ∀ x, y ≠ progVar x) :
    (initHLLCEnv fd argHVs).lookup? y = none := by
  refine (lookup?_setList_of_not_mem HLLCEnv.empty _ (fun hm => ?_)).trans (by rfl)
  rcases List.mem_map.mp hm with ⟨⟨v, _⟩, hz, rfl⟩
  rcases List.mem_map.mp (List.of_mem_zip hz).1 with ⟨p, _, hp⟩
  exact hy p.1 hp.symm

theorem initHLLCEnv_noTmpVars (fd : FunDecl) (argHVs : List HLLC.Val) :
    (initHLLCEnv fd argHVs).NoTmpVars :=
  fun idx => initHLLCEnv_lookup?_of_ne_progVar fd argHVs (fun x => (progVar_ne_tmpVar x idx).symm)

theorem InitSym.rho_noTmpVars {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (_hinit : InitSym fd absIds A_ext paramVals Ω₀) (argHVs : List HLLC.Val) :
    (initHLLCEnv fd argHVs).NoTmpVars :=
  initHLLCEnv_noTmpVars fd argHVs

theorem initHLLCEnv_lookup?_symVar_none (fd : FunDecl) (argHVs : List HLLC.Val) (σ : SymId) :
    (initHLLCEnv fd argHVs).lookup? (symVar σ) = none :=
  initHLLCEnv_lookup?_of_ne_progVar fd argHVs (fun x => (progVar_ne_symVar x σ).symm)

theorem initHLLCEnv_lookup?_backVar_none (fd : FunDecl) (argHVs : List HLLC.Val) (absId : AbsId) :
    (initHLLCEnv fd argHVs).lookup? (backVar absId) = none :=
  initHLLCEnv_lookup?_of_ne_progVar fd argHVs (fun x => (progVar_ne_backVar x absId).symm)

theorem initHLLCEnv_lookup?_anonVar_none (fd : FunDecl) (argHVs : List HLLC.Val) (u : Unnamed) :
    (initHLLCEnv fd argHVs).lookup? (anonVar u) = none :=
  initHLLCEnv_lookup?_of_ne_progVar fd argHVs (fun x => (progVar_ne_anonVar x u).symm)

private theorem forall₂_of_map_left_inv {α β γ : Type} {f : α → β} {R : β → γ → Prop}
    {xs : List α} {ys : List γ} (h : List.Forall₂ R (xs.map f) ys) :
    List.Forall₂ (fun a c => R (f a) c) xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih => cases h with | cons hx hrest => exact .cons hx (ih hrest)

theorem initHLLCEnv_lookup?_params {fd : FunDecl} {argHVs : List HLLC.Val}
    (hnodup : (fd.params.map Prod.fst).Nodup) (hlen : argHVs.length = fd.params.length) :
    List.Forall₂ (fun p hv => (initHLLCEnv fd argHVs).lookup? (progVar p.1) = some hv)
      fd.params argHVs := by
  have hnd_pv : (fd.params.map (fun p => progVar p.1)).Nodup := by
    have hmap : fd.params.map (fun p => progVar p.1) = (fd.params.map Prod.fst).map progVar := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact nodup_map_of_inj (fun _ _ h => progVar_inj.mp h) hnodup
  have hlen' : (fd.params.map (fun p => progVar p.1)).length = argHVs.length := by
    rw [List.length_map, hlen]
  exact forall₂_of_map_left_inv (forall₂_lookup?_setList_of_nodup HLLCEnv.empty hnd_pv hlen')

/-! ## 2. `WellTypedArg`, `ProjOutput`, `InitExtern`, and `ProjInput` Pure Structure -/

def tyNoNestedRef : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tyNoNestedRef τ₀ && tyNoNestedRef τ₁
  | .ref _ τ | .refMut _ τ => !τ.hasBorrows

theorem tyNoNestedRef_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    tyNoNestedRef τ = Bool.true := by
  induction τ <;> simp_all [Ty.hasBorrows, tyNoNestedRef]

theorem hasOuterLoan_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasOuterLoan = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasOuterLoan]

theorem isBot_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.isBot = Bool.false := by
  cases v <;> simp_all [Val.isPlainVal, Val.isBot]

theorem WellTypedArg.isEnvVal {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : v.isEnvVal = Bool.true := by
  induction h with
  | symbolic _ hplain _ _ => exact Val.isEnvVal_of_isPlainVal hplain
  | pair _ _ ih₀ ih₁ => simp [Val.isEnvVal, ih₀, ih₁]
  | shared => rfl
  | «mut» _ _ hplain _ _ => simpa [Val.isEnvVal] using Val.isEnvVal_of_isPlainVal hplain

theorem WellTypedArg.isBot_false {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : v.isBot = Bool.false := by
  cases h with
  | symbolic _ hplain _ _ => exact isBot_false_of_isPlainVal hplain
  | _ => rfl

theorem WellTypedArg.hasOuterLoan_false {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : v.hasOuterLoan = Bool.false := by
  induction h with
  | symbolic _ hplain _ _ => exact hasOuterLoan_false_of_isPlainVal hplain
  | pair _ _ ih₀ ih₁ => simp [Val.hasOuterLoan, ih₀, ih₁]
  | shared | «mut» => rfl

theorem WellTypedArg.canOverwriteInAssign {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : v.canOverwriteInAssign = Bool.true := by
  simp [Val.canOverwriteInAssign, WellTypedArg.hasOuterLoan_false h]

theorem WellTypedArg.eraseTySharp_eq {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : eraseTySharp v.ty = eraseTySharp τ := by
  induction h with
  | symbolic _ _ _ hty => rw [hty]
  | pair _ _ ih₀ ih₁ => simp [Val.ty, eraseTySharp, ih₀, ih₁]
  | shared => rfl
  | «mut» _ _ _ _ hty => simp [Val.ty, eraseTySharp, hty]

theorem WellTypedArg.noNestedRef {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : tyNoNestedRef τ = Bool.true := by
  induction h with
  | symbolic hnoBor _ _ _ => exact tyNoNestedRef_of_hasBorrows_false hnoBor
  | pair _ _ ih₀ ih₁ => simp [tyNoNestedRef, ih₀, ih₁]
  | shared _ hnoBor _ _ _ _ | «mut» _ hnoBor _ _ _ => simp [tyNoNestedRef, hnoBor]

theorem ProjOutput.hasOuterLoan_false {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    v_out.hasOuterLoan = Bool.false := by
  induction h <;> simp_all [Val.hasOuterLoan]

theorem ProjOutput.isEnvVal {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    v_out.isEnvVal = Bool.true := by
  induction h <;> simp_all [Val.isEnvVal]

theorem ProjOutput.isBot_false {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    v_out.isBot = Bool.false := by
  cases h <;> rfl

theorem ProjOutput.sizeof_eq {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    v_out.sizeof = τ.sizeof := by
  induction h <;> simp [Val.sizeof, Ty.sizeof, *]

theorem ProjOutput.eraseTySharp_eq {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    eraseTySharp v_out.ty = eraseTySharp τ := by
  induction h <;> simp [Val.ty, eraseTySharp, *]

theorem ProjOutput.noNestedRef {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    tyNoNestedRef τ = Bool.true := by
  induction h with
  | symbolic hnoBor _ => exact tyNoNestedRef_of_hasBorrows_false hnoBor
  | pair _ _ _ ih₀ ih₁ => simp [tyNoNestedRef, ih₀, ih₁]
  | shared hnoBor _ _ | «mut» hnoBor _ _ => simp [tyNoNestedRef, hnoBor]

def valAllSymTys : Val → List (SymId × Ty)
  | .sym σ τ => [(σ, τ)]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllSymTys v
  | .pair v₀ v₁ => valAllSymTys v₀ ++ valAllSymTys v₁
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => []

theorem ProjOutput.sym_hasBorrows_false {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    (∀ σ τ', (σ, τ') ∈ valAllSymTys v_out → τ'.hasBorrows = Bool.false) ∧
    (∀ ρ, ∀ w ∈ A_out ρ, ∀ σ τ', (σ, τ') ∈ valAllSymTys w → τ'.hasBorrows = Bool.false) := by
  induction h with
  | symbolic hnoBor _ =>
    refine ⟨fun σ τ' hm => ?_, fun _ _ hw => by cases hw⟩
    simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at hm
    exact hm.2 ▸ hnoBor
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ τ' hm => ?_, fun ρ w hw σ τ' hm => ?_⟩
    · rcases List.mem_append.mp hm with hm₀ | hm₁
      · exact ih₀.1 σ τ' hm₀
      · exact ih₁.1 σ τ' hm₁
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀.2 ρ w hw₀ σ τ' hm
      · exact ih₁.2 ρ w hw₁ σ τ' hm
  | @shared ρ τ' σ₀ ℓ₀ hnoBor _ _ =>
    refine ⟨fun _ _ hm => by simp [valAllSymTys] at hm, ?_⟩
    intro ρ' w hw σ τ'' hm
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at hm
      exact hm.2 ▸ hnoBor
    · simp [hρ] at hw
  | @«mut» ρ τ' σ₀ ℓ₀ hnoBor _ _ =>
    refine ⟨fun σ τ'' hm => ?_, fun ρ' w hw σ τ'' hm => ?_⟩
    · simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at hm
      exact hm.2 ▸ hnoBor
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp [valAllSymTys] at hm
      · simp [hρ] at hw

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

theorem Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.mutBorrowTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasBorrows, Ty.mutBorrowTysAt]

theorem Ty.mutBorrowTysAt_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) : τ.mutBorrowTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasMutBorrows, Ty.mutBorrowTysAt]

theorem Ty.mutBorrowTysAt_eq_nil_of_containsRegion_false {ρ : RegionVar} {τ : Ty}
    (h : τ.containsRegion ρ = Bool.false) : τ.mutBorrowTysAt ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.mutBorrowTysAt, ih₀ h.1, ih₁ h.2]
  | ref _ τ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    exact ih h.2
  | refMut _ τ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [Ty.mutBorrowTysAt, beq_false_of_ne h.1.symm, ih h.2]

theorem ProjOutput.activeBorrowsMutTyped_nil {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) (ρ : RegionVar) :
    (A_out ρ).flatMap Val.activeBorrowsMutTyped = [] := by
  induction h with
  | symbolic => rfl
  | pair _ _ _ ih₀ ih₁ => simp [ih₀, ih₁]
  | @shared ρ₀ _ _ _ _ _ _ => by_cases hρ : ρ == ρ₀ <;> simp [hρ, Val.activeBorrowsMutTyped]
  | @«mut» ρ₀ _ _ _ _ _ _ => by_cases hρ : ρ == ρ₀ <;> simp [hρ, Val.activeBorrowsMutTyped]

theorem ProjOutput.activeLoansMutTyped_tys {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) (ρ : RegionVar) :
    ((A_out ρ).flatMap Val.activeLoansMutTyped).map Prod.snd = τ.mutBorrowTysAt ρ := by
  induction h with
  | symbolic hnoBor => simp [Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | pair _ _ _ ih₀ ih₁ => simp [Ty.mutBorrowTysAt, ih₀, ih₁]
  | @shared ρ₀ τ₀ _ _ hnoBor _ _ =>
    by_cases hρ : ρ == ρ₀ <;>
      simp [hρ, Val.activeLoansMutTyped, Ty.mutBorrowTysAt,
        Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | @«mut» ρ₀ τ₀ _ _ hnoBor _ _ =>
    by_cases hρ : ρ == ρ₀
    · have hρ' : (ρ₀ == ρ) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hρ).symm
      simp [hρ, hρ', Val.activeLoansMutTyped, Ty.mutBorrowTysAt,
        Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
    · have hρ' : (ρ₀ == ρ) = Bool.false := beq_false_of_ne (fun heq => by simp [heq] at hρ)
      simp [hρ, hρ', Ty.mutBorrowTysAt, Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]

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

theorem ProjOutputList.sizeof_eq {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs τs := by
  induction h with
  | nil => exact .nil
  | cons hh _ _ ih => exact .cons (ProjOutput.sizeof_eq hh) ih

theorem ProjOutputList.hasOuterLoan_false {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    ∀ v ∈ vs, v.hasOuterLoan = Bool.false := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons hh _ _ ih =>
    intro v hm; rcases List.mem_cons.mp hm with rfl | hm'
    · exact ProjOutput.hasOuterLoan_false hh
    · exact ih v hm'

theorem ProjOutputList.isEnvVal {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    ∀ v ∈ vs, v.isEnvVal = Bool.true := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons hh _ _ ih =>
    intro v hm; rcases List.mem_cons.mp hm with rfl | hm'
    · exact ProjOutput.isEnvVal hh
    · exact ih v hm'

theorem ProjOutputList.activeBorrowsMutTyped_nil {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) (ρ : RegionVar) :
    (A_out ρ).flatMap Val.activeBorrowsMutTyped = [] := by
  induction h with
  | nil => rfl
  | cons hh _ _ ih => simp [ProjOutput.activeBorrowsMutTyped_nil hh ρ, ih]

theorem ProjOutputList.activeLoansMutTyped_tys {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) (ρ : RegionVar) :
    ((A_out ρ).flatMap Val.activeLoansMutTyped).map Prod.snd =
      τs.flatMap (fun τ => τ.mutBorrowTysAt ρ) := by
  induction h with
  | nil => rfl
  | cons hh _ _ ih => simp [ProjOutput.activeLoansMutTyped_tys hh ρ, ih]

theorem ProjOutputList.isBot_false {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    ∀ v ∈ vs, v.isBot = Bool.false := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons hh _ _ ih =>
    intro v hm; rcases List.mem_cons.mp hm with rfl | hm'
    · exact ProjOutput.isBot_false hh
    · exact ih v hm'

theorem ProjOutputList.vals_in_abs {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    ∀ ρ, ∀ w ∈ A_out ρ,
      (∃ ℓ σ τ', w = .loanShr ℓ (.sym σ τ') ∧ τ'.hasBorrows = Bool.false ∧
        Ω.FreshLoan ℓ ∧ Ω.FreshSym σ) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | nil => intro _ _ hw; cases hw
  | cons hh _ _ ih =>
    intro ρ w hw
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact ProjOutput.vals_in_abs hh ρ w h₀
    · exact ih ρ w h₁

theorem ProjOutputList.sym_hasBorrows_false {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    (∀ v ∈ vs, ∀ σ τ', (σ, τ') ∈ valAllSymTys v → τ'.hasBorrows = Bool.false) ∧
    (∀ ρ, ∀ w ∈ A_out ρ, ∀ σ τ', (σ, τ') ∈ valAllSymTys w → τ'.hasBorrows = Bool.false) := by
  induction h with
  | nil => refine ⟨fun _ hm => (by cases hm), fun _ _ hw => (by cases hw)⟩
  | cons hh _ _ ih =>
    refine ⟨fun v hm σ τ' hst => ?_, fun ρ w hw σ τ' hst => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm'
      · exact (ProjOutput.sym_hasBorrows_false hh).1 σ τ' hst
      · exact ih.1 v hm' σ τ' hst
    · rcases List.mem_append.mp hw with h₀ | h₁
      · exact (ProjOutput.sym_hasBorrows_false hh).2 ρ w h₀ σ τ' hst
      · exact ih.2 ρ w h₁ σ τ' hst

theorem InitExtern.vals_in_abs {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (h : InitExtern Ω τ A_ext) :
    ∀ ρ, ∀ w ∈ A_ext ρ,
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) ∨
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | symbolic => intro _ _ hw; cases hw
  | pair _ _ _ ih₀ ih₁ =>
    intro ρ w hw
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact ih₀ ρ w h₀
    · exact ih₁ ρ w h₁
  | @shared ρ₀ τ₀ ℓ₀ hnoBor hfl =>
    intro ρ w hw
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      exact Or.inl ⟨ℓ₀, τ₀, hw, hnoBor, hfl⟩
    · simp [hρ] at hw
  | @«mut» ρ₀ τ₀ ℓ₀ hnoBor hfl =>
    intro ρ w hw
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      exact Or.inr ⟨ℓ₀, τ₀, hw, hnoBor, hfl⟩
    · simp [hρ] at hw

theorem InitExtern.containsSym_false {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (h : InitExtern Ω τ A_ext) (σ : SymId) : ¬ AbsMap.containsSym A_ext σ := by
  rintro ⟨ρ, w, hw, hs⟩
  rcases InitExtern.vals_in_abs h ρ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
    simp [Val.containsSym] at hs

theorem InitExtern.activeLoansMutTyped_nil {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (h : InitExtern Ω τ A_ext) (ρ : RegionVar) :
    (A_ext ρ).flatMap Val.activeLoansMutTyped = [] := by
  induction h with
  | symbolic => rfl
  | pair _ _ _ ih₀ ih₁ => simp [ih₀, ih₁]
  | @shared ρ₀ _ _ _ _ => by_cases hρ : ρ == ρ₀ <;> simp [hρ, Val.activeLoansMutTyped]
  | @«mut» ρ₀ _ _ _ _ => by_cases hρ : ρ == ρ₀ <;> simp [hρ, Val.activeLoansMutTyped]

theorem InitExtern.activeBorrowsMutTyped_tys {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (h : InitExtern Ω τ A_ext) (ρ : RegionVar) :
    ((A_ext ρ).flatMap Val.activeBorrowsMutTyped).map Prod.snd = τ.mutBorrowTysAt ρ := by
  induction h with
  | symbolic hnoBor => simp [Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | pair _ _ _ ih₀ ih₁ => simp [Ty.mutBorrowTysAt, ih₀, ih₁]
  | @shared ρ₀ τ₀ _ hnoBor _ =>
    by_cases hρ : ρ == ρ₀ <;>
      simp [hρ, Val.activeBorrowsMutTyped, Ty.mutBorrowTysAt,
        Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | @«mut» ρ₀ τ₀ _ hnoBor _ =>
    by_cases hρ : ρ == ρ₀
    · have hρ' : (ρ₀ == ρ) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hρ).symm
      simp [hρ, hρ', Val.activeBorrowsMutTyped, Val.ty, Ty.mutBorrowTysAt,
        Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
    · have hρ' : (ρ₀ == ρ) = Bool.false := beq_false_of_ne (fun heq => by simp [heq] at hρ)
      simp [hρ, hρ', Ty.mutBorrowTysAt, Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]

theorem InitExternList.vals_in_abs {Ω : State} {τs : List Ty} {A_ext : RegionVar → List Val}
    (h : InitExternList Ω τs A_ext) :
    ∀ ρ, ∀ w ∈ A_ext ρ,
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) ∨
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | nil => intro _ _ hw; cases hw
  | cons hh _ _ ih =>
    intro ρ w hw
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact InitExtern.vals_in_abs hh ρ w h₀
    · exact ih ρ w h₁

theorem InitExternList.containsSym_false {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val} (h : InitExternList Ω τs A_ext) (σ : SymId) :
    ¬ AbsMap.containsSym A_ext σ := by
  rintro ⟨ρ, w, hw, hs⟩
  rcases InitExternList.vals_in_abs h ρ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
    simp [Val.containsSym] at hs

theorem InitExternList.activeLoansMutTyped_nil {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val} (h : InitExternList Ω τs A_ext) (ρ : RegionVar) :
    (A_ext ρ).flatMap Val.activeLoansMutTyped = [] := by
  induction h with
  | nil => rfl
  | cons hh _ _ ih => simp [InitExtern.activeLoansMutTyped_nil hh ρ, ih]

theorem InitExternList.activeBorrowsMutTyped_tys {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val} (h : InitExternList Ω τs A_ext) (ρ : RegionVar) :
    ((A_ext ρ).flatMap Val.activeBorrowsMutTyped).map Prod.snd =
      τs.flatMap (fun τ => τ.mutBorrowTysAt ρ) := by
  induction h with
  | nil => rfl
  | cons hh _ _ ih => simp [InitExtern.activeBorrowsMutTyped_tys hh ρ, ih]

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

theorem ProjInput.containsSym_false {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (h : ProjInput ρ v τ v') (σ : SymId) :
    ∀ u ∈ v'.flattenProjInput, u.containsSym σ = Bool.false := by
  intro u hu
  rcases ProjInput.vals_in_abs h u hu with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem ProjInput.activeLoansMutTyped_nil {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (h : ProjInput ρ v τ v') :
    v'.flattenProjInput.flatMap Val.activeLoansMutTyped = [] := by
  induction h with
  | ignore => rfl
  | pair _ _ ih₀ ih₁ => simp [Val.flattenProjInput, ih₀, ih₁]
  | shared | «mut» => rfl

theorem ProjInput.activeBorrowsMutTyped_tys {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (hnn : tyNoNestedRef τ = Bool.true) (h : ProjInput ρ v τ v') :
    (v'.flattenProjInput.flatMap Val.activeBorrowsMutTyped).map Prod.snd = τ.mutBorrowTysAt ρ := by
  induction h with
  | ignore hnoReg =>
    simp [Val.flattenProjInput, Ty.mutBorrowTysAt_eq_nil_of_containsRegion_false hnoReg]
  | pair _ _ ih₀ ih₁ =>
    simp only [tyNoNestedRef, Bool.and_eq_true] at hnn
    simp [Val.flattenProjInput, Ty.mutBorrowTysAt, ih₀ hnn.1, ih₁ hnn.2]
  | shared hnoBor =>
    simp [Val.flattenProjInput, Val.activeBorrowsMutTyped, Ty.mutBorrowTysAt,
      Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | «mut» _ =>
    simp only [tyNoNestedRef, Bool.not_eq_true'] at hnn
    simp [Val.flattenProjInput, Val.activeBorrowsMutTyped, Val.ty, Ty.mutBorrowTysAt,
      Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnn]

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

theorem ProjInputs.containsSym_false {ρ : RegionVar} {vs : List Val} {τs : List Ty}
    {vs' : List Val} (h : ProjInputs ρ vs τs vs') (σ : SymId) :
    ∀ u ∈ vs'.flatMap Val.flattenProjInput, u.containsSym σ = Bool.false := by
  intro u hu
  rcases ProjInputs.vals_in_abs h u hu with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem ProjInputs.activeLoansMutTyped_nil {ρ : RegionVar} {vs : List Val} {τs : List Ty}
    {vs' : List Val} (h : ProjInputs ρ vs τs vs') :
    (vs'.flatMap Val.flattenProjInput).flatMap Val.activeLoansMutTyped = [] := by
  induction h with
  | nil => rfl
  | cons hh _ ih => simp [ProjInput.activeLoansMutTyped_nil hh, ih]

theorem ProjInputs.activeBorrowsMutTyped_tys {Ω : State} {regions : List RegionVar}
    {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (htyped : List.Forall₂ (WellTypedArg Ω regions) vs τs)
    (h : ProjInputs ρ vs τs vs') :
    ((vs'.flatMap Val.flattenProjInput).flatMap Val.activeBorrowsMutTyped).map Prod.snd =
      τs.flatMap (fun τ => τ.mutBorrowTysAt ρ) := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    cases htyped with
    | cons harg htl =>
      simp [ProjInput.activeBorrowsMutTyped_tys (WellTypedArg.noNestedRef harg) hh, ih htl]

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

theorem FinalSym.lookup?_retVar {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    ∃ v_out, Ω₁ (.var fd.retVar) = some v_out ∧
      v_out.hasOuterLoan = Bool.false ∧ v_out.isEnvVal = Bool.true ∧
      v_out.isBot = Bool.false ∧ v_out.sizeof = fd.retTy.sizeof := by
  cases hfinal with
  | @mk v_out _ _ hret₀ _ _ =>
    exact ⟨v_out, FunDecl.finalSymState_retVar fd v_out _,
      ProjOutput.hasOuterLoan_false hret₀, ProjOutput.isEnvVal hret₀,
      ProjOutput.isBot_false hret₀, ProjOutput.sizeof_eq hret₀⟩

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

theorem FinalSym.abs_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    ∃ v_out A_out_ret,
      ProjOutput Ω₀ fd.retTy v_out A_out_ret ∧
      ProjOutput Ω' fd.retTy v_out A_out_ret ∧
      Ω₁.abs = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_out_ret ρ ++ A_ext ρ }) := by
  cases hfinal with
  | mk hret₀ hret' hA =>
    exact ⟨_, _, hret₀, hret', by simp [FunDecl.finalSymState_abs, hA]⟩

theorem FinalSym.v_out_hasOuterLoan_false {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) {v_out : Val}
    (hlook : Ω₁ (.var fd.retVar) = some v_out) :
    v_out.hasOuterLoan = Bool.false := by
  rcases FinalSym.lookup?_retVar hfinal with ⟨w, hw, hno, _, _, _⟩
  rw [hlook] at hw; cases hw; exact hno

theorem FinalSym.v_out_sizeof {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) {v_out : Val}
    (hlook : Ω₁ (.var fd.retVar) = some v_out) :
    v_out.sizeof = fd.retTy.sizeof := by
  rcases FinalSym.lookup?_retVar hfinal with ⟨w, hw, _, _, _, hsz⟩
  rw [hlook] at hw; cases hw; exact hsz

theorem InstSig.abs_length {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    As.length = regions.length := by
  cases hinst with
  | mk hlen _ _ _ _ _ _ _ =>
    rw [List.length_map, List.length_zip, hlen, Nat.min_self]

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

theorem InstSig.v_out_hasOuterLoan_false {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    v_out.hasOuterLoan = Bool.false := by
  cases hinst with | mk _ _ _ _ _ hout _ _ => exact ProjOutput.hasOuterLoan_false hout

theorem InstSig.v_out_isEnvVal {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    v_out.isEnvVal = Bool.true := by
  cases hinst with | mk _ _ _ _ _ hout _ _ => exact ProjOutput.isEnvVal hout

theorem InstSig.v_out_isBot_false {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    v_out.isBot = Bool.false := by
  cases hinst with | mk _ _ _ _ _ hout _ _ => exact ProjOutput.isBot_false hout

theorem InstSig.v_out_sizeof {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    v_out.sizeof = retTy.sizeof := by
  cases hinst with | mk _ _ _ _ _ hout _ _ => exact ProjOutput.sizeof_eq hout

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

theorem InstSig.freshOut {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    (∀ ℓ, v_out.containsLoan ℓ = Bool.true → Ω.FreshLoan ℓ) ∧
    (∀ σ, v_out.containsSym σ = Bool.true → Ω.FreshSym σ) := by
  cases hinst with
  | mk _ _ _ _ _ hout _ _ =>
    exact ⟨fun _ h => ProjOutput.freshLoan hout (Or.inl h),
      fun _ h => ProjOutput.freshSym hout (Or.inl h)⟩

theorem InitSym.abs_mutTys {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    ∃ A_out_params,
      ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out_params ∧
      Ω₀.abs = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_params ρ }) ∧
      ∀ A ∈ Ω₀.abs, ∃ id ρ, (id, ρ) ∈ absIds.zip fd.regions ∧
        A.absId = id ∧ A.regions = [ρ] ∧
        A.loanMutTys = (fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ) ∧
        A.borrowMutTys = (fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ) := by
  cases hinit with
  | mk _ _ hext hparams _ hA_in _ _ =>
    refine ⟨_, hparams, by simp [hA_in], fun A hA => ?_⟩
    simp only [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_map.mp hA with ⟨⟨id, ρ⟩, hz, rfl⟩
    refine ⟨id, ρ, hz, rfl, rfl, ?_, ?_⟩
    · simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, InitExternList.activeLoansMutTyped_nil hext ρ,
        ProjOutputList.activeLoansMutTyped_tys hparams ρ]
    · simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, InitExternList.activeBorrowsMutTyped_tys hext ρ,
        ProjOutputList.activeBorrowsMutTyped_nil hparams ρ]

theorem FinalSym.abs_mutTys {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    ∀ A ∈ Ω₁.abs, ∃ id ρ, (id, ρ) ∈ absIds.zip fd.regions ∧
      A.absId = id ∧ A.regions = [ρ] ∧
      A.loanMutTys = fd.retTy.mutBorrowTysAt ρ ∧
      A.borrowMutTys = (fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ) ∧
      A.backFnTy = HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
        (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ))) := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext := by
    cases hinit with | mk _ _ h _ _ _ _ _ => exact h
  rcases FinalSym.abs_eq hfinal with ⟨v_out, A_out_ret, hret₀, _, hA⟩
  intro A hmem; rw [hA] at hmem
  rcases List.mem_map.mp hmem with ⟨⟨id, ρ⟩, hz, rfl⟩
  refine ⟨id, ρ, hz, rfl, rfl, ?_, ?_, ?_⟩
  · simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, ProjOutput.activeLoansMutTyped_tys hret₀ ρ,
      InitExternList.activeLoansMutTyped_nil hext ρ]
  · simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, ProjOutput.activeBorrowsMutTyped_nil hret₀ ρ,
      InitExternList.activeBorrowsMutTyped_tys hext ρ]
  · simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
      ProjOutput.activeLoansMutTyped_tys hret₀ ρ, ProjOutput.activeBorrowsMutTyped_nil hret₀ ρ,
      InitExternList.activeLoansMutTyped_nil hext ρ, InitExternList.activeBorrowsMutTyped_tys hext ρ]

theorem InstSig.abs_mutTys {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    ∀ A ∈ As, ∃ id ρ, ρ ∈ regions ∧ A.absId = id ∧ A.regions = [ρ] ∧
      A.loanMutTys = retTy.mutBorrowTysAt ρ ∧
      A.borrowMutTys = paramTys.flatMap (fun τ => τ.mutBorrowTysAt ρ) ∧
      A.backFnTy = HLLC.Ty.fn (mkTupleTy (retTy.mutBorrowTysAt ρ))
        (mkTupleTy (paramTys.flatMap (fun τ => τ.mutBorrowTysAt ρ))) := by
  rcases InstSig.abs_spec hinst with ⟨absIds, A_in, A_out, _, _, _, ht, hin, hout, _, rfl⟩
  intro A hmem; rcases List.mem_map.mp hmem with ⟨⟨id, ρ⟩, hz, rfl⟩
  have hρ : ρ ∈ regions := (List.of_mem_zip hz).2
  refine ⟨id, ρ, hρ, rfl, rfl, ?_, ?_, ?_⟩
  · simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      ProjInputs.activeLoansMutTyped_nil (hin ρ hρ), ProjOutput.activeLoansMutTyped_tys hout ρ]
  · simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
      ProjInputs.activeBorrowsMutTyped_tys ht (hin ρ hρ), ProjOutput.activeBorrowsMutTyped_nil hout ρ]
  · simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
      ProjInputs.activeLoansMutTyped_nil (hin ρ hρ), ProjInputs.activeBorrowsMutTyped_tys ht (hin ρ hρ),
      ProjOutput.activeLoansMutTyped_tys hout ρ, ProjOutput.activeBorrowsMutTyped_nil hout ρ]

/-! ## 4. Type Erasure & Mutual Call Compatibility -/

theorem defaultHLLCVal_valHasType (prog : HLLC.Prog) (τ : Ty) :
    HLLC.ValHasType prog (defaultHLLCVal τ) (eraseTySharp τ) := by
  induction τ with
  | bool => exact .litBool false
  | int => exact .litInt 0
  | unit => exact .litUnit
  | rawPtr _ => exact .rawPtr 0 0
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum _ _ ih₀ _ => exact .inl ih₀
  | ref _ _ ih | refMut _ _ ih => exact ih

theorem defaultValOfHLLCTy_valHasType (prog : HLLC.Prog) (τ : HLLC.Ty) :
    HLLC.ValHasType prog (defaultValOfHLLCTy τ) τ := by
  induction τ with
  | bool => exact .litBool false
  | int => exact .litInt 0
  | unit => exact .litUnit
  | rawPtr _ => exact .rawPtr 0 0
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum _ _ ih₀ _ => exact .inl ih₀
  | fn _ _ _ ih_ret => exact .lam (.val ih_ret)

theorem mkTupleVal_valHasType (prog : HLLC.Prog) {vs : List HLLC.Val} {τs : List HLLC.Ty}
    (h : List.Forall₂ (HLLC.ValHasType prog) vs τs) :
    HLLC.ValHasType prog (mkTupleVal vs) (mkTupleTy τs) := by
  induction h with
  | nil => exact .litUnit
  | @cons v τ vs' τs' hv hrest ih =>
    cases vs' with
    | nil => cases hrest; exact hv
    | cons v₁ vs'' =>
      cases hrest with
      | cons _ _ => exact .pair hv ih

theorem eraseReturnTy_eq_noPair (fd : FunDecl)
    (hno : fd.hasMutSignature = Bool.false ∨ fd.regions = []) :
    eraseReturnTy fd = eraseTySharp fd.retTy := by
  rcases hno with hf | hemp
  · simp [eraseReturnTy, hf]
  · by_cases hm : fd.hasMutSignature = true <;>
      simp [eraseReturnTy, hm, hemp]

theorem eraseReturnTy_eq_pair (fd : FunDecl)
    (hmut : fd.hasMutSignature = true) (hne : fd.regions ≠ []) :
    eraseReturnTy fd = .pair (eraseTySharp fd.retTy) (mkTupleTy (fd.regions.map (fun ρ =>
      HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
        (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))))) := by
  cases hregs : fd.regions with
  | nil => exact absurd hregs hne
  | cons ρ₀ rest => simp [eraseReturnTy, hmut, hregs]

private theorem map_snd_zip_eq_right {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | _ :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact congrArg (y :: ·) (map_snd_zip_eq_right (Nat.succ.inj h))

theorem FinalSym.map_backFnTy_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    Ω₁.abs.map RegionAbs.backFnTy = fd.regions.map (fun ρ =>
      HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
        (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))) := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext := by
    cases hinit with | mk _ _ h _ _ _ _ _ => exact h
  rcases FinalSym.abs_eq hfinal with ⟨_, A_out_ret, hret₀, _, hA⟩
  rw [hA, List.map_map]
  have hcomp : ((RegionAbs.backFnTy ∘ fun (p : AbsId × RegionVar) =>
      ({ absId := p.1, regions := [p.2], vals := A_out_ret p.2 ++ A_ext p.2 } : RegionAbs))) =
      ((fun ρ => HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
        (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))) ∘ Prod.snd) := by
    funext ⟨id, ρ⟩
    simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
      ProjOutput.activeLoansMutTyped_tys hret₀ ρ, ProjOutput.activeBorrowsMutTyped_nil hret₀ ρ,
      InitExternList.activeLoansMutTyped_nil hext ρ, InitExternList.activeBorrowsMutTyped_tys hext ρ]
  change ((absIds.zip fd.regions).map (RegionAbs.backFnTy ∘ _)) = _
  rw [hcomp, ← List.map_map, map_snd_zip_eq_right (InitSym.regions_length hinit)]

theorem InstSig.map_backFnTy_eq {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    As.map RegionAbs.backFnTy = regions.map (fun ρ =>
      HLLC.Ty.fn (mkTupleTy (retTy.mutBorrowTysAt ρ))
        (mkTupleTy (paramTys.flatMap (fun τ => τ.mutBorrowTysAt ρ)))) := by
  rcases InstSig.abs_spec hinst with ⟨absIds, A_in, A_out, hlen, _, _, ht, hin, hout, _, rfl⟩
  rw [List.map_map]
  have hcongr : ∀ p ∈ absIds.zip regions,
      RegionAbs.backFnTy (RegionAbs.mk p.1 [p.2]
        ((A_in p.2).flatMap Val.flattenProjInput ++ A_out p.2)) =
      (fun ρ => HLLC.Ty.fn (mkTupleTy (retTy.mutBorrowTysAt ρ))
        (mkTupleTy (paramTys.flatMap (fun τ => τ.mutBorrowTysAt ρ)))) p.2 := by
    rintro ⟨id, ρ⟩ hp
    have hρ : ρ ∈ regions := (List.of_mem_zip hp).2
    simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
      ProjInputs.activeLoansMutTyped_nil (hin ρ hρ), ProjInputs.activeBorrowsMutTyped_tys ht (hin ρ hρ),
      ProjOutput.activeLoansMutTyped_tys hout ρ, ProjOutput.activeBorrowsMutTyped_nil hout ρ]
  change ((absIds.zip regions).map (fun p => RegionAbs.backFnTy (RegionAbs.mk p.1 [p.2]
    ((A_in p.2).flatMap Val.flattenProjInput ++ A_out p.2)))) = _
  rw [List.map_congr_left hcongr]
  have hmap := congrArg (List.map (fun ρ => HLLC.Ty.fn (mkTupleTy (retTy.mutBorrowTysAt ρ))
    (mkTupleTy (paramTys.flatMap (fun τ => τ.mutBorrowTysAt ρ))))) (map_snd_zip_eq_right hlen)
  simpa only [List.map_map, Function.comp_def] using hmap

def valAllBorrowShrResTys : Val → List (Loan × Ty)
  | .borrowShr ℓ τ | .borrowRes ℓ τ => [(ℓ, τ)]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllBorrowShrResTys v
  | .pair v₀ v₁ => valAllBorrowShrResTys v₀ ++ valAllBorrowShrResTys v₁
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => []

theorem valAllBorrowShrResTys_eq_nil_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : valAllBorrowShrResTys v = [] := by
  induction v <;> simp_all [Val.isPlainVal, valAllBorrowShrResTys]

theorem EvalVal.valHasType (prog_hllc : HLLC.Prog) {Ω : State} {ρ : HLLCEnv}
    {v : Val} {hv : HLLC.Val} (heval : EvalVal Ω ρ v (some hv))
    (hsym : ∀ σ τ' hv', (σ, τ') ∈ valAllSymTys v →
      ρ.lookup? (symVar σ) = some hv' → HLLC.ValHasType prog_hllc hv' (eraseTySharp τ'))
    (hshr : ∀ ℓ τ' w hv', (ℓ, τ') ∈ valAllBorrowShrResTys v →
      Ω.findSharedLoanVal? ℓ = some w → EvalVal Ω ρ w (some hv') →
      HLLC.ValHasType prog_hllc hv' (eraseTySharp τ')) :
    HLLC.ValHasType prog_hllc hv (eraseTySharp v.ty) := by
  generalize hsome : (some hv : Option HLLC.Val) = out at heval
  induction heval generalizing hv with
  | lit l =>
    cases hsome; cases l <;> simp [Val.ty, eraseTySharp, evalLit]
    · exact .litBool _
    · exact .litInt _
    · exact .litUnit
  | rawPtr bi off τ =>
    cases hsome; exact .rawPtr bi off
  | sym σ τ =>
    exact hsym σ τ hv (by simp [valAllSymTys]) hsome.symm
  | @pair v₀ v₁ hv₀? hv₁? h₀ h₁ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hsome
    | some w₀ =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hsome
      | some w₁ =>
        simp only [pairHLLCOpt_some_some, Option.some.injEq] at hsome
        subst hsome
        exact .pair
          (ih₀ (fun σ τ' hv' hm => hsym σ τ' hv' (List.mem_append_left _ hm))
            (fun ℓ τ' w hv' hm => hshr ℓ τ' w hv' (List.mem_append_left _ hm)) rfl)
          (ih₁ (fun σ τ' hv' hm => hsym σ τ' hv' (List.mem_append_right _ hm))
            (fun ℓ τ' w hv' hm => hshr ℓ τ' w hv' (List.mem_append_right _ hm)) rfl)
  | @left v τ hv? _ ih =>
    cases hv? with
    | none => simp at hsome
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at hsome
      subst hsome; exact .inl (ih hsym hshr rfl)
  | @right v τ hv? _ ih =>
    cases hv? with
    | none => simp at hsome
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at hsome
      subst hsome; exact .inr (ih hsym hshr rfl)
  | borrowMut _ _ ih => exact ih hsym hshr hsome
  | loanShr _ _ ih => exact ih hsym hshr hsome
  | borrowShr τ hfind hev =>
    exact hshr _ τ _ hv (by simp [valAllBorrowShrResTys]) hfind (hsome ▸ hev)
  | borrowRes τ hfind hev =>
    exact hshr _ τ _ hv (by simp [valAllBorrowShrResTys]) hfind (hsome ▸ hev)
  | bot _ | loanMut _ _ | ignored _ => cases hsome

theorem EvalVal.valHasType_of_isPlainVal (prog_hllc : HLLC.Prog) {Ω : State} {ρ : HLLCEnv}
    {v : Val} {hv : HLLC.Val} (hplain : v.isPlainVal = Bool.true)
    (heval : EvalVal Ω ρ v (some hv))
    (hsym : ∀ σ τ' hv', (σ, τ') ∈ valAllSymTys v →
      ρ.lookup? (symVar σ) = some hv' → HLLC.ValHasType prog_hllc hv' (eraseTySharp τ')) :
    HLLC.ValHasType prog_hllc hv (eraseTySharp v.ty) :=
  EvalVal.valHasType prog_hllc heval hsym
    (fun _ _ _ _ hm => by rw [valAllBorrowShrResTys_eq_nil_of_isPlainVal hplain] at hm; cases hm)

theorem WellTypedArg.evalVal_valHasType (prog_hllc : HLLC.Prog) {Ω : State} {ρ : HLLCEnv}
    {regions : List RegionVar} {v : Val} {τ : Ty} {hv : HLLC.Val}
    (ht : WellTypedArg Ω regions v τ) (heval : EvalVal Ω ρ v (some hv))
    (hsym : ∀ σ τ' hv', (σ, τ') ∈ valAllSymTys v →
      ρ.lookup? (symVar σ) = some hv' → HLLC.ValHasType prog_hllc hv' (eraseTySharp τ'))
    (hshr : ∀ ℓ τ' w hv', (ℓ, τ') ∈ valAllBorrowShrResTys v →
      Ω.findSharedLoanVal? ℓ = some w → EvalVal Ω ρ w (some hv') →
      HLLC.ValHasType prog_hllc hv' (eraseTySharp τ')) :
    HLLC.ValHasType prog_hllc hv (eraseTySharp τ) := by
  rw [← WellTypedArg.eraseTySharp_eq ht]
  exact EvalVal.valHasType prog_hllc heval hsym hshr

theorem ProjOutput.evalVal_valHasType (prog_hllc : HLLC.Prog) {Ω Ω' : State} {ρ : HLLCEnv}
    {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val} {hv : HLLC.Val}
    (hp : ProjOutput Ω τ v_out A_out) (heval : EvalVal Ω' ρ v_out (some hv))
    (hsym : ∀ σ τ' hv', (σ, τ') ∈ valAllSymTys v_out →
      ρ.lookup? (symVar σ) = some hv' → HLLC.ValHasType prog_hllc hv' (eraseTySharp τ'))
    (hshr : ∀ ℓ τ' w hv', (ℓ, τ') ∈ valAllBorrowShrResTys v_out →
      Ω'.findSharedLoanVal? ℓ = some w → EvalVal Ω' ρ w (some hv') →
      HLLC.ValHasType prog_hllc hv' (eraseTySharp τ')) :
    HLLC.ValHasType prog_hllc hv (eraseTySharp τ) := by
  rw [← ProjOutput.eraseTySharp_eq hp]
  exact EvalVal.valHasType prog_hllc heval hsym hshr

theorem BorrowChecksHLLC.fd_hllc_sig {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    fd_hllc.name = fd.name ∧
    fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)) ∧
    fd_hllc.retTy = eraseReturnTy fd ∧
    (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) ∧
    (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) := by
  rcases hbc with ⟨_, _, _, _, _, _, _, _, _, _, hregs_p, hregs_r, _, hname, hparams, hret, _⟩
  exact ⟨hname, hparams, hret, hregs_p, hregs_r⟩

end LeanDev.LLBCSharp.IrisWP
