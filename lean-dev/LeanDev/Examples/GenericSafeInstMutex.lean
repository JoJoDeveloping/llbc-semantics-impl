import LeanDev.LLBCSharp.Generic.SubstTop
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeAdequacyMutex

/-!
# Closed Unconditional Stage 3 Adequacy for `Mutex<Int>` & `MutexGuard<'2, Int>` (`Examples/GenericSafeInstMutex.lean`)

Derives closed, zero-assumption `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems
for the 5 `Mutex<Int>` and `MutexGuard<'2, Int>` callers by instantiating the single-pass
generic `GenDeriv`s (`idGenDeriv`, `swapGenDeriv`, `chooseGenDeriv`, `fMut2GenDeriv`) via
`borrowChecksSafeNested_of_genDeriv_flat_with` and `synthGenFnSemFlat`:
1. `id_mutex_adequate` (`42`)
2. `id_mutex_guard_adequate` (`42`)
3. `swap_mutex_adequate` (`99`)
4. `choose_mutex_adequate` (`77`)
5. `f_mut2_mutex_adequate` (`20`)
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeCallersMutex
open LeanDev.LLBC.GenericSafeAdequacyMutex
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

local macro "step_wp_itree" : tactic =>
  `(tactic|
    ((first
       | (conv => arg 2; arg 4; norm_itree_lhs)
       | (conv => arg 1; arg 4; norm_itree_lhs)
       | (conv => arg 2; arg 3; norm_itree_lhs)
       | (conv => arg 1; arg 3; norm_itree_lhs));
     try wp_val))

/-! ## Section 0: Computable Checkers for `FunDeclFlatSubstWF`, `StateRelGen`, & `SymEvalStmtGen` -/

section Helpers

private def funDeclFlatSubstWFBool (gfd : GFunDecl) (θ : TySubst) : Bool :=
  (gfd.tyParams.map TyParamDecl.id).Nodup &&
  gfd.tyParams.all (fun tp => tp.noBorrows || tp.implicitRegion.isSome) &&
  gfd.tyParams.all (fun tp => !tp.noBorrows || tp.implicitRegion.isNone) &&
  gfd.tyParams.all (fun tp => match tp.implicitRegion with
    | none => true | some r_tp => !gfd.regions.contains r_tp) &&
  gfd.tyParams.all (fun tp => gfd.tyParams.all (fun tp' =>
    (tp'.id == tp.id) || !tp.implicitRegion.isSome || (tp'.implicitRegion != tp.implicitRegion))) &&
  gfd.tyParams.all (fun tp => tp.noBorrows ||
    SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id))) &&
  gfd.params.all (fun p => tvarIn gfd.tyParams p.2) &&
  tvarIn gfd.tyParams gfd.retTy &&
  gfd.params.all (fun p => explicitRegsIn gfd.regions p.2) &&
  explicitRegsIn gfd.regions gfd.retTy &&
  gfd.params.all (fun p => noMutAroundBorrows gfd.tyParams θ p.2) &&
  noMutAroundBorrows gfd.tyParams θ gfd.retTy &&
  gfd.params.all (fun p => adtTyArgsNoBorrows gfd.tyParams p.2) &&
  adtTyArgsNoBorrows gfd.tyParams gfd.retTy &&
  gfd.outlives.isEmpty &&
  gfd.tyParams.all (fun tp => tp.noBorrows ||
    !(LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows || tp.outlivesRegions.isEmpty) &&
  !gfd.regions.contains LLBCSharp.staticRegion &&
  gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) &&
  gfd.params.all (fun p => p.2.staticShapeOkOf gfd.tyParams) &&
  gfd.locals.all (fun p => p.2.staticShapeOkOf gfd.tyParams) &&
  gfd.retTy.staticShapeOkOf gfd.tyParams &&
  gfd.body.staticShapeOkOf gfd.tyParams

private theorem funDeclFlatSubstWF_of_bool {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hb : funDeclFlatSubstWFBool gfd θ = true := by decide) :
    FunDeclFlatSubstWF gfd θ := by
  have hs1 : gfd.regions.contains LLBCSharp.staticRegion = false := by
    simp only [funDeclFlatSubstWFBool, Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact hb.1.1.1.1.1.2
  have hs2 : gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true := by
    simp only [funDeclFlatSubstWFBool, Bool.and_eq_true] at hb
    exact hb.1.1.1.1.2
  simp only [funDeclFlatSubstWFBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    beq_iff_eq, bne_iff_ne] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, _⟩, _⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩
  refine ⟨hval, hnd, ?_, ?_, ?_, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_,
    hs1, hs2, hs3, hs4, hs5, hs6⟩
  · intro tp htp hnb
    rcases h1 tp htp with hnb_t | his
    · cases hnb.symm.trans hnb_t
    · exact Option.isSome_iff_exists.mp his
  · intro tp htp hnb
    rcases h2 tp htp with hnb_f | hnone
    · cases hnb.symm.trans hnb_f
    · exact Option.isNone_iff_eq_none.mp hnone
  · intro tp htp r_tp hr hmem
    have htp3 := h3 tp htp
    have hmc : gfd.regions.contains r_tp = true := List.contains_iff_mem.mpr hmem
    rw [hr] at htp3
    dsimp only at htp3
    rw [hmc] at htp3
    cases htp3
  · intro tp htp tp' htp' hne his heq
    rcases h4 tp htp tp' htp' with (h1 | h1) | h2
    · exact hne h1
    · exact Bool.false_ne_true (h1.symm.trans his)
    · exact h2 heq
  · intro tp htp hnb
    rcases h5 tp htp with hnb_t | hsh
    · cases hnb.symm.trans hnb_t
    · exact hsh
  · intro tp htp hnb hbor
    rcases h15 tp htp with (h1 | h1) | h1
    · cases hnb.symm.trans h1
    · cases hbor.symm.trans h1
    · exact h1

private theorem length_ge_two_of_mem_ne {α : Type _} {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with h | hb'
      · exact absurd h.symm hne
      · have := List.length_pos_of_mem hb'; simp; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := List.length_pos_of_mem ha'; simp; omega
      · have := ih ha' hb'; simp; omega

private def stateValidSubstLoanMutBool (Ω : LLBCSharp.State) (ℓ : LLBC.Loan) : Bool :=
  let xs := Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env
  Ω.hasLoanMut ℓ &&
  xs.all (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) &&
  decide ((xs.filter (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1) &&
  decide (Ω.absCountBorrowMut ℓ == 0) &&
  !Ω.hasLoanShr ℓ &&
  !Ω.hasBorrowShrRes ℓ

private theorem stateValidSubstLoan_of_mutBool {Ω : LLBCSharp.State} {ℓ : LLBC.Loan}
    (h : stateValidSubstLoanMutBool Ω ℓ = true) : Ω.ValidSubstLoan ℓ := by
  simp only [stateValidSubstLoanMutBool, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlm, h1⟩, h2⟩, h3⟩, hls⟩, hbs⟩
  have hcm : Ω.containsLoanMut ℓ := by
    simp only [LLBCSharp.State.hasLoanMut, Bool.or_eq_true, List.any_eq_true] at hlm
    rcases hlm with ⟨⟨id, v⟩, hmem, hv⟩ | ⟨A, hA, hAv⟩
    · exact Or.inl ⟨id, v,
        (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF) (m := Ω.env)
          (k := id) (v := v)).mp hmem, hv⟩
    · exact Or.inr ⟨A, hA, hAv⟩
  left
  refine ⟨hcm, ⟨?_, ?_, by omega, ?_⟩,
    LLBCSharp.State.not_containsLoanShr_of_hasLoanShr_false hls,
    LLBCSharp.State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hbs⟩
  · intro id v hget
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)
      (m := Ω.env) (k := id) (v := v)).mpr hget
    rw [List.all_eq_true] at h1
    simpa [decide_eq_true_eq] using h1 (id, v) hmem
  · intro id₁ id₂ v₁ v₂ hne hg₁ hg₂ hb₁
    cases hb₂ : v₂.containsBorrowMut ℓ with
    | false => rfl
    | true =>
      have hm₁ : (id₁, v₁) ∈ (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).filter
          (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)
          (m := Ω.env) (k := id₁) (v := v₁)).mpr hg₁, hb₁⟩
      have hm₂ : (id₂, v₂) ∈ (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).filter
          (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)
          (m := Ω.env) (k := id₂) (v := v₂)).mpr hg₂, hb₂⟩
      have hge := length_ge_two_of_mem_ne hm₁ hm₂ (fun heq => hne (congrArg Prod.fst heq))
      omega
  · rintro ⟨_, hle⟩; omega

private def stateRelValidBool (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar)
    (θ : TySubst) : {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → Bool
  | _, _, .refl _ => true
  | _, _, .trans a b => stateRelValidBool tps fnRegs θ a && stateRelValidBool tps fnRegs θ b
  | _, _, .toSymbolic .. => true
  | _, _, .moveValue .. => true
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | _, _, .toAbsSymB .. => false
  | _, _, .substSymBAt .. => true
  | Ω_l, _, .substLoan _ ℓ_old .. =>
    stateValidSubstLoanMutBool (substGStateWith false (fun _ => 0) tps θ Ω_l) ℓ_old
  | _, _, .reborrowMutBorrow .. => true
  | _, _, .mergeAbs .. => false
  | _, _, .mergeAbsWaits .. => false
  | _, _, .mergeParentChildWaits .. => false
  | _, _, .absPerm .. => true
  | Ω_l, _, .absPermProjs (A := A) .. =>
    match (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A.absId with
    | none => true
    | some A_c =>
      decide (A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup)
  | _, _, .absClearValue .. => true
  | _, _, .absTaintNoPureShr .. => true
  | _, _, .dropStaticMut ..
  | _, _, .dropStaticLoanMut ..
  | _, _, .dropStaticShr ..
  | _, _, .dropStaticLoanShr ..
  | _, _, .clearStaticAbs ..
  | _, _, .introEmptyAbs .. => false

private theorem validForConcrete_toAbs_nil {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} {Ω_l : GState} {u : LLBCSharp.Unnamed} {v : GVal}
    {h₁ : Ω_l.lookupIdent? (.unnamed u) = some v}
    {h₂ : ToAbsGen tps v []} {h₃ : (([] : List GRegionAbs).map GRegionAbs.absId).Nodup}
    {h₄ : ∀ A ∈ ([] : List GRegionAbs), Ω_l.FreshAbsId A.absId} :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
      (StateRelGen.toAbs h₁ h₂ h₃ h₄) := by
  dsimp only [StateRelGen.validForConcrete]
  exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm),
    (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩

private theorem validForConcrete_substLoan_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω_l : GState} {ℓ_new ℓ_old : LLBC.Loan}
    {h₁ : Ω_l.FreshLoan ℓ_new} {h₂ : Ω_l.ValidSubstLoan ℓ_old}
    (hv : (substGStateWith false (fun _ => 0) tps θ Ω_l).ValidSubstLoan ℓ_old) :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
      (StateRelGen.substLoan (tps := tps) (Ω_l := Ω_l) ℓ_new ℓ_old h₁ h₂) := by
  dsimp only [StateRelGen.validForConcrete]
  exact ⟨(fun hf => by cases hf), (fun hf => by cases hf), hv⟩

private theorem validForConcrete_absPermProjs_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω_l : GState} {A : GRegionAbs}
    {projs' : List GAbsProj} {h₁ : Ω_l.lookupAbs? A.absId = some A}
    {h₂ : A.projs.Perm projs'}
    {h₃ : A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup}
    {h₄ : Ω_l.UniqueAbsAt A.absId}
    (hnd : ∀ A_c, (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A.absId = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup) :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
      (StateRelGen.absPermProjs (tps := tps) (Ω_l := Ω_l) (A := A) (projs' := projs') h₁ h₂ h₃ h₄) := by
  dsimp only [StateRelGen.validForConcrete]
  exact hnd

private theorem stateRelValidBool_sound (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar)
    (θ : TySubst) {Ω_l Ω_r : GState} (r : StateRelGen tps Ω_l Ω_r)
    (h : stateRelValidBool tps fnRegs θ r = true) :
    r.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  induction r with
  | refl => trivial
  | trans a b iha ihb =>
    simp only [stateRelValidBool, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | toSymbolic | moveValue | absPerm | absClearValue | absTaintNoPureShr => trivial
  | substSymBAt | reborrowMutBorrow => exact fun hf => by cases hf
  | toAbs =>
    simp only [stateRelValidBool, List.isEmpty_iff] at h
    subst h
    exact validForConcrete_toAbs_nil
  | toAbsSymB | mergeAbs | mergeAbsWaits | mergeParentChildWaits
  | dropStaticMut | dropStaticLoanMut | dropStaticShr
  | dropStaticLoanShr | clearStaticAbs | introEmptyAbs =>
    simp [stateRelValidBool] at h
  | substLoan =>
    dsimp only [stateRelValidBool] at h
    exact validForConcrete_substLoan_false (stateValidSubstLoan_of_mutBool h)
  | absPermProjs =>
    refine validForConcrete_absPermProjs_false (fun A_c hA_c => ?_)
    dsimp only [stateRelValidBool] at h
    rw [hA_c] at h
    simpa [decide_eq_true_eq] using h

private theorem mem_of_lookup_eq {id : LLBCSharp.Ident} {v : GVal} :
    ∀ xs : List (LLBCSharp.Ident × GVal), xs.lookup id = some v → (id, v) ∈ xs
  | [], h => by simp [List.lookup] at h
  | (k, val) :: rest, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hbeq
      simp only [Option.some.injEq] at h
      subst h
      have := beq_iff_eq.mp hbeq
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq rest h)

private theorem noSymB_of_bool {Ω : GState} {σ : LLBCSharp.SymId}
    (hb : (Ω.env.all (fun p => p.2.noSymB σ) &&
      Ω.abs.all (fun A => A.vals.all (fun v => v.noSymB σ))) = true) :
    Ω.noSymB σ := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hb
  exact ⟨fun id v hid => hb.1 (id, v) (mem_of_lookup_eq Ω.env hid),
    fun A hA v hv => hb.2 A hA v hv⟩

private theorem symSizeMatchesAt_of_bool {Ω : GState} {θ : TySubst} {σ : LLBCSharp.SymId}
    {w : GVal}
    (hb : (Ω.env.all (fun p => GVal.symSizeMatches false (fun _ => 0) θ σ w p.2) &&
      Ω.abs.all (fun A => A.vals.all (fun v => GVal.symSizeMatches false (fun _ => 0) θ σ w v))) = true) :
    Ω.symSizeMatchesAt θ σ w := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hb
  exact ⟨fun id v hid => hb.1 (id, v) (mem_of_lookup_eq Ω.env hid),
    fun A hA v hv => hb.2 A hA v hv⟩

private def evalOpMoveTyEqBool {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {op : GOperand} → {v : GVal} → EvalOpGen tps Ω op v Ω' → Bool
  | _, _, _, _, .move (p := p) (v := v) .. => v.ty.eqUpToRegions p.ty
  | _, _, _, _, .copy .. | _, _, _, _, .const .. | _, _, _, _, .unit => true
  | _, _, _, _, .sumLeft he | _, _, _, _, .sumRight he => evalOpMoveTyEqBool he
  | _, _, _, _, .pair h₀ h₁ _ => evalOpMoveTyEqBool h₀ && evalOpMoveTyEqBool h₁

private theorem evalOpMoveTyEqBool_sound {tps : List TyParamDecl}
    {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω')
    (hb : evalOpMoveTyEqBool he = true) : he.MoveTyEq := by
  induction he with
  | move => exact hb
  | copy | const | unit => trivial
  | sumLeft _ ih | sumRight _ ih => exact ih hb
  | pair _ _ _ ih₀ ih₁ =>
    simp only [evalOpMoveTyEqBool, Bool.and_eq_true] at hb
    exact ⟨ih₀ hb.1, ih₁ hb.2⟩

private def evalRvalMoveTyEqBool {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {rv : GRval} → {v : GVal} → EvalRvalGen tps Ω rv v Ω' → Bool
  | _, _, _, _, .op he | _, _, _, _, .unOpNeg he | _, _, _, _, .unOpNot he =>
    evalOpMoveTyEqBool he
  | _, _, _, _, .binOpAdd h₀ h₁ | _, _, _, _, .binOpSub h₀ h₁
  | _, _, _, _, .binOpMul h₀ h₁ | _, _, _, _, .binOpLe h₀ h₁
  | _, _, _, _, .binOpEq h₀ h₁ =>
    evalOpMoveTyEqBool h₀ && evalOpMoveTyEqBool h₁
  | _, _, _, _, .mutBorrow .. | _, _, _, _, .sharedBorrow ..
  | _, _, _, _, .reservedBorrow .. => true

private theorem evalRvalMoveTyEqBool_sound {tps : List TyParamDecl}
    {Ω Ω' : GState} {rv : GRval} {v : GVal} (hrv : EvalRvalGen tps Ω rv v Ω')
    (hb : evalRvalMoveTyEqBool hrv = true) : hrv.MoveTyEq := by
  cases hrv with
  | op he | unOpNeg he | unOpNot he => exact evalOpMoveTyEqBool_sound he hb
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    simp only [evalRvalMoveTyEqBool, Bool.and_eq_true] at hb
    exact ⟨evalOpMoveTyEqBool_sound h₀ hb.1, evalOpMoveTyEqBool_sound h₁ hb.2⟩
  | mutBorrow | sharedBorrow | reservedBorrow => trivial

private theorem pickRelBranch_valid_of_find_some {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {relHint : RelHint tps}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {res : Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × StateRelGen tps p.2 (S[j.1]'j.2).2}
    (hfind : findRelIdx? relHint p S = some res)
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hv : res.2.2.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (pickRelBranch relHint hex).2.2.validForConcrete false (fun _ => 0) tps fnRegs θ :=
  (pickRelBranch_of_find_some hfind hex).symm ▸ hv

private theorem pickRelBack_valid_of_find_some {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {relHint : RelHint tps}
    {q : LLBCSharp.Outcome × GState} {S₀ : List (LLBCSharp.Outcome × GState)}
    {res : Σ' p : LLBCSharp.Outcome × GState,
      PLift (p.1 = q.1) × StateRelGen tps p.2 q.2}
    (hfind : findRelBack? relHint q S₀ = some res)
    (hex : ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hv : res.2.2.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (pickRelBack relHint hex).2.2.2.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  rcases res with ⟨p₀, heq₀, rel₀⟩
  have hpr : pickRelBack relHint hex = ⟨p₀, ⟨findRelBack?_mem hfind⟩, heq₀, rel₀⟩ := by
    dsimp only [pickRelBack]
    split
    · rename_i h_eq; rw [h_eq] at hfind; cases hfind; rfl
    · rename_i h_none; rw [h_none] at hfind; cases hfind
  exact hpr.symm ▸ hv

private theorem synthExitContsFlat_singleton {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ Ω' Ω₁ : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ [(LLBCSharp.Outcome.ret, Ω')],
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      ∃ Ω₁', p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁'))
    {hf : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁}
    (hopt : finalHint Ω' = some ⟨Ω₁, hf⟩) :
    synthExitContsFlat (E := E) finalHint θ hinit hexit =
      [synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf hf)
        (LLBCSharp.finalContITree (substGFunDecl θ gfd).toSymbolicFunDecl
          (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)))] := by
  dsimp only [synthExitContsFlat, pickFinalRet]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
  rw [pickFinal_some hopt]

mutual
private def stmtValidBool {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
    SymEvalStmtGen tps gprog gexterns Ω s S → Bool
  | _, _, _, .skip _ => true
  | _, _, _, .output .. => true
  | _, _, _, .ret _ => true
  | _, _, _, .panic _ => true
  | _, _, _, .abort _ => true
  | _, _, _, .brk .. => true
  | _, _, _, .cont .. => true
  | _, _, _, .assign hrv .. => evalRvalMoveTyEqBool hrv
  | _, _, _, .seq heval hcont =>
    stmtValidBool relHint fnRegs θ heval && contValidBool relHint fnRegs θ hcont
  | _, _, _, .ifTrue hcond heval =>
    evalOpMoveTyEqBool hcond && stmtValidBool relHint fnRegs θ heval
  | _, _, _, .ifFalse hcond heval =>
    evalOpMoveTyEqBool hcond && stmtValidBool relHint fnRegs θ heval
  | _, _, _, .matchSumLeft _ _ heval => stmtValidBool relHint fnRegs θ heval
  | _, _, _, .matchSumRight _ _ heval => stmtValidBool relHint fnRegs θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ =>
    evalOpMoveTyEqBool hcond &&
    Ω'.env.all (fun p => p.2.noSymB σ) &&
    Ω'.abs.all (fun A => A.vals.all (fun v => v.noSymB σ)) &&
    Ω'.env.all (fun p => GVal.symSizeMatches false (fun _ => 0) θ σ (.lit (.bool true)) p.2) &&
    Ω'.abs.all (fun A => A.vals.all (fun v => GVal.symSizeMatches false (fun _ => 0) θ σ (.lit (.bool true)) v)) &&
    Ω'.env.all (fun p => GVal.symSizeMatches false (fun _ => 0) θ σ (.lit (.bool false)) p.2) &&
    Ω'.abs.all (fun A => A.vals.all (fun v => GVal.symSizeMatches false (fun _ => 0) θ σ (.lit (.bool false)) v)) &&
    stmtValidBool relHint fnRegs θ heval₀ &&
    stmtValidBool relHint fnRegs θ heval₁
  | _, _, _, .postSplitPendingAndClear (τ_in := τ_in) heval .. =>
    stmtValidBool relHint fnRegs θ heval && !(substGTySym θ τ_in).hasBorrows
  | _, _, _, .join (S₀ := S₀) (S := S) heval _ _ =>
    stmtValidBool relHint fnRegs θ heval &&
    S₀.all (fun p => match findRelIdx? relHint p S with
      | none => false
      | some res => stateRelValidBool tps fnRegs θ res.2.2) &&
    S.all (fun q => match findRelBack? relHint q S₀ with
      | none => false
      | some res => stateRelValidBool tps fnRegs θ res.2.2)
  | _, _, _, .reorg .. => false
  | _, _, _, .callSymbolic .. => false
  | _, _, _, .callSymbolicWithPanic .. => false
  | _, _, _, .postReorg .. => false

private def contValidBool {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} →
    {S : List (LLBCSharp.Outcome × GState)} →
    SymEvalContGen tps gprog gexterns S₀ s S → Bool
  | _, _, _, .nil _ => true
  | _, _, _, .consUnit heval₁ hrest =>
    stmtValidBool relHint fnRegs θ heval₁ && contValidBool relHint fnRegs θ hrest
  | _, _, _, .consOther _ hrest =>
    contValidBool relHint fnRegs θ hrest
end

mutual
private theorem stmtValidBool_sound {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      stmtValidBool relHint fnRegs θ d = true →
      symEvalStmtGen_valid reorgHint relHint prog fnRegs θ d
  | _, _, _, .skip _, _ => trivial
  | _, _, _, .output .., _ => trivial
  | _, _, _, .ret _, _ => trivial
  | _, _, _, .panic _, _ => trivial
  | _, _, _, .abort _, _ => trivial
  | _, _, _, .brk .., _ => trivial
  | _, _, _, .cont .., _ => trivial
  | _, _, _, .assign hrv .., h => evalRvalMoveTyEqBool_sound hrv h
  | _, _, _, .seq heval hcont, h => by
    simp only [stmtValidBool, Bool.and_eq_true] at h
    exact ⟨stmtValidBool_sound reorgHint relHint prog fnRegs θ heval h.1,
      contValidBool_sound reorgHint relHint prog fnRegs θ hcont h.2⟩
  | _, _, _, .ifTrue hcond heval, h => by
    simp only [stmtValidBool, Bool.and_eq_true] at h
    exact ⟨evalOpMoveTyEqBool_sound hcond h.1,
      stmtValidBool_sound reorgHint relHint prog fnRegs θ heval h.2⟩
  | _, _, _, .ifFalse hcond heval, h => by
    simp only [stmtValidBool, Bool.and_eq_true] at h
    exact ⟨evalOpMoveTyEqBool_sound hcond h.1,
      stmtValidBool_sound reorgHint relHint prog fnRegs θ heval h.2⟩
  | _, _, _, .matchSumLeft _ _ heval, h =>
    stmtValidBool_sound reorgHint relHint prog fnRegs θ heval h
  | _, _, _, .matchSumRight _ _ heval, h =>
    stmtValidBool_sound reorgHint relHint prog fnRegs θ heval h
  | _, _, _, .ifSymbolic hcond _ heval₀ heval₁, h => by
    simp only [stmtValidBool, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hc, hns1⟩, hns2⟩, ht1⟩, ht2⟩, hf1⟩, hf2⟩, h₀⟩, h₁⟩
    exact ⟨evalOpMoveTyEqBool_sound hcond hc,
      noSymB_of_bool (by simp [hns1, hns2]),
      symSizeMatchesAt_of_bool (by simp [ht1, ht2]),
      symSizeMatchesAt_of_bool (by simp [hf1, hf2]),
      stmtValidBool_sound reorgHint relHint prog fnRegs θ heval₀ h₀,
      stmtValidBool_sound reorgHint relHint prog fnRegs θ heval₁ h₁⟩
  | _, _, _, .postSplitPendingAndClear (τ_in := τ_in) heval .., h => by
    simp only [stmtValidBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨stmtValidBool_sound reorgHint relHint prog fnRegs θ heval h.1,
      fun hbor => by cases hbor.symm.trans h.2⟩
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, h => by
    simp only [stmtValidBool, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨stmtValidBool_sound reorgHint relHint prog fnRegs θ heval h.1.1, ?_, ?_⟩
    · intro i hi
      cases hf : findRelIdx? relHint (S₀[i]'hi) S with
      | none =>
        have hc := h.1.2 (S₀[i]'hi) (List.getElem_mem hi)
        simp [hf] at hc
      | some res =>
        have hc := h.1.2 (S₀[i]'hi) (List.getElem_mem hi)
        simp only [hf] at hc
        exact pickRelBranch_valid_of_find_some hf (hjoin (S₀[i]'hi) (List.getElem_mem hi))
          (stateRelValidBool_sound tps fnRegs θ res.2.2 hc)
    · intro q hq
      cases hf : findRelBack? relHint q S₀ with
      | none =>
        have hc := h.2 q hq
        simp [hf] at hc
      | some res =>
        have hc := h.2 q hq
        simp only [hf] at hc
        exact pickRelBack_valid_of_find_some hf (hback q hq)
          (stateRelValidBool_sound tps fnRegs θ res.2.2 hc)
  | _, _, _, .reorg .., h => by simp [stmtValidBool] at h
  | _, _, _, .callSymbolic .., h => by simp [stmtValidBool] at h
  | _, _, _, .callSymbolicWithPanic .., h => by simp [stmtValidBool] at h
  | _, _, _, .postReorg .., h => by simp [stmtValidBool] at h

private theorem contValidBool_sound {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt}
      {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      contValidBool relHint fnRegs θ c = true →
      symEvalContGen_valid reorgHint relHint prog fnRegs θ c
  | _, _, _, .nil _, _ => trivial
  | _, _, _, .consUnit heval₁ hrest, h => by
    simp only [contValidBool, Bool.and_eq_true] at h
    exact ⟨stmtValidBool_sound reorgHint relHint prog fnRegs θ heval₁ h.1,
      contValidBool_sound reorgHint relHint prog fnRegs θ hrest h.2⟩
  | _, _, _, .consOther _ hrest, h =>
    contValidBool_sound reorgHint relHint prog fnRegs θ hrest h
end

end Helpers

/-! ## Section 1: `id_mutex_adequate` (`id<Mutex<Int>>`, returns `42`) -/

section IdMutex

noncomputable def fSemIdMutex : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) ([] : LLBCSharp.Prog) (fun _ => none)
    θ_mutexInt idGenDeriv idFinalHint

private theorem idMutex_hbc :
    let lp := mainIdMutexLP fSemIdMutex
    BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
      idMutexIntSafeDecl.toSymbolicFunDecl fSemIdMutex := by
  intro lp
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) (fun _ _ => none) lp.toSymbolicProg lp.fnEnv θ_mutexInt
    (funDeclFlatSubstWF_of_bool validTySubst_id_mutexInt) idGenDeriv idFinalHint
    (stmtValidBool_sound _ _ _ _ _ _ (by decide)) ?_
    (hexit_panic_v := fun p hp hpan => by simp only [idGenDeriv, GenDeriv.SOf, List.mem_singleton] at hp; subst hp; cases hpan)
  intro p hp hret
  dsimp only [idGenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some idFinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem fSemIdMutex_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (mid : Nat)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (.inl (.adt "Mutex" (.nat mid), backs))) -∗
      wpWith MSpec ⊤ iprop(False) (fSemIdMutex [.adt "Mutex" (.nat mid)]) Q := by
  iintro HQ
  unfold fSemIdMutex synthGenFnSemFlat
  dsimp only [idGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton idFinalHint θ_mutexInt _ _ idFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  iapply HQ

theorem id_mutex_adequate :
    let lp := mainIdMutexLP fSemIdMutex
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine mainIdMutex_adequate fSemIdMutex idMutex_hbc ?_
  dsimp only
  intro _instBase γt mid Q
  exact @fSemIdMutex_wp .hasLC MgCellS (lpNestedGS (mainIdMutexLP fSemIdMutex)) _ mid Q

end IdMutex

/-! ## Section 2: `id_mutex_guard_adequate` (`id<MutexGuard<'2, Int>>`, returns `42`) -/

section IdMutexGuard

noncomputable def fSemIdMutexGuard : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) ([] : LLBCSharp.Prog) (fun _ => none)
    (θ_mutexGuardInt 2) idGenDeriv idFinalHint

private theorem idMutexGuard_hbc :
    let lp := mainIdMutexGuardLP fSemIdMutexGuard
    BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
      idMutexGuardIntSafeDecl.toSymbolicFunDecl fSemIdMutexGuard := by
  intro lp
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) (fun _ _ => none) lp.toSymbolicProg lp.fnEnv (θ_mutexGuardInt 2)
    (funDeclFlatSubstWF_of_bool validTySubst_id_mutexGuardInt) idGenDeriv idFinalHint
    (stmtValidBool_sound _ _ _ _ _ _ (by decide)) ?_
    (hexit_panic_v := fun p hp hpan => by simp only [idGenDeriv, GenDeriv.SOf, List.mem_singleton] at hp; subst hp; cases hpan)
  intro p hp hret
  dsimp only [idGenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some idFinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem fSemIdMutexGuard_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (mid mgid : Nat)
    (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (.inl (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), backs))) -∗
      wpWith MSpec ⊤ iprop(False)
        (fSemIdMutexGuard [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro HQ
  unfold fSemIdMutexGuard synthGenFnSemFlat
  dsimp only [idGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton idFinalHint (θ_mutexGuardInt 2) _ _ idFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  iapply HQ

theorem id_mutex_guard_adequate :
    let lp := mainIdMutexGuardLP fSemIdMutexGuard
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex_guard" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine mainIdMutexGuard_adequate fSemIdMutexGuard idMutexGuard_hbc ?_
  dsimp only
  intro _instBase γt mid mgid Q
  exact @fSemIdMutexGuard_wp .hasLC MgCellS
    (lpNestedGS (mainIdMutexGuardLP fSemIdMutexGuard)) _ mid mgid Q

end IdMutexGuard

/-! ## Section 3: `swap_mutex_adequate` (`swap<'0, Mutex<Int>>`, returns `99`) -/

section SwapMutex

noncomputable def fSemSwapMutex : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) ([] : LLBCSharp.Prog) (fun _ => none)
    θ_mutexInt swapGenDeriv swapFinalHint

private theorem swapMutex_hbc :
    let lp := mainSwapMutexLP fSemSwapMutex
    BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
      swapMutexIntSafeDecl.toSymbolicFunDecl fSemSwapMutex := by
  intro lp
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) (fun _ _ => none) lp.toSymbolicProg lp.fnEnv θ_mutexInt
    (funDeclFlatSubstWF_of_bool validTySubst_swap_mutexInt) swapGenDeriv swapFinalHint
    (stmtValidBool_sound _ _ _ _ _ _ (by decide)) ?_
    (hexit_panic_v := fun p hp hpan => by simp only [swapGenDeriv, GenDeriv.SOf, List.mem_singleton] at hp; subst hp; cases hpan)
  intro p hp hret
  dsimp only [swapGenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some swapFinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem fSemSwapMutex_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (mid1 mid2 : Nat) :
    ⊢@{IProp GF}
      wpWith MSpec ⊤ iprop(False)
        (fSemSwapMutex [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
        (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .pair (.adt "Mutex" (.nat mid2)) (.adt "Mutex" (.nat mid1))⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ (wx wy : Nat),
              wpWith MSpec ⊤ iprop(False)
                (back [.adt "Mutex" (.nat wx), .adt "Mutex" (.nat wy)])
                (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wy), .adt "Mutex" (.nat wx)]⌝)))))
          (fun _ => iprop(False))) := by
  istart
  unfold fSemSwapMutex synthGenFnSemFlat
  dsimp only [swapGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton swapFinalHint θ_mutexInt _ _ swapFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _
    isplitl []
    · ipureintro; rfl
    · iintro %wx %wy
      step_wp_itree

theorem swap_mutex_adequate :
    let lp := mainSwapMutexLP fSemSwapMutex
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine mainSwapMutex_adequate fSemSwapMutex swapMutex_hbc ?_
  dsimp only
  intro _instBase γt mid1 mid2
  exact @fSemSwapMutex_wp .hasLC MgCellS
    (lpNestedGS (mainSwapMutexLP fSemSwapMutex)) _ mid1 mid2

end SwapMutex

/-! ## Section 4: `f_mut2_mutex_adequate` (`f_mut2<'0, '1, Mutex<Int>>`, returns `20`) -/

section FMut2Mutex

noncomputable def fSemFMut2Mutex : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) ([] : LLBCSharp.Prog) (fun _ => none)
    θ_mutexInt fMut2GenDeriv fMut2FinalHint

private theorem fMut2Mutex_hbc :
    let lp := mainFMut2MutexLP fSemFMut2Mutex
    BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
      fMut2MutexIntSafeDecl.toSymbolicFunDecl fSemFMut2Mutex := by
  intro lp
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) (fun _ _ => none) lp.toSymbolicProg lp.fnEnv θ_mutexInt
    (funDeclFlatSubstWF_of_bool validTySubst_fMut2_mutexInt) fMut2GenDeriv fMut2FinalHint
    (stmtValidBool_sound _ _ _ _ _ _ (by decide)) ?_
    (hexit_panic_v := fun p hp hpan => by simp only [fMut2GenDeriv, GenDeriv.SOf, List.mem_singleton] at hp; subst hp; cases hpan)
  intro p hp hret
  dsimp only [fMut2GenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some fMut2FinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem fSemFMut2Mutex_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (mid1 mid2 : Nat) :
    ⊢@{IProp GF}
      wpWith MSpec ⊤ iprop(False)
        (fSemFMut2Mutex [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
        (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .pair (.adt "Mutex" (.nat mid1)) (.adt "Mutex" (.nat mid2))⌝ ∗
          ∃ b₀ b₁, ⌜r.2 = [b₀, b₁]⌝ ∗
            (∀ (wx : Nat),
              wpWith MSpec ⊤ iprop(False) (b₀ [.adt "Mutex" (.nat wx)])
                (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wx)]⌝))) ∗
            (∀ (wy : Nat),
              wpWith MSpec ⊤ iprop(False) (b₁ [.adt "Mutex" (.nat wy)])
                (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wy)]⌝)))))
          (fun _ => iprop(False))) := by
  istart
  unfold fSemFMut2Mutex synthGenFnSemFlat
  dsimp only [fMut2GenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton fMut2FinalHint θ_mutexInt _ _ fMut2FinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _
    isplitl []
    · ipureintro; rfl
    · isplitl
      · iintro %wx
        step_wp_itree
      · iintro %wy
        step_wp_itree

theorem f_mut2_mutex_adequate :
    let lp := mainFMut2MutexLP fSemFMut2Mutex
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) := by
  refine mainFMut2Mutex_adequate fSemFMut2Mutex fMut2Mutex_hbc ?_
  dsimp only
  intro _instBase γt mid1 mid2
  exact @fSemFMut2Mutex_wp .hasLC MgCellS
    (lpNestedGS (mainFMut2MutexLP fSemFMut2Mutex)) _ mid1 mid2

end FMut2Mutex

/-! ## Section 5: `choose_mutex_adequate` (`choose<'0, Mutex<Int>>`, returns `77`) -/

section ChooseMutex

noncomputable def fSemChooseMutex : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) chooseRelHint ([] : LLBCSharp.Prog) (fun _ => none)
    θ_mutexInt chooseGenDeriv chooseFinalHint

private theorem chooseMutex_hbc :
    let lp := mainChooseMutexLP fSemChooseMutex
    BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
      chooseMutexIntSafeDecl.toSymbolicFunDecl fSemChooseMutex := by
  intro lp
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) chooseRelHint lp.toSymbolicProg lp.fnEnv θ_mutexInt
    (funDeclFlatSubstWF_of_bool validTySubst_choose_mutexInt) chooseGenDeriv chooseFinalHint
    (stmtValidBool_sound _ _ _ _ _ _ (by decide)) ?_
    (hexit_panic_v := fun p hp hpan => by simp only [chooseGenDeriv, GenDeriv.SOf, List.mem_singleton] at hp; subst hp; cases hpan)
  intro p hp hret
  dsimp only [chooseGenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some chooseFinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem fSemChooseMutex_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (mid1 mid2 : Nat) :
    ⊢@{IProp GF}
      wpWith MSpec ⊤ iprop(False)
        (fSemChooseMutex [.lit (.bool true), .adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
        (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .adt "Mutex" (.nat mid1)⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ (w : Nat),
              wpWith MSpec ⊤ iprop(False) (back [.adt "Mutex" (.nat w)])
                (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat w), .adt "Mutex" (.nat mid2)]⌝)))))
          (fun _ => iprop(False))) := by
  istart
  unfold fSemChooseMutex synthGenFnSemFlat
  dsimp only [chooseGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton chooseFinalHint θ_mutexInt _ _ chooseFinalHint_exit]
  conv => arg 2; arg 4; congr; · whnf
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _
    isplitl []
    · ipureintro; rfl
    · iintro %w
      step_wp_itree

theorem choose_mutex_adequate :
    let lp := mainChooseMutexLP fSemChooseMutex
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) := by
  refine mainChooseMutex_adequate fSemChooseMutex chooseMutex_hbc ?_
  dsimp only
  intro _instBase γt mid1 mid2
  exact @fSemChooseMutex_wp .hasLC MgCellS
    (lpNestedGS (mainChooseMutexLP fSemChooseMutex)) _ mid1 mid2

end ChooseMutex

end LeanDev.LLBC.GenericSafe
