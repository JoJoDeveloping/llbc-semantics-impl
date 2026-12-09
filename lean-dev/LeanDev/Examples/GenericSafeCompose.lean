import LeanDev.LLBCSharp.Generic.ComposeGenDeriv
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeExterns
import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.EvalStmt
import LeanDev.Examples.Utils.ReorgAndStateRel
import LeanDev.Examples.NormITreeLhs
import LeanDev.UnsafeAutomationProj
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.ITree.Iris.Tactics

/-!
# Closed Unconditional End-to-End `PL.Iris` Adequacy for Generic-Calling-Generic `apply_id_twice` (`Examples/GenericSafeCompose.lean`)

Lowers **both** `Decls.idGenDeriv` (`Generic/GenDerivs.lean`) and `applyIdTwiceGenDeriv`
(`Generic/ComposeGenDeriv.lean`) directly via `SubstTop.borrowChecksSafeNested_of_genDeriv_flat_with`
(with **zero** monomorphic `#compile_llbc_prog` re-borrow-checking on either `id` or
`apply_id_twice` — only the 3 concrete `main_*` callers are borrow-checked) and proves closed,
unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems for 3 generic-composition
entry points:
1. `id_twice_opt_shr_int_adequate` (`"main_id_twice_opt_shr_int"`, `T = Option<&'2 Int>`, returns `77`)
2. `id_twice_cell_adequate` (`"main_id_twice_cell"`, `T = Cell<Int>`, returns `99`)
3. `id_twice_mutex_guard_adequate` (`"main_id_twice_mutex_guard"`, `T = MutexGuard<'2, Int>`, returns `65`)
-/

namespace LeanDev.LLBC.GenericSafeCompose

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

local macro "step_wp_itree" : tactic =>
  `(tactic|
    ((first
       | (conv => arg 2; arg 4; norm_itree_lhs)
       | (conv => arg 1; arg 4; norm_itree_lhs)
       | (conv => arg 2; arg 3; norm_itree_lhs)
       | (conv => arg 1; arg 3; norm_itree_lhs));
     try wp_val))

local macro "mg_wp_bind" : tactic =>
  `(tactic| rw [LeanDev.ITree.Iris.wpWith_bind_eq])

local macro "mg_wp_step_later" : tactic =>
  `(tactic| (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))

/-! ## Section 0: Computable Lowering Checkers & 3-Safe-Function `LinkedProgNested` Harness -/

/-- Concrete substitution `T ↦ Option<&'c Int>` (`Sum (&'c Int) Unit`), satisfying
    `isSymProjHead = true` (`flatTvarShapeOk false = true`) on bare `.tvar 0` parameters. -/
def θ_optShrInt (c : LLBC.RegionVar) : TySubst :=
  fun _ => .sum (.ref c .int) .unit

theorem validTySubst_id_optShrInt :
    ValidTySubst Decls.idGenDecl.tyParams Decls.idGenDecl.regions (θ_optShrInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_applyIdTwice_optShrInt :
    ValidTySubst applyIdTwiceGenDecl.tyParams applyIdTwiceGenDecl.regions (θ_optShrInt 2) :=
  validTySubstBool_sound (by decide)

section Helpers

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List LLBCSharp.ReorgStep) :=
  fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).getD (fun _ => ITree.panic)) := by
  cases h : synthesizeFunSemITree? noPol prog fnEnv fd fuel with
  | none => simp [h] at hsome
  | some sem =>
    exact borrowChecksSafeNested_of_flat_compiled
      (borrowChecksSem_of_synthesizeFunSemITree? h)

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
    !(LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows || tp.outlivesRegions.isEmpty)

private theorem funDeclFlatSubstWF_of_bool {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hb : funDeclFlatSubstWFBool gfd θ = true := by decide) :
    FunDeclFlatSubstWF gfd θ := by
  simp only [funDeclFlatSubstWFBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    beq_iff_eq, bne_iff_ne] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  refine ⟨hval, hnd, ?_, ?_, ?_, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_⟩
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
    rw [hr] at htp3; dsimp only at htp3; rw [hmc] at htp3; cases htp3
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

private def mergeConcreteValidBool (tps : List TyParamDecl) (θ : TySubst)
    (Ω_l : GState) (A₀ A₁ A_out : GRegionAbs) : Bool :=
  (A₀.isErased tps θ && A₁.isErased tps θ) ||
  (!A₀.isErased tps θ && !A₁.isErased tps θ &&
    Ω_l.abs.all (fun B => B.waitsOn.isEmpty && B.edgeOutIds.isEmpty) &&
    (A₀.regions ++ A₁.regions).all (fun r₁ =>
      (A₀.regions ++ A₁.regions).all (fun r₂ =>
        (r₁ == r₂) || (mapRegion tps θ r₁).all (fun c => !(mapRegion tps θ r₂).contains c))) &&
    A₀.projs.all (fun | .projLoans _ τ _ => τ.noRawPtrRegionsOf tps | _ => true) &&
    (let Ω_c := substGStateWith false (fun _ => 0) tps θ Ω_l
     let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
       (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]
     match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
           substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A_out with
     | some A₀_c, some A₁_c, some A_c =>
       A₀_c.vals.isEmpty && A₁_c.vals.isEmpty &&
       A₀_c.projs.all (fun
         | .projLoans σ τ₀ R₀ =>
           A₁_c.projs.all (fun
             | .projBorrows σ' τ₁ R₁ =>
               (σ != σ') ||
               (!A_c.projs.contains (.projLoans σ τ₀ R₀) &&
                !A_c.projs.contains (.projBorrows σ τ₁ R₁))
             | _ => true)
         | _ => true) &&
       A₀_c.projBorrowsData.all (fun p => A₁_c.projBorrowsData.all (fun q => p.1 != q.1)) &&
       A₀_c.uniqProjCancel A₁_c
     | _, _, _ => false))

private theorem mergeConcreteValidBool_sound (tps : List TyParamDecl) (θ : TySubst)
    (Ω_l : GState) (A₀ A₁ A_out : GRegionAbs)
    (hb : mergeConcreteValidBool tps θ Ω_l A₀ A₁ A_out = true) :
    MergeConcreteValid false (fun _ => 0) tps θ Ω_l A₀ A₁ A_out false false := by
  refine ⟨(fun h => by rcases h with h | h <;> cases h), ?_⟩
  simp only [mergeConcreteValidBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
  rcases hb with ⟨he₀, he₁⟩ | ⟨⟨⟨⟨⟨hne₀, hne₁⟩, hwe⟩, hreg⟩, hnr⟩, hbody⟩
  · exact Or.inl ⟨he₀, he₁⟩
  · right
    rw [List.all_eq_true] at hwe hreg hnr
    refine ⟨hne₀, hne₁, ?_, ?_, ?_, ?_, (fun h => by cases h), ?_⟩
    · intro B hB _ _
      have hw := hwe B hB
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hw
      simp [hw.2]
    · intro B hB
      have hw := hwe B hB
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hw
      simp [hw.1, hw.2]
    · intro r₁ hr₁ r₂ hr₂ hne_r c hc₁ hc₂
      have hr := hreg r₁ hr₁
      rw [List.all_eq_true] at hr
      have hr' := hr r₂ hr₂
      simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hr'
      rcases hr' with rfl | hdisj
      · exact hne_r rfl
      · have hnc := hdisj c hc₁
        rw [List.contains_iff_mem.mpr hc₂] at hnc
        cases hnc
    · intro σ τ R hp
      exact hnr _ hp
    · dsimp only at hbody ⊢
      cases hf₀ : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₀.absId with
      | none => simp [hf₀] at hbody
      | some A₀_c =>
        cases hf₁ : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₁.absId with
        | none => simp [hf₀, hf₁] at hbody
        | some A₁_c =>
          cases hfo : substGRegionAbsWith? false (fun _ => 0) tps θ
              ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
                (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]) A_out with
          | none => simp [hf₀, hf₁, hfo] at hbody
          | some A_c =>
            simp only [hf₀, hf₁, hfo, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hbody
            rcases hbody with ⟨⟨⟨⟨hv₀, hv₁⟩, hunc⟩, hdisjB⟩, huniqC⟩
            dsimp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_, ?_, huniqC, ?_, ?_,
              (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
            · intro ℓ hc; simp [LLBCSharp.RegionAbs.containsBorrowShrRes, hv₁] at hc
            · intro ℓ hc; simp [LLBCSharp.RegionAbs.containsLoanMut, hv₀] at hc
            · intro ℓ hc; simp [LLBCSharp.RegionAbs.containsLoanMut, hv₀] at hc
            · intro σ τ₀ τ₁ R₀ R₁ hp₀ hp₁
              have h1 := hunc _ hp₀
              rw [List.all_eq_true] at h1
              have h2 := h1 _ hp₁
              simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, Bool.not_eq_true'] at h2
              rcases h2 with hne | ⟨hnc₀, hnc₁⟩
              · exact absurd rfl hne
              · exact ⟨fun hm => Bool.false_ne_true (hnc₀.symm.trans (List.contains_iff_mem.mpr hm)),
                       fun hm => Bool.false_ne_true (hnc₁.symm.trans (List.contains_iff_mem.mpr hm))⟩
            · intro p hp q hq
              simpa [bne_iff_ne] using hdisjB p hp q hq
            · intro _ _ _ _ h; rw [hv₀, hv₁] at h; rcases h with h | h <;> cases h
            · intro _ _ _ _ h
              simp [LLBCSharp.RegionAbs.containsLoanMut, hv₀, hv₁] at h

private def stateRelValidBool (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar)
    (θ : TySubst) : {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → Bool
  | _, _, .refl _ => true
  | _, _, .trans a b => stateRelValidBool tps fnRegs θ a && stateRelValidBool tps fnRegs θ b
  | _, _, .toSymbolic .. => true
  | _, _, .moveValue .. => true
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | _, _, .toAbsSymB .. => false
  | _, _, .substSymBAt .. => true
  | _, _, .substLoan .. => false
  | _, _, .reborrowMutBorrow .. => true
  | Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    mergeConcreteValidBool tps θ Ω_l A₀ A₁ A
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
  | mergeAbs =>
    exact mergeConcreteValidBool_sound tps θ _ _ _ _ h
  | toAbsSymB | substLoan | mergeAbsWaits | mergeParentChildWaits =>
    simp [stateRelValidBool] at h
  | absPermProjs =>
    refine validForConcrete_absPermProjs_false (fun A_c hA_c => ?_)
    dsimp only [stateRelValidBool] at h
    rw [hA_c] at h
    simpa [decide_eq_true_eq] using h

private theorem synthExitContsFlat_singleton {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ Ω' Ω₁ : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ [(LLBCSharp.Outcome.ret, Ω')], p.1 = .panic ∨ ∃ Ω₁', p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁'))
    {hf : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁}
    (hopt : finalHint Ω' = some ⟨Ω₁, hf⟩) :
    synthExitContsFlat (E := E) finalHint θ rem remE hinit hexit =
      [synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf hf)
        (LLBCSharp.finalContITree (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
          (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)))] := by
  dsimp only [synthExitContsFlat, pickFinalRet]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
  rw [pickFinal_some hopt]

private def applyIdTwiceCallValidBool (prog : LLBCSharp.Prog) (θ : TySubst) : Bool :=
  let tps := applyIdTwiceGenDecl.tyParams
  tps.all (fun tp => tp.noBorrows ||
    SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id))) &&
  tps.all (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum) &&
  match prog.findFun? "id" with
  | none => false
  | some fd =>
    (fd.regions == (implicitRegsGen tps).flatMap (mapRegion tps θ)) &&
    (fd.params.map Prod.snd == [substGTySym θ (.tvar 0)]) &&
    (fd.retTy == substGTySym θ (.tvar 0)) &&
    fd.outlives.isEmpty &&
    (fd.isPureShrCallee == true) &&
    (LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty

private theorem applyIdTwice_eval_valid (prog : LLBCSharp.Prog) (θ : TySubst)
    (hb : applyIdTwiceCallValidBool prog θ = true := by decide) :
    symEvalStmtGen_valid applyIdTwiceReorgHint applyIdTwiceRelHint prog
      applyIdTwiceGenDecl.regions θ applyIdTwiceGenDeriv.hevalOf := by
  simp only [applyIdTwiceCallValidBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hb
  rcases hb with ⟨⟨hft, hns⟩, hfd_opt⟩
  cases hfind : prog.findFun? "id" with
  | none => simp [hfind] at hfd_opt
  | some fd =>
    simp only [hfind, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hfd_opt
    rcases hfd_opt with ⟨⟨⟨⟨⟨hregs, hparams⟩, hret⟩, hout⟩, hpure⟩, hni⟩
    have hft' : ∀ tp ∈ applyIdTwiceGenDecl.tyParams, tp.noBorrows = false →
        SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp hnb
      rcases hft tp htp with hnb_t | hok
      · cases hnb.symm.trans hnb_t
      · exact hok
    have hreg10 : ∀ r, (GTy.tvar 0).containsRegion applyIdTwiceGenDecl.tyParams r = true →
        r ∈ ([] : List LLBC.RegionVar) ++ implicitRegsGen applyIdTwiceGenDecl.tyParams := by
      intro r hr
      have hr' : 10 = r := by
        dsimp [applyIdTwiceGenDecl, GTy.containsRegion] at hr
        simpa using hr
      subst hr'
      decide
    have hsc10 : SubstGInstSig.ScopedReg applyIdTwiceGenDecl.tyParams θ 10 :=
      Or.inr ⟨{ id := 0, implicitRegion := some 10 }, List.mem_singleton.mpr rfl, rfl, rfl⟩
    dsimp only [applyIdTwiceGenDeriv, GenDeriv.hevalOf, applyIdTwice_eval,
      applyIdTwice_step1, applyIdTwice_step2, symEvalStmtGen_valid, symEvalContGen_valid]
    refine ⟨?_, ⟨?_, trivial, trivial⟩, trivial⟩
    · refine ⟨⟨rfl, trivial⟩, hft', hns, fd, hfind, hregs, hparams, hret, hout, hpure,
        (fun _ h => by cases h), by decide, by decide, by decide,
        (fun τ hτ ρ hρ => by
          simp only [idGenSig, Decls.idGenDecl, List.mem_map, Prod.exists,
            List.mem_singleton] at hτ
          rcases hτ with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; cases hρ),
        (fun τ hτ r hr => by
          simp only [idGenSig, Decls.idGenDecl, List.mem_map, Prod.exists,
            List.mem_singleton] at hτ
          rcases hτ with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; exact hreg10 r hr),
        by decide, (fun _ h => by cases h), hreg10,
        (fun tp htp _ r_tp _ hne => by cases hne),
        ?_, (fun A hA id hid => by
          have : applyIdTwice_Ω₁_n.abs = [applyIdTwice_init_abs] := rfl
          rw [this, List.mem_singleton] at hA; subst hA; cases hid),
        hni⟩
      intro A hA σ τ R hp
      have habs : applyIdTwice_Ω₁_n.abs = [applyIdTwice_init_abs] := rfl
      rw [habs, List.mem_singleton] at hA; subst hA
      simp only [applyIdTwice_init_abs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp <;> cases hp
      refine ⟨by decide, (fun _ h => by cases h),
        (fun r hr => by have := hreg10 r hr; simp [implicitRegsGen, applyIdTwiceGenDecl] at this; subst this; exact hsc10),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hsc10),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; decide)⟩
    · refine ⟨⟨rfl, trivial⟩, hft', hns, fd, hfind, hregs, hparams, hret, hout, hpure,
        (fun _ h => by cases h), by decide, by decide, by decide,
        (fun τ hτ ρ hρ => by
          simp only [idGenSig, Decls.idGenDecl, List.mem_map, Prod.exists,
            List.mem_singleton] at hτ
          rcases hτ with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; cases hρ),
        (fun τ hτ r hr => by
          simp only [idGenSig, Decls.idGenDecl, List.mem_map, Prod.exists,
            List.mem_singleton] at hτ
          rcases hτ with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; exact hreg10 r hr),
        by decide, (fun _ h => by cases h), hreg10,
        (fun tp htp _ r_tp _ hne => by cases hne),
        ?_, (fun A hA id hid => by
          have : applyIdTwice_Ω₂_n.abs = [applyIdTwice_init_abs, applyIdTwice_call1_abs] := rfl
          rw [this] at hA
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
          rcases hA with rfl | rfl <;> cases hid),
        hni⟩
      intro A hA σ τ R hp
      have habs : applyIdTwice_Ω₂_n.abs = [applyIdTwice_init_abs, applyIdTwice_call1_abs] := rfl
      rw [habs] at hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl
      · simp only [applyIdTwice_init_abs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp | hp <;> cases hp
        refine ⟨by decide, (fun _ h => by cases h),
          (fun r hr => by have := hreg10 r hr; simp [implicitRegsGen, applyIdTwiceGenDecl] at this; subst this; exact hsc10),
          (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hsc10),
          (fun r hr => by rw [List.mem_singleton] at hr; subst hr; decide)⟩
      · simp only [applyIdTwice_call1_abs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp | hp <;> cases hp
        refine ⟨by decide, (fun _ h => by cases h),
          (fun r hr => by have := hreg10 r hr; simp [implicitRegsGen, applyIdTwiceGenDecl] at this; subst this; exact hsc10),
          (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hsc10),
          (fun r hr => by rw [List.mem_singleton] at hr; subst hr; decide)⟩

/-! ### 3-Safe-Function `LinkedProgNested` Construction & Adequacy Wrapper -/

noncomputable def mkThreeFunBaseFnEnv
    (externs : List (ExternFunNested SpecE))
    (f_sem_id f_sem_twice : LLBCSharp.FnSem SpecE) :
    LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    ((externs.map fun ef => (ef.sig.name, ef.fSem)) ++
      [("id", f_sem_id), ("apply_id_twice", f_sem_twice)])
    (fun _ => none)

noncomputable def mkThreeFunLP
    (externs : List (ExternFunNested SpecE))
    (idSafe twiceSafe mainSafe : LLBCSharp.SafeFunDecl)
    (f_sem_id f_sem_twice main_sem : LLBCSharp.FnSem SpecE) :
    LinkedProgNested SpecE :=
  { externFuns := externs
    safeFuns := [idSafe, twiceSafe, mainSafe]
    safeFnEnv := LLBCSharp.buildFnEnv
      [(idSafe.decl.name, f_sem_id), (twiceSafe.decl.name, f_sem_twice),
       (mainSafe.decl.name, main_sem)]
      (fun _ => none)
    adtEnv := fun {_ _ _} => dynMgCellAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMgCellAdtEnv_wf }

private theorem dynMgCell_hasMutexGuardAdtEnv {hlc : HasLC}
    [_instBase : LLBC.Iris.LLBCBaseGS hlc MgCellS] :
    let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
      ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
    letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
    letI : CellGpreS MgCellS := (Classical.choice hMC).2
    HasMutexGuardAdtEnv (hlc := hlc) (GF := MgCellS)
      (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS)) := by
  intro hMC
  letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  letI : CellGpreS MgCellS := (Classical.choice hMC).2
  change HasMutexGuardAdtEnv (hlc := hlc) (GF := MgCellS)
    (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS))
  rw [dynMgCellAdtEnv_eq hMC]
  exact mgCellAdtEnv_hasMutexGuardAdtEnv

private theorem dynMgCell_hasCellAdtEnv {hlc : HasLC}
    [_instBase : LLBC.Iris.LLBCBaseGS hlc MgCellS] :
    let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
      ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
    letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
    letI : CellGpreS MgCellS := (Classical.choice hMC).2
    HasCellAdtEnv (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS)) := by
  intro hMC
  letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  letI : CellGpreS MgCellS := (Classical.choice hMC).2
  change HasCellAdtEnv (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS))
  rw [dynMgCellAdtEnv_eq hMC]
  exact mgCellAdtEnv_hasCellAdtEnv

private theorem buildFnEnv_find?_eq {Eff : Effect} (xs : List (ExternFunNested Eff))
    (extra : List (String × LLBCSharp.FnSem Eff)) (base : LLBCSharp.FnEnv Eff) (nm : String) :
    LLBCSharp.buildFnEnv ((xs.map fun ef => (ef.sig.name, ef.fSem)) ++ extra) base nm =
      match xs.find? (·.sig.name == nm) with
      | some ef => some ef.fSem
      | none => LLBCSharp.buildFnEnv extra base nm := by
  induction xs with
  | nil => rfl
  | cons ef rest ih =>
    simp only [List.map_cons, List.cons_append, LLBCSharp.buildFnEnv, List.find?_cons] at ih ⊢
    by_cases hnm : ef.sig.name = nm
    · subst hnm; simp
    · have hbeq : (ef.sig.name == nm) = false := _root_.beq_false_of_ne hnm
      simp only [hbeq] at ih ⊢
      exact ih

private theorem mkThreeFunLP_fnEnv_eq_base {externs : List (ExternFunNested SpecE)}
    {idSafe twiceSafe mainSafe : LLBCSharp.SafeFunDecl}
    {f_sem_id f_sem_twice main_sem : LLBCSharp.FnSem SpecE}
    (hid_nm : idSafe.decl.name = "id" := by rfl)
    (htw_nm : twiceSafe.decl.name = "apply_id_twice" := by rfl)
    {nm : String} (hne_main : nm ≠ mainSafe.decl.name) :
    (mkThreeFunLP externs idSafe twiceSafe mainSafe f_sem_id f_sem_twice main_sem).fnEnv nm =
      mkThreeFunBaseFnEnv externs f_sem_id f_sem_twice nm := by
  dsimp only [LinkedProgNested.fnEnv, mkThreeFunLP, mkThreeFunBaseFnEnv]
  rw [hid_nm, htw_nm]
  rw [buildFnEnv_find?_eq externs [("id", f_sem_id), ("apply_id_twice", f_sem_twice)] _ nm]
  cases externs.find? (·.sig.name == nm) with
  | some _ => rfl
  | none =>
    dsimp only [LLBCSharp.buildFnEnv, List.find?]
    cases ("id" == nm)
    · cases ("apply_id_twice" == nm)
      · rw [_root_.beq_false_of_ne (Ne.symm hne_main)]
      · rfl
    · rfl

private theorem mkThreeFunLP_fnEnv_main {externs : List (ExternFunNested SpecE)}
    {idSafe twiceSafe mainSafe : LLBCSharp.SafeFunDecl}
    {f_sem_id f_sem_twice main_sem : LLBCSharp.FnSem SpecE}
    (hnot_ext : externs.find? (·.sig.name == mainSafe.decl.name) = none)
    (hne1 : idSafe.decl.name ≠ mainSafe.decl.name)
    (hne2 : twiceSafe.decl.name ≠ mainSafe.decl.name) :
    (mkThreeFunLP externs idSafe twiceSafe mainSafe f_sem_id f_sem_twice main_sem).fnEnv
      mainSafe.decl.name = some main_sem := by
  dsimp only [LinkedProgNested.fnEnv, mkThreeFunLP]
  rw [hnot_ext]
  dsimp only [LLBCSharp.buildFnEnv, List.find?]
  rw [_root_.beq_false_of_ne hne1, _root_.beq_false_of_ne hne2, beq_self_eq_true]

private theorem adequate_of_threeFunLP_wp
    (externs : List (ExternFunNested SpecE))
    (idSafe twiceSafe : LLBCSharp.SafeFunDecl) (mainDecl : LLBC.FunDecl)
    (expected : Int)
    (f_sem_id f_sem_twice main_sem : LLBCSharp.FnSem SpecE)
    (hnodup : ((mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_id f_sem_twice main_sem).allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ externs, ef.WellFormed)
    (hsafe_wf : ∀ fd ∈ (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_id f_sem_twice main_sem).safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true)
    (hfind_sig : (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_id f_sem_twice main_sem).findSig? mainDecl.name = some mainDecl.sig)
    (hparams : mainDecl.sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy mainDecl.sig.retTy).hasBorrows = Bool.false := by rfl)
    (hout : mainDecl.sig.outlives = [] := by rfl)
    (hlook_id : (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_id f_sem_twice main_sem).fnEnv idSafe.decl.name = some f_sem_id)
    (hlook_twice : (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_id f_sem_twice main_sem).fnEnv twiceSafe.decl.name = some f_sem_twice)
    (hlook_main : (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_id f_sem_twice main_sem).fnEnv mainDecl.name = some main_sem)
    (hbc_id : BorrowChecksSafeNested
      (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem).toSymbolicProg
      (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem).fnEnv
      idSafe.toSymbolicFunDecl f_sem_id)
    (hbc_twice : BorrowChecksSafeNested
      (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem).toSymbolicProg
      (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem).fnEnv
      twiceSafe.toSymbolicFunDecl f_sem_twice)
    (hbc_main : BorrowChecksSafeNested
      (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem).toSymbolicProg
      (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem).fnEnv
      (SafeFunDecl.ofDecl mainDecl).toSymbolicFunDecl main_sem)
    (hext_sound :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (ef : ExternFunNested SpecE),
        ef ∈ externs →
        let _ : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS lp
        @ExternFnBodySoundNested .hasLC .NotStuck MgCellS _ SpecE
          (fun γt => @mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
          lp ef)
    (hwp :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId),
        ⊢@{IProp MgCellS}
          wp (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ (main_sem []) (fun r => iprop(⌜r.1 = .lit (.int expected)⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainDecl.name [])
      (initPLProgRtState (mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_id f_sem_twice main_sem).toPLProg)
      (fun v _ => v = .val [.lit (.int expected)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  let lp := mkThreeFunLP externs idSafe twiceSafe (SafeFunDecl.ofDecl mainDecl)
    f_sem_id f_sem_twice main_sem
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, mkThreeFunLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl | rfl
    · exact ⟨f_sem_id, hlook_id, hbc_id⟩
    · exact ⟨f_sem_twice, hlook_twice, hbc_twice⟩
    · exact ⟨main_sem, hlook_main, hbc_main⟩
  refine pl_adequate_lit_of_linkedProgNested_wp
    (GF := MgCellS) (lp := lp) hnodup hext_wf hsafe_wf hbc
    (sig := mainDecl.sig) (.int expected) hfind_sig hparams hnb
    (f_sem := main_sem) hlook_main (fun {_} γt => ?_) hout
  let MSpecs : LLBC.ThreadId → MagicSpecs MgCellS SpecE := fun γt' =>
    @mgCellMagicSpecs .hasLC MgCellS
      (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact fun ef hef => hext_sound ef hef
  · exact hwp γt

end Helpers

/-! ## Section 1: Extern `FnSem` WP Helpers (`Cell<Int>` & `Mutex<Int>` / `MutexGuard<'2, Int>`) -/

section ExternFSemWP

private theorem dataValHasTy_int (n : Int) :
    LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) n)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) :=
  LLBCSharp.toDataVal_hasTy (toSymbolicTy .int) n

private theorem wp_cellNew_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ cid : Nat, cellModel cid (.lit (.int n)) -∗ Q (.adt "Cell" (.nat cid), [])) -∗
      wpWith MSpec M Φ_panic
        ((cellNewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  have heq : (cellNewExternOf .int name).toNested.fSem [.lit (.int n)] =
      ITree.bind (SpecE.call "cell" "new" [.lit (.int n)]
        (.data (.adt "Cell" .nat)) (some (1, .bot .int)))
        (fun cid => ITree.ret (.adt "Cell" (.nat cid), [])) := rfl
  rw [heq, wpWith_bind_eq]
  have h1 := wp_cell_new_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := Φ_panic) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %cid Hmod
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod

private theorem wp_cellSet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) {hv_old : LLBCSharp.DataVal} (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid hv_old -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.lit .unit, [])) -∗
      wpWith MSpec M Φ_panic
        ((cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)]) Q := by
  iintro Hmod HQ
  have heq : (cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)] =
      ITree.bind (SpecE.call "cell" "set" [.adt "Cell" (.nat cid), .lit (.int n)]
        (.data .unit) (some (1, .bot .int)))
        (fun _ => ITree.ret (.lit .unit, [])) := rfl
  rw [heq, wpWith_bind_eq]
  have h1 := wp_cell_set_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := Φ_panic)
    .int cid (hv_old := hv_old) n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %_ Hmod'
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod'

private theorem wp_cellIntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      Q (.lit (.int n), []) -∗
      wpWith MSpec M Φ_panic
        ((cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  have heq : (cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "into_inner" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl
  rw [heq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_cell_into_inner_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := Φ_panic)
    .int .int cid n
  dsimp only [toSymbolicTy, eraseTyData, toDataVal, fromDataValD] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z %hz
  rw [hz]
  simp only [dataToEraseTy, ofDataValD, Option.getD]
  rw [wpWith_ret]; imodintro
  rw [wpWith_ret]; imodintro
  iexact HQ

private theorem wp_mutex3New_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ mid : Nat,
        mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.adt "Mutex" (.nat mid), [])) -∗
      wpWith MSpec M Φ_panic
        ((mutex3NewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  have heq : (mutex3NewExternOf .int name).toNested.fSem [.lit (.int n)] =
      ITree.bind (SpecE.call "mutex3" "new" [.lit (.int n)]
        (.data (.adt "Mutex" .nat)) (some (1, .bot .int)))
        (fun mid => ITree.ret (.adt "Mutex" (.nat mid), [])) := rfl
  rw [heq, wpWith_bind_eq]
  have h1 := wp_mutex3_new_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n)
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %mid ⟨Hmod, Hlf⟩
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod Hlf

private theorem wp_mutex3Lock_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      (∀ mgid : Nat,
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
        mutexGuardCinvTok .int mid mgid -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
        Q (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), [])) -∗
      wpWith MSpec M Φ_panic
        ((mutex3LockExternOf .int rfl name).toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  have heq : (mutex3LockExternOf .int rfl name).toNested.fSem [.adt "Mutex" (.nat mid)] =
      ITree.bind (mutex3LockCore .int mid)
        (fun p => ITree.ret (.adt "MutexGuard" (.prod (.nat p.1) (.nat p.2)), [])) := rfl
  rw [heq, wpWith_bind_eq]
  have h1 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int rfl mid n
  dsimp only [toSymbolicTy, toDataVal] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n) Hmod Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %p ⟨%hp, Hmg, Htok, Hlf'⟩
  rcases p with ⟨mid', mgid⟩
  dsimp only at hp; subst hp
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmg Htok Hlf'

private theorem wrapReturnDataNested_guardDerefMut_int_eq
    (x : LLBCSharp.eraseTy (toSymbolicTy .int))
    (b₁ : EraseBackClosure SpecE [eraseTyData (toSymbolicTy .int)]
      [.adt "MutexGuard" (.prod .nat .nat)])
    (bp bm : EraseBackClosure SpecE [] []) :
    LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub
      (cast (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl) "guard_deref_mut").symm
        (x, (b₁, (bp, bm)))) =
      (LLBCSharp.toDataVal (toSymbolicTy .int) x,
        [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy .int)]
          [.adt "MutexGuard" (.prod .nat .nat)] b₁,
         LLBCSharp.wrapBackClosure [] [] bp,
         LLBCSharp.wrapBackClosure [] [] bm]) := rfl

private theorem wp_guardDerefMut_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (n : Int)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
      (∀ (x_cur : Int) (b_main b_pipe b_zero : LLBCSharp.BackClosure SpecE),
        ⌜x_cur = n⌝ -∗
        (∀ (x_new : Int) P,
          (mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int x_new)) -∗
            P [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) -∗
          wpWith MSpec M Φ_panic (b_main [.lit (.int x_new)]) P) -∗
        (∀ P, P [] -∗ wpWith MSpec M Φ_panic (b_pipe []) P) -∗
        (∀ P, P [] -∗ wpWith MSpec M Φ_panic (b_zero []) P) -∗
        Q (.lit (.int x_cur), [b_main, b_pipe, b_zero])) -∗
      wpWith MSpec M Φ_panic
        ((guardDerefMutExternOf .int rfl "guard_deref_mut" rfl (fun _ => rfl)).fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro Hmg HQ
  have hsem_unfold :
      (guardDerefMutExternOf .int rfl "guard_deref_mut" rfl (fun _ => rfl)).fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
        ITree.bind (guardDerefMutFnOf .int rfl "guard_deref_mut" rfl (fun _ => rfl) (mid, mgid))
          fun res =>
            .ret (LLBCSharp.wrapReturnDataNested
              (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub res) := rfl
  rw [hsem_unfold]
  dsimp only [guardDerefMutFnOf]
  have hcore_eq :
      ITree.bind
          (cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
              (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl) "guard_deref_mut").symm)
            (guardDerefMutCore .int (mid, mgid)))
          (fun res =>
            .ret (LLBCSharp.wrapReturnDataNested
              (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub res)) =
        ITree.bind (guardDerefMutCore .int (mid, mgid)) (fun res =>
          .ret (LLBCSharp.wrapReturnDataNested
            (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub
            (cast (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl)
              "guard_deref_mut").symm res))) := by
    have hgen : ∀ (A B : Type) (h : A = B) (t : ITree (BaseE ⊕ₑ SpecE) B)
        (f : A → ITree (BaseE ⊕ₑ SpecE) (FnRetData SpecE)),
        ITree.bind (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h.symm) t) f =
          ITree.bind t (fun r => f (cast h.symm r)) := by
      intro A B h t f; subst h; rfl
    exact hgen _ _ (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl)
      "guard_deref_mut") _ _
  rw [hcore_eq]
  dsimp only [guardDerefMutCore]
  rw [ITree.bind_assoc, wpWith_bind_eq]
  have hme := wp_guard_mut_enter_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int mid mgid (.lit (.int n))
  ihave Hme := hme $$ Hmg
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ]
  rotate_left 1
  · iexact Hme
  · iintro %z_cur %hz
    have hz_eq : dataToEraseTy (toSymbolicTy .int) z_cur = n := by
      have hz' : toDataValD (eraseTyData (toSymbolicTy .int)) z_cur = .lit (.int n) := hz
      simp only [toSymbolicTy, eraseTyData, toDataValD] at hz'
      injection hz' with hl; injection hl
    rw [ITree.bind_ret, wpWith_ret]; imodintro
    erw [wrapReturnDataNested_guardDerefMut_int_eq (dataToEraseTy (toSymbolicTy .int) z_cur)
      (fun x_new =>
        ITree.bind (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)),
           toDataValD (eraseTyData (toSymbolicTy .int)) x_new]
          (.data .unit) none) fun _ => .ret (mid, mgid))
      (fun _ => .ret ()) (fun _ => .ret ())]
    rw [hz_eq]
    dsimp only [toSymbolicTy, toDataVal]
    iapply HQ $$ %n
    · ipureintro; rfl
    · iintro %x_new %P HP
      simp only [wrapBackClosure, eraseTyData, fromDataTupleD, toDataValD, fromDataValD,
        ofDataValD, Option.getD, Functor.map, toDataTupleD, List.headD]
      rw [ITree.bind_assoc, wpWith_bind_eq]
      have hmx := wp_guard_mut_exit_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
        mid mgid (.lit (.int x_new))
      ihave Hmx := hmx
      iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HP] Hmx
      iintro %_ Hmg'
      itree_steps
      dsimp only [toModelVal]
      iapply HP $$ Hmg'
    · iintro %P HP
      dsimp only [wrapBackClosure, ofDataTupleD, Functor.map, toDataTupleD]
      itree_steps
      iexact HP
    · iintro %P HP
      dsimp only [wrapBackClosure, ofDataTupleD, Functor.map, toDataTupleD]
      itree_steps
      iexact HP

private theorem wp_guardDrop_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
      mutexGuardCinvTok .int mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      (mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.lit .unit, [])) -∗
      wpWith MSpec M Φ_panic
        ((guardDropExternOf .int rfl name).toNested.fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro Hmg Htok Hlf HQ
  have heq : (guardDropExternOf .int rfl name).toNested.fSem
      [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
      ITree.bind (guardDropCore .int (mid, mgid))
        (fun _ => ITree.ret (.lit .unit, [])) := rfl
  rw [heq, wpWith_bind_eq]
  have h1 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int mid mgid n
  dsimp only [toSymbolicTy, toDataVal] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n) Hmg Htok Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %_ ⟨Hmod', Hlf'⟩
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod' Hlf'

private theorem wp_mutex3IntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      Q (.lit (.int n), []) -∗
      wpWith MSpec M Φ_panic
        ((mutex3IntoInnerExternOf .int name).toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  have heq : (mutex3IntoInnerExternOf .int name).toNested.fSem [.adt "Mutex" (.nat mid)] =
      ITree.bind (ITree.bind (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl
  rw [heq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_into_inner_unlocked_trigger (hlc := hlc) (GF := GF) hm
    (M := M) (Φ_panic := Φ_panic) .int mid (.lit (.int n))
  dsimp only [toSymbolicTy, eraseTyData] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n) Hmod Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z %hz
  have hdv : dataToEraseTy .int z = n := by
    have hz' : toDataValD (eraseTyData (toSymbolicTy .int)) z = .lit (.int n) := hz
    simp only [toSymbolicTy, eraseTyData, toDataValD] at hz'
    injection hz' with hl; injection hl
  rw [hdv, wpWith_ret]; imodintro
  rw [wpWith_ret]; imodintro
  iexact HQ

end ExternFSemWP

/-! ## Section 2: Entry Point 1 — `id_twice_opt_shr_int_adequate` (`Option<&'2 Int>`, returns `77`) -/

section OptShrInt

def idOptShrIntSafeDecl : SafeFunDecl :=
  substGFunDecl (θ_optShrInt 2) Decls.idGenDecl

def applyIdTwiceOptShrIntSafeDecl : SafeFunDecl :=
  substGFunDecl (θ_optShrInt 2) applyIdTwiceGenDecl

def mainIdTwiceOptShrIntDecl : LLBC.FunDecl :=
  let optTy : LLBC.Ty := .sum (.ref 2 .int) .unit
  let (x, px) := (Var.of "x" .int, Var.of "px" (.ref 2 .int))
  let (optIn, optOut) := (Var.of "opt_in" optTy, Var.of "opt_out" optTy)
  let (r, retVar) := (Var.of "r" (.ref 2 .int), Var.of "ret" .int)
  { name := "main_id_twice_opt_shr_int"
    regions := []
    params := []
    locals := [x.decl, px.decl, optIn.decl, optOut.decl, r.decl]
    retVar := retVar
    retTy := .int
    body := seq
      [ x.assign_to (i 77),
        px.assign_to (x.borrowed Shr),
        optIn.assign_to (Ergonomics.l px.moved .unit),
        call optOut "apply_id_twice" [optIn.moved],
        .matchSum optOut.toPlace
          (seq [r.assign_to (optOut.field Left).moved,
                retVar.assign_to r.deref.copied, .ret])
          (seq [retVar.assign_to (i 0), .ret]) ] }

def mainIdTwiceOptShrIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg
    [idOptShrIntSafeDecl, applyIdTwiceOptShrIntSafeDecl,
     SafeFunDecl.ofDecl mainIdTwiceOptShrIntDecl]

noncomputable def fSemIdOptShrInt : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) ([] : LLBCSharp.Prog) (fun _ => none)
    (θ_optShrInt 2) [] [] Decls.idGenDeriv Decls.idFinalHint

noncomputable def fSemApplyIdTwiceOptShrInt : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat applyIdTwiceReorgHint applyIdTwiceRelHint
    mainIdTwiceOptShrIntProg
    (fun nm => if nm == "id" then some fSemIdOptShrInt else none)
    (θ_optShrInt 2) [] [] applyIdTwiceGenDeriv applyIdTwiceFinalHint

def mainIdTwiceOptShrIntSem (fnEnv : FnEnv SpecE) : FnSem SpecE :=
  (synthesizeFunSemITree? noPol mainIdTwiceOptShrIntProg fnEnv
    (toSymbolicFunDecl mainIdTwiceOptShrIntDecl) 200).getD (fun _ => ITree.panic)

noncomputable def mainIdTwiceOptShrIntLP : LinkedProgNested SpecE :=
  mkThreeFunLP [] idOptShrIntSafeDecl applyIdTwiceOptShrIntSafeDecl
    (SafeFunDecl.ofDecl mainIdTwiceOptShrIntDecl)
    fSemIdOptShrInt fSemApplyIdTwiceOptShrInt
    (mainIdTwiceOptShrIntSem
      (mkThreeFunBaseFnEnv [] fSemIdOptShrInt fSemApplyIdTwiceOptShrInt))

private theorem idOptShrInt_hbc :
    BorrowChecksSafeNested mainIdTwiceOptShrIntLP.toSymbolicProg mainIdTwiceOptShrIntLP.fnEnv
      idOptShrIntSafeDecl.toSymbolicFunDecl fSemIdOptShrInt := by
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) (fun _ _ => none)
    mainIdTwiceOptShrIntLP.toSymbolicProg mainIdTwiceOptShrIntLP.fnEnv
    (θ_optShrInt 2) [] []
    (funDeclFlatSubstWF_of_bool validTySubst_id_optShrInt)
    Decls.idGenDeriv Decls.idFinalHint
    ⟨rfl, trivial, trivial⟩ ?_
  intro p hp hret
  dsimp only [Decls.idGenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some Decls.idFinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem applyIdTwiceOptShrInt_hbc :
    BorrowChecksSafeNested mainIdTwiceOptShrIntLP.toSymbolicProg mainIdTwiceOptShrIntLP.fnEnv
      applyIdTwiceOptShrIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceOptShrInt := by
  have hprog : mainIdTwiceOptShrIntLP.toSymbolicProg = mainIdTwiceOptShrIntProg := by
    simp [mainIdTwiceOptShrIntLP, mkThreeFunLP, LinkedProgNested.toSymbolicProg,
      mainIdTwiceOptShrIntProg]
  have hbc0 : BorrowChecksSafeNested mainIdTwiceOptShrIntProg
      (fun nm => if nm == "id" then some fSemIdOptShrInt else none)
      applyIdTwiceOptShrIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceOptShrInt := by
    refine borrowChecksSafeNested_of_genDeriv_flat_with
      applyIdTwiceReorgHint applyIdTwiceRelHint
      mainIdTwiceOptShrIntProg
      (fun nm => if nm == "id" then some fSemIdOptShrInt else none)
      (θ_optShrInt 2) [] []
      (funDeclFlatSubstWF_of_bool validTySubst_applyIdTwice_optShrInt)
      applyIdTwiceGenDeriv applyIdTwiceFinalHint
      (applyIdTwice_eval_valid mainIdTwiceOptShrIntProg (θ_optShrInt 2)) ?_
    intro p hp hret
    dsimp only [applyIdTwiceGenDeriv, GenDeriv.SOf] at hp
    rw [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
      GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
    erw [pickFinal_some applyIdTwiceFinalHint_exit]
    exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩
  rw [hprog]
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc0
  have hall : ∀ x ∈ applyIdTwiceOptShrIntSafeDecl.toSymbolicFunDecl.body.calledFuns,
      x = "id" := by decide
  rw [hall fn hmem]
  rfl

private theorem mainIdTwiceOptShrInt_hbc :
    BorrowChecksSafeNested mainIdTwiceOptShrIntLP.toSymbolicProg mainIdTwiceOptShrIntLP.fnEnv
      (SafeFunDecl.ofDecl mainIdTwiceOptShrIntDecl).toSymbolicFunDecl
      (mainIdTwiceOptShrIntSem
        (mkThreeFunBaseFnEnv [] fSemIdOptShrInt fSemApplyIdTwiceOptShrInt)) := by
  have hprog : mainIdTwiceOptShrIntLP.toSymbolicProg = mainIdTwiceOptShrIntProg := by
    simp [mainIdTwiceOptShrIntLP, mkThreeFunLP, LinkedProgNested.toSymbolicProg,
      mainIdTwiceOptShrIntProg]
  rw [hprog]
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_)
    (borrowChecksSafeNested_of_synthSome (prog := mainIdTwiceOptShrIntProg)
      (fnEnv := mkThreeFunBaseFnEnv [] fSemIdOptShrInt fSemApplyIdTwiceOptShrInt)
      (fd := toSymbolicFunDecl mainIdTwiceOptShrIntDecl) (fuel := 200) rfl)
  have hne : fn ≠ mainIdTwiceOptShrIntDecl.name := by
    have hall : ∀ x ∈ (toSymbolicFunDecl mainIdTwiceOptShrIntDecl).body.calledFuns,
        x = "apply_id_twice" := by decide
    rw [hall fn hmem]; decide
  exact mkThreeFunLP_fnEnv_eq_base rfl rfl hne

private theorem fSemIdOptShrInt_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (dv : LLBCSharp.DataVal)
    (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (dv, backs)) -∗
      wpWith MSpec ⊤ iprop(False) (fSemIdOptShrInt [dv]) Q := by
  iintro HQ
  unfold fSemIdOptShrInt synthGenFnSemFlat
  dsimp only [Decls.idGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton Decls.idFinalHint (θ_optShrInt 2) [] [] _ _
    Decls.idFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  iapply HQ

private theorem fSemApplyIdTwiceOptShrInt_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (dv : LLBCSharp.DataVal)
    (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (dv, backs)) -∗
      wpWith MSpec ⊤ iprop(False) (fSemApplyIdTwiceOptShrInt [dv]) Q := by
  iintro HQ
  unfold fSemApplyIdTwiceOptShrInt synthGenFnSemFlat
  dsimp only [applyIdTwiceGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton applyIdTwiceFinalHint (θ_optShrInt 2) [] [] _ _
    applyIdTwiceFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  mg_wp_step_later
  mg_wp_step_later
  step_wp_itree
  iapply HQ

theorem id_twice_opt_shr_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_opt_shr_int" [])
      (initPLProgRtState mainIdTwiceOptShrIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) := by
  refine adequate_of_threeFunLP_wp [] idOptShrIntSafeDecl applyIdTwiceOptShrIntSafeDecl
    mainIdTwiceOptShrIntDecl 77 fSemIdOptShrInt fSemApplyIdTwiceOptShrInt
    (mainIdTwiceOptShrIntSem
      (mkThreeFunBaseFnEnv [] fSemIdOptShrInt fSemApplyIdTwiceOptShrInt))
    (by dsimp only [mkThreeFunLP, LinkedProgNested.allSigs]; decide)
    (fun _ h => nomatch h)
    (fun fd hfd => by
      simp only [mkThreeFunLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl <;> decide)
    (by dsimp only [mkThreeFunLP, LinkedProgNested.findSig?, LinkedProgNested.allSigs]; decide)
    rfl rfl rfl rfl
    (by rw [mkThreeFunLP_fnEnv_eq_base rfl rfl (by decide)]; rfl)
    (mkThreeFunLP_fnEnv_main rfl (by decide) (by decide))
    idOptShrInt_hbc applyIdTwiceOptShrInt_hbc mainIdTwiceOptShrInt_hbc
    (fun {_} _ hef => nomatch hef)
    (fun {_} γt => ?_)
  letI : MutexGuardGpreS MgCellS :=
    (Classical.choice (⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩ :
      Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS))).1
  letI : CellGpreS MgCellS :=
    (Classical.choice (⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩ :
      Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS))).2
  letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS mainIdTwiceOptShrIntLP
  istart
  unfold LeanDev.ITree.Iris.wp mainIdTwiceOptShrIntSem
  conv => arg 2; arg 4; congr; · whnf
  step_wp_itree
  mg_wp_step_later
  mg_wp_step_later
  mg_wp_step_later
  step_wp_itree

end OptShrInt

/-! ## Section 3: Entry Point 2 — `id_twice_cell_adequate` (`Cell<Int>`, returns `99`) -/

section CellInt

def applyIdTwiceCellIntSafeDecl : SafeFunDecl :=
  substGFunDecl Decls.θ_cellInt applyIdTwiceGenDecl

def mainIdTwiceCellDecl : LLBC.FunDecl :=
  let cellTy : LLBC.Ty := .adt (cellSpec .int)
  let (c, c2) := (Var.of "c" cellTy, Var.of "c2" cellTy)
  let (rc, u1, retVar) := (Var.of "rc" (.ref 0 cellTy), Var.of "u1" .unit, Var.of "ret" .int)
  { name := "main_id_twice_cell"
    regions := []
    params := []
    locals := [c.decl, c2.decl, rc.decl, u1.decl]
    retVar := retVar
    retTy := .int
    body := seq
      [ call c "cell_new" [i 10],
        call c2 "apply_id_twice" [c.moved],
        rc.assign_to (c2.borrowed Shr),
        call u1 "cell_set" [rc.moved, i 99],
        call retVar "cell_into_inner" [c2.moved],
        .ret ] }

def mainIdTwiceCellProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg
    [idCellIntSafeDecl, applyIdTwiceCellIntSafeDecl,
     SafeFunDecl.ofDecl mainIdTwiceCellDecl] ++
  cellExternFunsInt.map (·.toSymbolicStub)

noncomputable def fSemIdCell : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) ([] : LLBCSharp.Prog) (fun _ => none)
    Decls.θ_cellInt [] [] Decls.idGenDeriv Decls.idFinalHint

noncomputable def fSemApplyIdTwiceCell : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat applyIdTwiceReorgHint applyIdTwiceRelHint
    mainIdTwiceCellProg
    (fun nm => if nm == "id" then some fSemIdCell else none)
    Decls.θ_cellInt [] [] applyIdTwiceGenDeriv applyIdTwiceFinalHint

def mainIdTwiceCellSem (fnEnv : FnEnv SpecE) : FnSem SpecE :=
  (synthesizeFunSemITree? noPol mainIdTwiceCellProg fnEnv
    (toSymbolicFunDecl mainIdTwiceCellDecl) 200).getD (fun _ => ITree.panic)

noncomputable def mainIdTwiceCellLP : LinkedProgNested SpecE :=
  mkThreeFunLP cellExternFunsInt idCellIntSafeDecl applyIdTwiceCellIntSafeDecl
    (SafeFunDecl.ofDecl mainIdTwiceCellDecl)
    fSemIdCell fSemApplyIdTwiceCell
    (mainIdTwiceCellSem
      (mkThreeFunBaseFnEnv cellExternFunsInt fSemIdCell fSemApplyIdTwiceCell))

private theorem mainIdTwiceCellLP_nodup :
    (mainIdTwiceCellLP.allSigs.map (·.name)).Nodup := by
  dsimp only [mainIdTwiceCellLP, mkThreeFunLP, LinkedProgNested.allSigs, cellExternFunsInt]
  decide

private theorem idCell_hbc :
    BorrowChecksSafeNested mainIdTwiceCellLP.toSymbolicProg mainIdTwiceCellLP.fnEnv
      idCellIntSafeDecl.toSymbolicFunDecl fSemIdCell := by
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) (fun _ _ => none)
    mainIdTwiceCellLP.toSymbolicProg mainIdTwiceCellLP.fnEnv
    Decls.θ_cellInt [] []
    (funDeclFlatSubstWF_of_bool Decls.validTySubst_id_cellInt)
    Decls.idGenDeriv Decls.idFinalHint
    ⟨rfl, trivial, trivial⟩ ?_
  intro p hp hret
  dsimp only [Decls.idGenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some Decls.idFinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem applyIdTwiceCell_hbc :
    BorrowChecksSafeNested mainIdTwiceCellLP.toSymbolicProg mainIdTwiceCellLP.fnEnv
      applyIdTwiceCellIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceCell := by
  have hbc0 : BorrowChecksSafeNested mainIdTwiceCellProg
      (fun nm => if nm == "id" then some fSemIdCell else none)
      applyIdTwiceCellIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceCell := by
    refine borrowChecksSafeNested_of_genDeriv_flat_with
      applyIdTwiceReorgHint applyIdTwiceRelHint
      mainIdTwiceCellProg
      (fun nm => if nm == "id" then some fSemIdCell else none)
      Decls.θ_cellInt [] []
      (funDeclFlatSubstWF_of_bool validTySubst_applyIdTwice_cellInt)
      applyIdTwiceGenDeriv applyIdTwiceFinalHint
      (applyIdTwice_eval_valid mainIdTwiceCellProg Decls.θ_cellInt) ?_
    intro p hp hret
    dsimp only [applyIdTwiceGenDeriv, GenDeriv.SOf] at hp
    rw [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
      GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
    erw [pickFinal_some applyIdTwiceFinalHint_exit]
    exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc0
  have hall : ∀ x ∈ applyIdTwiceCellIntSafeDecl.toSymbolicFunDecl.body.calledFuns,
      x = "id" := by decide
  rw [hall fn hmem]
  dsimp only [mainIdTwiceCellLP]
  rw [mkThreeFunLP_fnEnv_eq_base (externs := cellExternFunsInt) rfl rfl (by decide)]
  rfl

private theorem mainIdTwiceCell_hbc :
    BorrowChecksSafeNested mainIdTwiceCellLP.toSymbolicProg mainIdTwiceCellLP.fnEnv
      (SafeFunDecl.ofDecl mainIdTwiceCellDecl).toSymbolicFunDecl
      (mainIdTwiceCellSem
        (mkThreeFunBaseFnEnv cellExternFunsInt fSemIdCell fSemApplyIdTwiceCell)) := by
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_)
    (borrowChecksSafeNested_of_synthSome (prog := mainIdTwiceCellProg)
      (fnEnv := mkThreeFunBaseFnEnv cellExternFunsInt fSemIdCell fSemApplyIdTwiceCell)
      (fd := toSymbolicFunDecl mainIdTwiceCellDecl) (fuel := 200) rfl)
  have hne : fn ≠ mainIdTwiceCellDecl.name := by
    have hall : ∀ x ∈ (toSymbolicFunDecl mainIdTwiceCellDecl).body.calledFuns,
        x = "cell_new" ∨ x = "apply_id_twice" ∨ x = "cell_set" ∨ x = "cell_into_inner" := by
      decide
    rcases hall fn hmem with rfl | rfl | rfl | rfl <;> decide
  exact mkThreeFunLP_fnEnv_eq_base rfl rfl hne

private theorem fSemIdCell_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (cid : Nat)
    (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (.adt "Cell" (.nat cid), backs)) -∗
      wpWith MSpec ⊤ iprop(False) (fSemIdCell [.adt "Cell" (.nat cid)]) Q := by
  iintro HQ
  unfold fSemIdCell synthGenFnSemFlat
  dsimp only [Decls.idGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton Decls.idFinalHint Decls.θ_cellInt [] [] _ _
    Decls.idFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  iapply HQ

private theorem fSemApplyIdTwiceCell_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (cid : Nat)
    (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (.adt "Cell" (.nat cid), backs)) -∗
      wpWith MSpec ⊤ iprop(False) (fSemApplyIdTwiceCell [.adt "Cell" (.nat cid)]) Q := by
  iintro HQ
  unfold fSemApplyIdTwiceCell synthGenFnSemFlat
  dsimp only [applyIdTwiceGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton applyIdTwiceFinalHint Decls.θ_cellInt [] [] _ _
    applyIdTwiceFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  mg_wp_step_later
  mg_wp_step_later
  step_wp_itree
  iapply HQ

private theorem wp_main_id_twice_cell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainIdTwiceCellSem
          (mkThreeFunBaseFnEnv cellExternFunsInt fSemIdCell fSemApplyIdTwiceCell) [])
        (fun r => iprop(⌜r.1 = .lit (.int 99)⌝)) := by
  let hc := mgCellMagicSpecs_cellMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp mainIdTwiceCellSem
  conv => arg 2; arg 4; congr; · whnf
  step_wp_itree
  -- 1. `cell_new(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_cellNew_int_fSem hc 10 "cell_new")
  iintro %cid Hmod
  step_wp_itree
  -- 2. `apply_id_twice(move c)` (`apply_id_twice` → `id` → `id` = 3 `later` steps)
  mg_wp_step_later
  mg_wp_step_later
  mg_wp_step_later
  -- 3. `cell_set(move rc, 99)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_cellSet_int_fSem hc rfl cid 99 "cell_set") $$ Hmod
  iintro Hmod'
  step_wp_itree
  -- 4. `cell_into_inner(move c2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_cellIntoInner_int_fSem hc cid 99 "cell_into_inner") $$ Hmod'
  step_wp_itree

theorem id_twice_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_cell" [])
      (initPLProgRtState mainIdTwiceCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_threeFunLP_wp cellExternFunsInt idCellIntSafeDecl
    applyIdTwiceCellIntSafeDecl mainIdTwiceCellDecl 99
    fSemIdCell fSemApplyIdTwiceCell
    (mainIdTwiceCellSem
      (mkThreeFunBaseFnEnv cellExternFunsInt fSemIdCell fSemApplyIdTwiceCell))
    mainIdTwiceCellLP_nodup
    cellExternFunsInt_wf
    (fun fd hfd => by
      simp only [mkThreeFunLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl <;> decide)
    (by dsimp only [mkThreeFunLP, LinkedProgNested.findSig?, LinkedProgNested.allSigs,
          cellExternFunsInt]; decide)
    rfl rfl rfl
    (by rw [mkThreeFunLP_fnEnv_eq_base rfl rfl (by decide)]; rfl)
    (by rw [mkThreeFunLP_fnEnv_eq_base rfl rfl (by decide)]; rfl)
    (mkThreeFunLP_fnEnv_main (by decide) (by decide) (by decide))
    idCell_hbc applyIdTwiceCell_hbc mainIdTwiceCell_hbc
    (fun {_} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS mainIdTwiceCellLP
      exact cellExternFunsInt_sound (fun _ h => h) mainIdTwiceCellLP_nodup
        dynMgCell_hasCellAdtEnv mgCellMagicSpecs_hasCellMagicSpecs ef hef)
    (fun {_} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS mainIdTwiceCellLP
      exact wp_main_id_twice_cell γt)

end CellInt

/-! ## Section 4: Entry Point 3 — `id_twice_mutex_guard_adequate` (`MutexGuard<'2, Int>`, returns `65`) -/

section MutexGuardInt

private def mgIntExterns : List (ExternFunNested SpecE) :=
  mgExternFunsOf .int rfl

def applyIdTwiceMutexGuardIntSafeDecl : SafeFunDecl :=
  substGFunDecl (Decls.θ_mutexGuardInt 2) applyIdTwiceGenDecl

def mainIdTwiceMutexGuardDecl : LLBC.FunDecl :=
  let mutexTy : LLBC.Ty := .adt (mutexSpec .int)
  let guardTy : LLBC.Ty := .adt (mutexGuardSpec 2 .int)
  let (m, rm) := (Var.of "m" mutexTy, Var.of "rm" (.ref 2 mutexTy))
  let (g, g2, rg2) := (Var.of "g" guardTy, Var.of "g2" guardTy, Var.of "rg2" (.refMut 3 guardTy))
  let (p, ug, retVar) := (Var.of "p" (.refMut 3 .int), Var.of "ug" .unit, Var.of "ret" .int)
  { name := "main_id_twice_mutex_guard"
    regions := [2, 3]
    params := []
    locals := [m.decl, rm.decl, g.decl, g2.decl, rg2.decl, p.decl, ug.decl]
    retVar := retVar
    retTy := .int
    body := seq
      [ call m "mutex_new" [i 20],
        rm.assign_to (m.borrowed Shr),
        call g "mutex_lock" [rm.moved],
        call g2 "apply_id_twice" [g.moved],
        rg2.assign_to (g2.borrowed Mut),
        call p "guard_deref_mut" [rg2.moved],
        p.deref.assign_to (p.deref.copied.add (i 45)),
        call ug "guard_drop" [g2.moved],
        call retVar "mutex_into_inner" [m.moved],
        .ret ] }

def mainIdTwiceMutexGuardProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg
    [idMutexGuardIntSafeDecl, applyIdTwiceMutexGuardIntSafeDecl,
     SafeFunDecl.ofDecl mainIdTwiceMutexGuardDecl] ++
  mgIntExterns.map (·.toSymbolicStub)

noncomputable def fSemIdMutexGuard : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) ([] : LLBCSharp.Prog) (fun _ => none)
    (Decls.θ_mutexGuardInt 2) [] [] Decls.idGenDeriv Decls.idFinalHint

noncomputable def fSemApplyIdTwiceMutexGuard : LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat applyIdTwiceReorgHint applyIdTwiceRelHint
    mainIdTwiceMutexGuardProg
    (fun nm => if nm == "id" then some fSemIdMutexGuard else none)
    (Decls.θ_mutexGuardInt 2) [] [] applyIdTwiceGenDeriv applyIdTwiceFinalHint

def mainIdTwiceMutexGuardSem (fnEnv : FnEnv SpecE) : FnSem SpecE :=
  (synthesizeFunSemITree? noPol mainIdTwiceMutexGuardProg fnEnv
    (toSymbolicFunDecl mainIdTwiceMutexGuardDecl) 200).getD (fun _ => ITree.panic)

noncomputable def mainIdTwiceMutexGuardLP : LinkedProgNested SpecE :=
  mkThreeFunLP mgIntExterns idMutexGuardIntSafeDecl applyIdTwiceMutexGuardIntSafeDecl
    (SafeFunDecl.ofDecl mainIdTwiceMutexGuardDecl)
    fSemIdMutexGuard fSemApplyIdTwiceMutexGuard
    (mainIdTwiceMutexGuardSem
      (mkThreeFunBaseFnEnv mgIntExterns fSemIdMutexGuard fSemApplyIdTwiceMutexGuard))

private theorem mainIdTwiceMutexGuardLP_nodup :
    (mainIdTwiceMutexGuardLP.allSigs.map (·.name)).Nodup := by
  dsimp only [mainIdTwiceMutexGuardLP, mkThreeFunLP, LinkedProgNested.allSigs,
    mgIntExterns, mgExternFunsOf]
  decide

private theorem idMutexGuard_hbc :
    BorrowChecksSafeNested mainIdTwiceMutexGuardLP.toSymbolicProg mainIdTwiceMutexGuardLP.fnEnv
      idMutexGuardIntSafeDecl.toSymbolicFunDecl fSemIdMutexGuard := by
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (fun _ _ => none) (fun _ _ => none)
    mainIdTwiceMutexGuardLP.toSymbolicProg mainIdTwiceMutexGuardLP.fnEnv
    (Decls.θ_mutexGuardInt 2) [] []
    (funDeclFlatSubstWF_of_bool Decls.validTySubst_id_mutexGuardInt)
    Decls.idGenDeriv Decls.idFinalHint
    ⟨rfl, trivial, trivial⟩ ?_
  intro p hp hret
  dsimp only [Decls.idGenDeriv, GenDeriv.SOf] at hp
  rw [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
  erw [pickFinal_some Decls.idFinalHint_exit]
  exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem applyIdTwiceMutexGuard_hbc :
    BorrowChecksSafeNested mainIdTwiceMutexGuardLP.toSymbolicProg mainIdTwiceMutexGuardLP.fnEnv
      applyIdTwiceMutexGuardIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceMutexGuard := by
  have hbc0 : BorrowChecksSafeNested mainIdTwiceMutexGuardProg
      (fun nm => if nm == "id" then some fSemIdMutexGuard else none)
      applyIdTwiceMutexGuardIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceMutexGuard := by
    refine borrowChecksSafeNested_of_genDeriv_flat_with
      applyIdTwiceReorgHint applyIdTwiceRelHint
      mainIdTwiceMutexGuardProg
      (fun nm => if nm == "id" then some fSemIdMutexGuard else none)
      (Decls.θ_mutexGuardInt 2) [] []
      (funDeclFlatSubstWF_of_bool validTySubst_applyIdTwice_mutexGuardInt)
      applyIdTwiceGenDeriv applyIdTwiceFinalHint
      (applyIdTwice_eval_valid mainIdTwiceMutexGuardProg (Decls.θ_mutexGuardInt 2)) ?_
    intro p hp hret
    dsimp only [applyIdTwiceGenDeriv, GenDeriv.SOf] at hp
    rw [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet, GenDeriv.hexitOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
      GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.absIdsOf]
    erw [pickFinal_some applyIdTwiceFinalHint_exit]
    exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc0
  have hall : ∀ x ∈ applyIdTwiceMutexGuardIntSafeDecl.toSymbolicFunDecl.body.calledFuns,
      x = "id" := by decide
  rw [hall fn hmem]
  dsimp only [mainIdTwiceMutexGuardLP]
  rw [mkThreeFunLP_fnEnv_eq_base (externs := mgIntExterns) rfl rfl (by decide)]
  rfl

private theorem mainIdTwiceMutexGuard_hbc :
    BorrowChecksSafeNested mainIdTwiceMutexGuardLP.toSymbolicProg mainIdTwiceMutexGuardLP.fnEnv
      (SafeFunDecl.ofDecl mainIdTwiceMutexGuardDecl).toSymbolicFunDecl
      (mainIdTwiceMutexGuardSem
        (mkThreeFunBaseFnEnv mgIntExterns fSemIdMutexGuard fSemApplyIdTwiceMutexGuard)) := by
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_)
    (borrowChecksSafeNested_of_synthSome (prog := mainIdTwiceMutexGuardProg)
      (fnEnv := mkThreeFunBaseFnEnv mgIntExterns fSemIdMutexGuard fSemApplyIdTwiceMutexGuard)
      (fd := toSymbolicFunDecl mainIdTwiceMutexGuardDecl) (fuel := 200) rfl)
  have hne : fn ≠ mainIdTwiceMutexGuardDecl.name := by
    have hall : ∀ x ∈ (toSymbolicFunDecl mainIdTwiceMutexGuardDecl).body.calledFuns,
        x = "mutex_new" ∨ x = "mutex_lock" ∨ x = "apply_id_twice" ∨
        x = "guard_deref_mut" ∨ x = "guard_drop" ∨ x = "mutex_into_inner" := by decide
    rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact mkThreeFunLP_fnEnv_eq_base rfl rfl hne

private theorem fSemIdMutexGuard_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (mid mgid : Nat)
    (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), backs)) -∗
      wpWith MSpec ⊤ iprop(False)
        (fSemIdMutexGuard [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro HQ
  unfold fSemIdMutexGuard synthGenFnSemFlat
  dsimp only [Decls.idGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton Decls.idFinalHint (Decls.θ_mutexGuardInt 2) [] [] _ _
    Decls.idFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  iapply HQ

private theorem fSemApplyIdTwiceMutexGuard_wp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE) (mid mgid : Nat)
    (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ backs, Q (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), backs)) -∗
      wpWith MSpec ⊤ iprop(False)
        (fSemApplyIdTwiceMutexGuard [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro HQ
  unfold fSemApplyIdTwiceMutexGuard synthGenFnSemFlat
  dsimp only [applyIdTwiceGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf,
    GenDeriv.M_extOf, GenDeriv.hinitOf, GenDeriv.hexitOf, GenDeriv.hevalOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf]
  erw [synthExitContsFlat_singleton applyIdTwiceFinalHint (Decls.θ_mutexGuardInt 2) [] [] _ _
    applyIdTwiceFinalHint_exit]
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree,
    finalSymRelOf, synthStateRelGenITree]
  step_wp_itree
  mg_wp_step_later
  mg_wp_step_later
  step_wp_itree
  iapply HQ

private theorem wp_main_id_twice_mutex_guard {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainIdTwiceMutexGuardSem
          (mkThreeFunBaseFnEnv mgIntExterns fSemIdMutexGuard fSemApplyIdTwiceMutexGuard) [])
        (fun r => iprop(⌜r.1 = .lit (.int 65)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp mainIdTwiceMutexGuardSem
  conv => arg 2; arg 4; congr; · whnf
  step_wp_itree
  -- 1. `mutex_new(20)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 20 "mutex_new")
  iintro %mid Hmod Hlf
  step_wp_itree
  -- 2. `mutex_lock(move rm)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3Lock_int_fSem hm mid 20 "mutex_lock") $$ Hmod Hlf
  iintro %mgid Hmg Htok Hlf'
  step_wp_itree
  -- 3. `apply_id_twice(move g)` (`apply_id_twice` → `id` → `id` = 3 `later` steps)
  mg_wp_step_later
  mg_wp_step_later
  mg_wp_step_later
  -- 4. `guard_deref_mut(move rg2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDerefMut_int_fSem hm mid mgid 20) $$ Hmg
  iintro %x_cur %b_main %b_pipe %b_zero %hx Hb_main Hb_pipe Hb_zero
  subst hx
  step_wp_itree
  -- 4b. `*p := *p + 45` (`20 + 45 = 65`), end borrow via `b_main(65)`
  mg_wp_bind
  rw [show (20 : Int) + 45 = 65 by decide]
  ispecialize Hb_main $$ %65
  iapply Hb_main
  iintro Hmg'
  step_wp_itree
  -- 5. `guard_drop(move g2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDrop_int_fSem hm mid mgid 65 "guard_drop") $$ Hmg' Htok Hlf'
  iintro Hmod' Hlf''
  step_wp_itree
  -- 5b. `b_pipe([])`
  mg_wp_bind
  iapply Hb_pipe
  step_wp_itree
  -- 5c. `b_zero([])`
  mg_wp_bind
  iapply Hb_zero
  step_wp_itree
  -- 6. `mutex_into_inner(move m)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid 65 "mutex_into_inner") $$ Hmod' Hlf''
  step_wp_itree

theorem id_twice_mutex_guard_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_mutex_guard" [])
      (initPLProgRtState mainIdTwiceMutexGuardLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 65)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_threeFunLP_wp mgIntExterns idMutexGuardIntSafeDecl
    applyIdTwiceMutexGuardIntSafeDecl mainIdTwiceMutexGuardDecl 65
    fSemIdMutexGuard fSemApplyIdTwiceMutexGuard
    (mainIdTwiceMutexGuardSem
      (mkThreeFunBaseFnEnv mgIntExterns fSemIdMutexGuard fSemApplyIdTwiceMutexGuard))
    mainIdTwiceMutexGuardLP_nodup
    (mgExternFunsOf_wf .int rfl (by decide))
    (fun fd hfd => by
      simp only [mkThreeFunLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl <;> decide)
    (by dsimp only [mkThreeFunLP, LinkedProgNested.findSig?, LinkedProgNested.allSigs,
          mgIntExterns, mgExternFunsOf]; decide)
    rfl rfl rfl
    (by rw [mkThreeFunLP_fnEnv_eq_base rfl rfl (by decide)]; rfl)
    (by rw [mkThreeFunLP_fnEnv_eq_base rfl rfl (by decide)]; rfl)
    (mkThreeFunLP_fnEnv_main (by decide) (by decide) (by decide))
    idMutexGuard_hbc applyIdTwiceMutexGuard_hbc mainIdTwiceMutexGuard_hbc
    (fun {_} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS mainIdTwiceMutexGuardLP
      exact mgExternFunsOf_sound .int rfl rfl rfl rfl (fun _ => rfl)
        (fun _ h => h) mainIdTwiceMutexGuardLP_nodup dynMgCell_hasMutexGuardAdtEnv
        mgCellMagicSpecs_hasMutexGuardMagicSpecs ef hef)
    (fun {_} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS mainIdTwiceMutexGuardLP
      exact wp_main_id_twice_mutex_guard γt)

end MutexGuardInt

end LeanDev.LLBC.GenericSafeCompose
