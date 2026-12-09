import LeanDev.LLBCSharp.Generic.SubstTop
import LeanDev.LLBCSharp.Generic.PolyShowcaseGenDerivs
import LeanDev.Examples.GenericSafeExterns
import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.EvalStmt
import LeanDev.Examples.Utils.ReorgAndStateRel
import LeanDev.Examples.NormITreeLhs
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.UnsafeAutomation
import LeanDev.ITree.Iris.Tactics

/-!
# Closed End-to-End `PL.Iris` Adequacy for Polymorphism Showcases (`Examples/GenericSafePolyShowcase.lean`)

Lowers the three single-pass generic `GenDeriv`s from `Generic/PolyShowcaseGenDerivs.lean`
(`dupCopyGenDeriv`, `dupShrGenDeriv`, `pairSwapGenDeriv`) via
`SubstTop.borrowChecksSafeNested_of_genDeriv_flat_with` (**with zero monomorphic re-borrow-checking
of the generic callees**) and proves 6 closed, unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` theorems:
1. `dup_copy_int_adequate` (`"main_dup_copy_int"`, returns `42`): `dup_copy<Int>(21) -> (21, 21)`.
2. `dup_copy_pair_adequate` (`"main_dup_copy_pair"`, returns `64`):
   `dup_copy<(Int, Bool)>((32, true)) -> ((32, true), (32, true))`.
3. `dup_shr_int_adequate` (`"main_dup_shr_int"`, returns `42`):
   `dup_shr<'0, Int>(&x)` (`x = 21`) with safe `use_shr_pair` summing `*a + *b`.
4. `dup_shr_cell_adequate` (`"main_dup_shr_cell"`, returns `42`):
   `dup_shr<'0, Cell<Int>>(&c)` (`c = cell_new(10)`) mutating through the first generic shared
   copy `a` (`cell_set(a, 42)`) and reading through the second generic shared copy `b` (`cell_get(b)`),
   showcasing `&Cell<Int> : Copy` even though `Cell<Int> : !Copy` was rejected by
   `not_validTySubst_dupCopy_cellInt`.
5. `pair_swap_int_cell_adequate` (`"main_pair_swap_int_cell"`, returns `52`):
   `pair_swap<Int, Cell<Int>>((10, cell_new(20))) -> (Cell<Int>, Int)`.
6. `pair_swap_opt_shr2_adequate` (`"main_pair_swap_opt_shr2"`, returns `73`):
   `pair_swap<Option<&'2 Int>, Option<&'3 Int>>((Some(&x), Some(&y))) -> (Option<&'3 Int>, Option<&'2 Int>)`
   across two independent shared-borrow lifetimes `'2` and `'3`.
-/

namespace LeanDev.LLBC.GenericSafePolyShowcase

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBCSharp.Generic.PolyShowcase
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.GenericSafeExterns
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 0: Shared Lowering, Caller Borrow-Check, & `Cell<Int>` WP Helpers -/

local macro "step_wp_itree" : tactic =>
  `(tactic|
    ((first
       | (conv => arg 2; arg 3; norm_itree_lhs)
       | (conv => arg 2; arg 4; norm_itree_lhs)
       | (conv => arg 1; arg 4; norm_itree_lhs)
       | (conv => arg 1; arg 3; norm_itree_lhs));
     try wp_pures))

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) :=
  fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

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

private def stateRelValidSimpleBool (tps : List TyParamDecl) (θ : TySubst) :
    {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → Bool
  | _, _, .refl _ => true
  | _, _, .trans a b => stateRelValidSimpleBool tps θ a && stateRelValidSimpleBool tps θ b
  | _, _, .toSymbolic .. | _, _, .moveValue .. | _, _, .substSymBAt ..
  | _, _, .reborrowMutBorrow .. | _, _, .absPerm .. | _, _, .absClearValue ..
  | _, _, .absTaintNoPureShr .. => true
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | Ω_l, _, .absPermProjs (A := A) .. =>
    match (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A.absId with
    | none => true
    | some A_c => decide (A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup)
  | _, _, _ => false

private theorem stateRelValidSimpleBool_sound (tps : List TyParamDecl)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω_l Ω_r : GState} (r : StateRelGen tps Ω_l Ω_r),
      stateRelValidSimpleBool tps θ r = true →
      r.validForConcrete false (fun _ => 0) tps fnRegs θ
  | _, _, .refl _, _ | _, _, .toSymbolic .., _ | _, _, .moveValue .., _
  | _, _, .absPerm .., _ | _, _, .absClearValue .., _ | _, _, .absTaintNoPureShr .., _ => trivial
  | _, _, .substSymBAt .., _ | _, _, .reborrowMutBorrow .., _ => fun hf => by cases hf
  | _, _, .trans a b, h => by
    simp only [stateRelValidSimpleBool, Bool.and_eq_true] at h
    exact ⟨stateRelValidSimpleBool_sound tps fnRegs θ a h.1,
      stateRelValidSimpleBool_sound tps fnRegs θ b h.2⟩
  | _, _, .toAbs .., h => by
    simp only [stateRelValidSimpleBool, List.isEmpty_iff] at h
    subst h
    exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm),
      (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | _, _, .absPermProjs .., h => by
    intro A_c hA_c
    dsimp only [stateRelValidSimpleBool] at h
    rw [hA_c] at h
    simpa [decide_eq_true_eq] using h
  | _, _, .toAbsSymB .., h | _, _, .substLoan .., h | _, _, .mergeAbs .., h
  | _, _, .mergeAbsWaits .., h | _, _, .mergeParentChildWaits .., h => by
    simp [stateRelValidSimpleBool] at h

private theorem stateRel_validForConcrete_cast {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁)
    (hr : r.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (stateRel_cast h r).validForConcrete false (fun _ => 0) tps fnRegs θ := by
  subst h; exact hr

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

private theorem pickReorgBranch_valid_of_find_some {tps : List TyParamDecl}
    {θ : TySubst} {reorgHint : ReorgHint tps}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {res : Σ' j : { j : Nat // j < S.length },
      PLift (p.1 = (S[j.1]'j.2).1) × ReorgGen tps p.2 (S[j.1]'j.2).2}
    (hfind : findReorgIdx? reorgHint p S = some res)
    (hex : ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (hv : res.2.2.noSplitPending ∧ res.2.2.shrReleasesOk tps θ) :
    let w := pickReorgBranch reorgHint hex
    w.2.2.noSplitPending ∧ w.2.2.shrReleasesOk tps θ :=
  (pickReorgBranch_of_find_some hfind hex).symm ▸ hv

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

private theorem pickReorgBack_valid_of_find_some {tps : List TyParamDecl}
    {θ : TySubst} {reorgHint : ReorgHint tps}
    {q : LLBCSharp.Outcome × GState} {S₀ : List (LLBCSharp.Outcome × GState)}
    {res : Σ' p : LLBCSharp.Outcome × GState,
      PLift (p.1 = q.1) × ReorgGen tps p.2 q.2}
    (hfind : findReorgBack? reorgHint q S₀ = some res)
    (hex : ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (hv : res.2.2.noSplitPending ∧ res.2.2.shrReleasesOk tps θ) :
    let w := pickReorgBack reorgHint hex
    w.2.2.2.noSplitPending ∧ w.2.2.2.shrReleasesOk tps θ := by
  rcases res with ⟨p₀, heq₀, rg₀⟩
  have hpr : pickReorgBack reorgHint hex = ⟨p₀, ⟨findReorgBack?_mem hfind⟩, heq₀, rg₀⟩ := by
    dsimp only [pickReorgBack]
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

private theorem list_find?_eq_none_of_not_mem_map {α : Type _} {xs : List α} {f : α → String}
    {nm : String} (hnot : nm ∉ xs.map f) :
    xs.find? (fun x => f x == nm) = none := by
  rw [List.find?_eq_none]
  intro x hx heq
  exact hnot (List.mem_map.mpr ⟨x, hx, by simpa using heq⟩)

private theorem foldr_insert_get?_prop (f : GVal → LLBCSharp.Val)
    (P : LLBCSharp.Val → Prop) (env : List (LLBCSharp.Ident × GVal))
    (h : ∀ p ∈ env, P (f p.2)) :
    ∀ (id : LLBCSharp.Ident) (v : LLBCSharp.Val),
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (env.foldr (fun (kv : LLBCSharp.Ident × GVal) m =>
          Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m kv.1 (f kv.2))
          (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))) id = some v →
      P v := by
  induction env with
  | nil =>
    intro id v hv
    rw [List.foldr_nil] at hv
    erw [Iris.Std.LawfulPartialMap.get?_empty (M := LLBCSharp.StateF)] at hv
    cases hv
  | cons hd tl ih =>
    intro id v hv
    rw [List.foldr_cons] at hv
    erw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)] at hv
    split at hv
    · injection hv with heq; rw [← heq]
      exact h hd List.mem_cons_self
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) id v hv

private theorem substGStateWith_get?_containsLoanShr_false (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (ℓ : LLBC.Loan)
    (h : ∀ p ∈ Ω.env, (substGValWith false (fun _ => 0) θ p.2).containsLoanShr ℓ = false) :
    ∀ id v, (substGStateWith false (fun _ => 0) tps θ Ω).get? id = some v →
      v.containsLoanShr ℓ = false :=
  fun id v hv =>
    foldr_insert_get?_prop (substGValWith false (fun _ => 0) θ)
      (fun val => val.containsLoanShr ℓ = false) Ω.env h id v hv

private theorem wp_cellNew_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ cid : Nat, cellModel cid (.lit (.int n)) -∗ Q (.adt "Cell" (.nat cid), [])) -∗
      ITree.Iris.wp MSpec M
        ((cellNewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  dsimp only [ITree.Iris.wp]
  have heq : (cellNewExternOf .int name).toNested.fSem [.lit (.int n)] =
      ITree.bind (SpecE.call "cell" "new" [.lit (.int n)]
        (.data (.adt "Cell" .nat)) (some (1, .bot .int)))
        (fun cid => ITree.ret (.adt "Cell" (.nat cid), [])) := rfl
  rw [heq, wpWith_bind_eq]
  have h1 := wp_cell_new_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False)) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %cid Hmod
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod

private theorem wp_cellIntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      Q (.lit (.int n), []) -∗
      ITree.Iris.wp MSpec M
        ((cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  dsimp only [ITree.Iris.wp]
  have heq : (cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "into_inner" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl
  rw [heq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_cell_into_inner_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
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

private theorem wp_cellSet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) {hv_old : LLBCSharp.DataVal} (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid hv_old -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.lit .unit, [])) -∗
      ITree.Iris.wp MSpec M
        ((cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)]) Q := by
  iintro Hmod HQ
  dsimp only [ITree.Iris.wp]
  have heq : (cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)] =
      ITree.bind (SpecE.call "cell" "set" [.adt "Cell" (.nat cid), .lit (.int n)]
        (.data .unit) (some (1, .bot .int)))
        (fun _ => ITree.ret (.lit .unit, [])) := rfl
  rw [heq, wpWith_bind_eq]
  have h1 := wp_cell_set_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
    .int cid (hv_old := hv_old) n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %_ Hmod'
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod'

private theorem wp_cellGet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.lit (.int n), [])) -∗
      ITree.Iris.wp MSpec M
        ((cellGetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  dsimp only [ITree.Iris.wp]
  have heq : (cellGetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "get" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl
  rw [heq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_cell_get_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
    .int .int cid n
  dsimp only [toSymbolicTy, eraseTyData, toDataVal, fromDataValD] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z ⟨%hz, Hmod'⟩
  rw [hz]
  simp only [dataToEraseTy, ofDataValD, Option.getD]
  rw [wpWith_ret]; imodintro
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod'

private def pure2LinkedProg (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee f_sem_main : FnSem EmptyE) : LinkedProgNested EmptyE :=
  { externFuns := []
    safeFuns := [callee, SafeFunDecl.ofDecl mainFd]
    safeFnEnv := fun nm =>
      if nm == callee.decl.name then some f_sem_callee
      else if nm == mainFd.name then some f_sem_main
      else none }

private theorem pure2_adequate_of_wp
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE)
    (mainSem : FnEnv EmptyE → FnSem EmptyE)
    (n : Int)
    (hcallee_wf : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hne : callee.decl.name ≠ mainFd.name)
    (hcalled : (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns = [callee.decl.name])
    (hbc_callee :
      let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
      let lp := pure2LinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main :
      let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
      BorrowChecksSafeNested
        (pure2LinkedProg callee mainFd f_sem_callee (mainSem baseEnv)).toSymbolicProg
        baseEnv (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl (mainSem baseEnv))
    (hparams : mainFd.sig.params = [] := by rfl)
    (hnb : (toSymbolicTy mainFd.sig.retTy).hasBorrows = false := by rfl)
    (hout : mainFd.sig.outlives = [] := by rfl)
    (hwp : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        ITree.Iris.wp MagicSpecs.empty ⊤
          (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none) [])
          (fun r => iprop(⌜r.1 = .lit (.int n)⌝))) :
    let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
    let lp := pure2LinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hnd : (lp.allSigs.map (·.name)).Nodup := by
    simp [lp, pure2LinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne]
  have hwf_safe : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
    intro fd hfd
    simp only [lp, pure2LinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl <;> assumption
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, pure2LinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, pure2LinkedProg, LinkedProgNested.fnEnv], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, pure2LinkedProg, LinkedProgNested.fnEnv, hne.symm], ?_⟩
      refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc_main
      rw [hcalled] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [lp, pure2LinkedProg, LinkedProgNested.fnEnv, baseEnv]
  have hsafe : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) :=
    fun [_] => safeFnBodySoundNestedProp_of_stage1b _ (fun _ h => nomatch h) hwf_safe hbc
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS) (lp := lp)
    hnd (fun _ h => nomatch h) hbc (.int n)
    (sig := mainFd.sig)
    (by simp [lp, LinkedProgNested.findSig?, pure2LinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, pure2LinkedProg, LinkedProgNested.fnEnv, hne.symm])
    (fun [_] _ => ?_) hout
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact ⟨hsafe, fun _ h => nomatch h⟩
  · exact @hwp _

/-! ## Section 1: `dup_copy_int_adequate` (`dup_copy<Int>(21) -> (21, 21)`, returns `42`) -/

def dupCopyIntSafeDecl : SafeFunDecl := substGFunDecl θ_int dupCopyGenDecl

noncomputable def fSemDupCopyInt : FnSem EmptyE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
    [] (fun _ => none) θ_int [] [] dupCopyGenDeriv dupCopyFinalHint

def mainDupCopyIntDecl : LLBC.FunDecl :=
  let p := Var.of "p" (.pair .int .int)
  let (v0, v1) := (Var.of "v0" .int, Var.of "v1" .int)
  let (c0, c1) := (Var.of "c0" .bool, Var.of "c1" .bool)
  let ret := Var.of "ret" .int
  { name := "main_dup_copy_int"
    regions := []
    params := []
    locals := [p.decl, v0.decl, v1.decl, c0.decl, c1.decl]
    retVar := ret
    retTy := .int
    body := seq [
      call p "dup_copy" [i 21],
      v0.assign_to (p.toPlace.proj .fst).copied,
      v1.assign_to (p.toPlace.proj .snd).copied,
      c0.assign_to (v0.copied.eq (i 21)),
      assert_ c0.copied,
      c1.assign_to (v1.copied.eq (i 21)),
      assert_ c1.copied,
      ret.assign_to (v0.copied.add v1.copied),
      .ret
    ] }

def mainDupCopyIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [dupCopyIntSafeDecl, SafeFunDecl.ofDecl mainDupCopyIntDecl]

def mainDupCopyIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainDupCopyIntProg fnEnv
    (toSymbolicFunDecl mainDupCopyIntDecl) 250).get rfl

noncomputable def dupCopyIntLP : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "dup_copy" then some fSemDupCopyInt else none
  pure2LinkedProg dupCopyIntSafeDecl mainDupCopyIntDecl fSemDupCopyInt (mainDupCopyIntSem baseEnv)

private theorem dupCopy_borrowChecksSafeNested {E : Effect}
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv E) (θ : TySubst)
    (hval : ValidTySubst dupCopyGenDecl.tyParams dupCopyGenDecl.regions θ)
    (hwf_b : funDeclFlatSubstWFBool dupCopyGenDecl θ = true) :
    BorrowChecksSafeNested prog fnEnv
      (substGFunDecl θ dupCopyGenDecl [] []).toSymbolicFunDecl
      (synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
        prog fnEnv θ [] [] dupCopyGenDeriv dupCopyFinalHint) := by
  refine borrowChecksSafeNested_of_genDeriv_flat_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv θ [] [] (funDeclFlatSubstWF_of_bool hval hwf_b)
    dupCopyGenDeriv dupCopyFinalHint ?_ ?_
  · dsimp only [dupCopyGenDeriv, GenDeriv.hevalOf, dupCopy_eval,
      symEvalStmtGen_valid, symEvalContGen_valid]
    exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  · intro p hp hret
    dsimp only [dupCopyGenDeriv, GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf,
      GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
      GenDeriv.Ω₀Of] at hp ⊢
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet]
    erw [pickFinal_some dupCopyFinalHint_exit]
    refine ⟨rfl, ?_⟩
    dsimp only [finalSymRelOf, dupCopyFinal, dupCopy_rel_final]
    exact ⟨stateRelValidSimpleBool_sound _ _ _ _ rfl,
      trivial, stateRelValidSimpleBool_sound _ _ _ _ rfl,
      stateRel_validForConcrete_cast _ _ trivial⟩

private theorem dupCopyInt_hbc :
    BorrowChecksSafeNested dupCopyIntLP.toSymbolicProg dupCopyIntLP.fnEnv
      dupCopyIntSafeDecl.toSymbolicFunDecl fSemDupCopyInt := by
  have h0 := dupCopy_borrowChecksSafeNested (E := EmptyE) dupCopyIntLP.toSymbolicProg
    (fun _ => none) θ_int validTySubst_dupCopy_int (by decide)
  have hsem : synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
      dupCopyIntLP.toSymbolicProg (fun _ => (none : Option (FnSem EmptyE))) θ_int [] []
      dupCopyGenDeriv dupCopyFinalHint = fSemDupCopyInt := rfl
  rw [hsem] at h0
  exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
    (fun _ hmem => by cases hmem) h0

theorem dup_copy_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_copy_int" [])
      (initPLProgRtState dupCopyIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine pure2_adequate_of_wp dupCopyIntSafeDecl mainDupCopyIntDecl
    fSemDupCopyInt mainDupCopyIntSem 42
    (by decide) (by decide) (by decide) (by decide)
    dupCopyInt_hbc (borrowChecksSafeNested_of_synthSome rfl) (hwp := fun [_] => ?_)
  istart
  unfold mainDupCopyIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  dsimp only [ITree.Iris.wp]
  rw [wpWith_ret]; imodintro; ipureintro; decide

/-! ## Section 2: `dup_copy_pair_adequate` (`dup_copy<(Int, Bool)>((32, true))`, returns `64`) -/

def dupCopyPairSafeDecl : SafeFunDecl := substGFunDecl θ_pairIntBool dupCopyGenDecl

noncomputable def fSemDupCopyPair : FnSem EmptyE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
    [] (fun _ => none) θ_pairIntBool [] [] dupCopyGenDeriv dupCopyFinalHint

def mainDupCopyPairDecl : LLBC.FunDecl :=
  let ibTy : LLBC.Ty := .pair .int .bool
  let qTy : LLBC.Ty := .pair ibTy ibTy
  let arg := Var.of "arg" ibTy
  let q := Var.of "q" qTy
  let (b0, b1) := (Var.of "b0" .bool, Var.of "b1" .bool)
  let (n0, n1, ret) := (Var.of "n0" .int, Var.of "n1" .int, Var.of "ret" .int)
  { name := "main_dup_copy_pair"
    regions := []
    params := []
    locals := [arg.decl, q.decl, b0.decl, b1.decl, n0.decl, n1.decl]
    retVar := ret
    retTy := .int
    body := seq [
      arg.assign_to (.op (.pair (i 32) (Ergonomics.b true))),
      call q "dup_copy" [arg.moved],
      b0.assign_to ((q.toPlace.proj .fst).proj .snd).copied,
      b1.assign_to ((q.toPlace.proj .snd).proj .snd).copied,
      assert_ b0.copied,
      assert_ b1.copied,
      n0.assign_to ((q.toPlace.proj .fst).proj .fst).copied,
      n1.assign_to ((q.toPlace.proj .snd).proj .fst).copied,
      ret.assign_to (n0.copied.add n1.copied),
      .ret
    ] }

def mainDupCopyPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [dupCopyPairSafeDecl, SafeFunDecl.ofDecl mainDupCopyPairDecl]

def mainDupCopyPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainDupCopyPairProg fnEnv
    (toSymbolicFunDecl mainDupCopyPairDecl) 250).get rfl

noncomputable def dupCopyPairLP : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "dup_copy" then some fSemDupCopyPair else none
  pure2LinkedProg dupCopyPairSafeDecl mainDupCopyPairDecl fSemDupCopyPair (mainDupCopyPairSem baseEnv)

private theorem dupCopyPair_hbc :
    BorrowChecksSafeNested dupCopyPairLP.toSymbolicProg dupCopyPairLP.fnEnv
      dupCopyPairSafeDecl.toSymbolicFunDecl fSemDupCopyPair := by
  have h0 := dupCopy_borrowChecksSafeNested (E := EmptyE) dupCopyPairLP.toSymbolicProg
    (fun _ => none) θ_pairIntBool validTySubst_dupCopy_pairIntBool (by decide)
  have hsem : synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
      dupCopyPairLP.toSymbolicProg (fun _ => (none : Option (FnSem EmptyE))) θ_pairIntBool [] []
      dupCopyGenDeriv dupCopyFinalHint = fSemDupCopyPair := rfl
  rw [hsem] at h0
  exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
    (fun _ hmem => by cases hmem) h0

theorem dup_copy_pair_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_copy_pair" [])
      (initPLProgRtState dupCopyPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 64)]) := by
  refine pure2_adequate_of_wp dupCopyPairSafeDecl mainDupCopyPairDecl
    fSemDupCopyPair mainDupCopyPairSem 64
    (by decide) (by decide) (by decide) (by decide)
    dupCopyPair_hbc (borrowChecksSafeNested_of_synthSome rfl) (hwp := fun [_] => ?_)
  istart
  unfold mainDupCopyPairSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  dsimp only [ITree.Iris.wp]
  rw [wpWith_ret]; imodintro; ipureintro; decide

/-! ## Section 3: Shared `dup_shr` Lowering Helper + `dup_shr_int_adequate` (returns `42`) -/

private theorem dupShr_rel_raw_merged_valid (θ : TySubst) :
    dupShr_rel_raw_merged.validForConcrete false (fun _ => 0)
      dupShrGenDecl.tyParams dupShrGenDecl.regions θ := by
  dsimp only [dupShr_rel_raw_merged]
  refine ⟨stateRelValidSimpleBool_sound _ _ _ _ rfl,
    stateRelValidSimpleBool_sound _ _ _ _ rfl,
    trivial,
    stateRelValidSimpleBool_sound _ _ _ _ rfl, ?_⟩
  dsimp only [StateRelGen.validForConcrete, MergeConcreteValid]
  refine ⟨(fun h => by rcases h with h | h <;> cases h),
    Or.inr ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · decide
  · decide
  · intro r₁ hr₁ r₂ hr₂ hne
    change r₁ ∈ ([0, 0] : List LLBC.RegionVar) at hr₁
    change r₂ ∈ ([0, 0] : List LLBC.RegionVar) at hr₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;> exact absurd rfl hne
  · intro _ _ _ hp; cases hp
  · intro h; cases h
  · have hA0 : (substGStateWith false (fun _ => 0) dupShrGenDecl.tyParams θ
        dupShr_Ω_clean_vars).findAbs? 0 =
      some { absId := 0, regions := [0],
             vals := [.borrowShr 0 (LLBCSharp.toSymbolicTy (θ 0)),
                      .loanShr 1 (.sym 0 (LLBCSharp.toSymbolicTy (θ 0)))],
             projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false } := rfl
    have hA1 : (substGStateWith false (fun _ => 0) dupShrGenDecl.tyParams θ
        dupShr_Ω_clean_vars).findAbs? 1 =
      some { absId := 1, regions := [0],
             vals := [.borrowShr 1 (LLBCSharp.toSymbolicTy (θ 0)),
                      .borrowShr 1 (LLBCSharp.toSymbolicTy (θ 0))],
             projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false } := rfl
    have hAout : substGRegionAbsWith? false (fun _ => 0) dupShrGenDecl.tyParams θ [0] dupShr_abs0 =
      some { absId := 0, regions := [0],
             vals := [.borrowShr 0 (LLBCSharp.toSymbolicTy (θ 0)),
                      .loanShr 1 (.sym 0 (LLBCSharp.toSymbolicTy (θ 0)))],
             projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false } := rfl
    change match (substGStateWith false (fun _ => 0) dupShrGenDecl.tyParams θ
                   dupShr_Ω_clean_vars).findAbs? 0,
                 (substGStateWith false (fun _ => 0) dupShrGenDecl.tyParams θ
                   dupShr_Ω_clean_vars).findAbs? 1,
                 substGRegionAbsWith? false (fun _ => 0) dupShrGenDecl.tyParams θ [0] dupShr_abs0 with
           | some A₀_c, some A₁_c, some A_c => _ | _, _, _ => False
    rw [hA0, hA1, hAout]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩
    · intro ℓ _ _ hls
      rcases hls with ⟨id, v, hget, hc⟩ | ⟨A, hA, _⟩
      · have hfalse : v.containsLoanShr ℓ = false :=
          substGStateWith_get?_containsLoanShr_false dupShrGenDecl.tyParams θ
            dupShr_Ω_clean_vars ℓ (fun p hp => by
              have henv : dupShr_Ω_clean_vars.env =
                [(.var "x", .borrowShr 1 (.tvar 0)),
                 (.var "p", .bot dupShr_pTy),
                 (.var "ret", .sym 1 .int)] := by decide
              rw [henv] at hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> rfl)
            id v hget
        exact absurd hc (by rw [hfalse]; decide)
      · have hrem_nil :
            (((substGStateWith false (fun _ => 0) dupShrGenDecl.tyParams θ
                dupShr_Ω_clean_vars).removeAbs 0).removeAbs 1).abs = [] := rfl
        erw [hrem_nil] at hA; cases hA
    · intro ℓ hm; rcases hm with hm | hm | hm <;> cases hm
    · intro ℓ hm; rcases hm with hm | hm | hm <;> cases hm
    · intro _ _ _ _ _ hp; cases hp
    · intro _ hp; cases hp
    · rintro _ _ _ ⟨C, hC, hp⟩
      have habs_c : (substGStateWith false (fun _ => 0) dupShrGenDecl.tyParams θ
          dupShr_Ω_clean_vars).abs.map LLBCSharp.RegionAbs.projs = [[], []] := rfl
      have hmem_p : C.projs ∈ [[], []] := habs_c ▸ List.mem_map_of_mem hC
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem_p
      rcases hmem_p with h0 | h0 <;> (rw [h0] at hp; cases hp)
    · rintro _ _ _ ⟨C, hC, hp⟩
      have habs_c : (substGStateWith false (fun _ => 0) dupShrGenDecl.tyParams θ
          dupShr_Ω_clean_vars).abs.map LLBCSharp.RegionAbs.projs = [[], []] := rfl
      have hmem_p : C.projs ∈ [[], []] := habs_c ▸ List.mem_map_of_mem hC
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem_p
      rcases hmem_p with h0 | h0 <;> (rw [h0] at hp; cases hp)

private theorem dupShr_borrowChecksSafeNested {E : Effect}
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv E) (θ : TySubst)
    (hval : ValidTySubst dupShrGenDecl.tyParams dupShrGenDecl.regions θ)
    (hwf_b : funDeclFlatSubstWFBool dupShrGenDecl θ = true)
    (har : (LLBCSharp.toSymbolicTy (θ 0)).allRegions = [])
    (hnms : (LLBCSharp.toSymbolicTy (θ 0)).noNestedMutInSum = true)
    (fd_use : LLBCSharp.FunDecl)
    (hfind : prog.findFun? "use_shr_pair" = some fd_use)
    (hreg : fd_use.regions = [0])
    (hparams : fd_use.params.map Prod.snd =
      [.ref 0 (LLBCSharp.toSymbolicTy (θ 0)), .ref 0 (LLBCSharp.toSymbolicTy (θ 0))])
    (hret : fd_use.retTy = .int)
    (hout : fd_use.outlives = [])
    (hpure : fd_use.isPureShrCallee = true)
    (hnest : LLBCSharp.nestedInnerRegionsOf fd_use.regions
      (fd_use.params.map Prod.snd) fd_use.retTy = []) :
    BorrowChecksSafeNested prog fnEnv
      (substGFunDecl θ dupShrGenDecl [] []).toSymbolicFunDecl
      (synthGenFnSemFlat dupShrReorgHint dupShrRelHint
        prog fnEnv θ [] [] dupShrGenDeriv dupShrFinalHint) := by
  refine borrowChecksSafeNested_of_genDeriv_flat_with dupShrReorgHint dupShrRelHint
    prog fnEnv θ [] [] (funDeclFlatSubstWF_of_bool hval hwf_b)
    dupShrGenDeriv dupShrFinalHint ?_ ?_
  · dsimp only [dupShrGenDeriv, GenDeriv.hevalOf, GenDeriv.SOf, dupShr_eval]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · -- dupShr_eval_raw
      dsimp only [dupShr_eval_raw, symEvalStmtGen_valid, symEvalContGen_valid]
      refine ⟨⟨trivial, trivial⟩, ⟨?_, trivial, trivial⟩, trivial⟩
      refine ⟨⟨rfl, rfl, trivial⟩,
        (fun tp htp hnb' => by simp [dupShrGenDecl] at htp; subst htp; cases hnb'),
        (fun tp htp => by simp [dupShrGenDecl] at htp; subst htp; exact hnms),
        fd_use, hfind, hreg, hparams, hret, hout, hpure,
        ?_, by decide, by decide, by decide, ?_, ?_, by decide,
        (fun _ h => by cases h), (fun _ h => by cases h),
        (fun tp htp hnb' => by simp [dupShrGenDecl] at htp; subst htp; cases hnb'),
        ?_, ?_, hnest⟩
      · intro r _
        refine ⟨fun tp htp => ?_, fun tp htp => ?_⟩
        · simp [dupShrGenDecl] at htp; subst htp; simp
        · simp [dupShrGenDecl] at htp; subst htp; simp [har]
      · intro _ _ ρ _
        refine ⟨fun tp htp => ?_, fun tp htp => ?_⟩
        · simp [dupShrGenDecl] at htp; subst htp; simp
        · simp [dupShrGenDecl] at htp; subst htp; simp [har]
      · intro τ' hτ' r hr
        simp only [gUseShrPairSig, List.mem_map, Prod.exists, List.mem_cons,
          List.not_mem_nil, or_false] at hτ'
        rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ <;>
          (change GTy.containsRegion dupShrGenDecl.tyParams r dupShr_rTy = true at hr
           simp [GTy.containsRegion, dupShrGenDecl] at hr; subst hr; decide)
      · intro A hA _ _ _ hp
        have habs2 : dupShr_Ω₂_b.abs = [dupShr_abs0] := by decide
        rw [habs2, List.mem_singleton] at hA; subst hA; cases hp
      · intro A hA id hid
        have habs2 : dupShr_Ω₂_b.abs = [dupShr_abs0] := by decide
        rw [habs2, List.mem_singleton] at hA; subst hA; cases hid
    · intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
      have hf : findRelIdx? dupShrRelHint (.ret, dupShr_Ω_raw) [(.ret, dupShr_Ω_merged)] =
          some ⟨⟨0, Nat.succ_pos 0⟩, ⟨rfl⟩, dupShr_rel_raw_merged⟩ := by
        simp [findRelIdx?, dupShrRelHint_raw_merged]
      exact pickRelBranch_valid_of_find_some hf _ (dupShr_rel_raw_merged_valid θ)
    · intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      have hf : findRelBack? dupShrRelHint (.ret, dupShr_Ω_merged) [(.ret, dupShr_Ω_raw)] =
          some ⟨(.ret, dupShr_Ω_raw), ⟨rfl⟩, dupShr_rel_raw_merged⟩ := by
        simp [findRelBack?, dupShrRelHint_raw_merged]
      exact pickRelBack_valid_of_find_some hf _ (dupShr_rel_raw_merged_valid θ)
    · intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
      have hf : findReorgIdx? dupShrReorgHint (.ret, dupShr_Ω_merged) [(.ret, dupShr_Ω_exit)] =
          some ⟨⟨0, Nat.succ_pos 0⟩, ⟨rfl⟩, dupShr_reorg_post⟩ := by
        simp [findReorgIdx?, dupShrReorgHint_merged_exit]
      exact pickReorgBranch_valid_of_find_some hf _ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    · intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      have hf : findReorgBack? dupShrReorgHint (.ret, dupShr_Ω_exit) [(.ret, dupShr_Ω_merged)] =
          some ⟨(.ret, dupShr_Ω_merged), ⟨rfl⟩, dupShr_reorg_post⟩ := by
        simp [findReorgBack?, dupShrReorgHint_merged_exit]
      exact pickReorgBack_valid_of_find_some hf _ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro p hp hret
    dsimp only [dupShrGenDeriv, GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf,
      GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
      GenDeriv.Ω₀Of] at hp ⊢
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet]
    erw [pickFinal_some dupShrFinalHint_exit]
    exact ⟨rfl, ⟨trivial, stateRel_validForConcrete_cast _ _ trivial⟩⟩

def useShrPairIntDecl : LLBC.FunDecl :=
  let (a, b) := (Var.of "a" (.ref 0 .int), Var.of "b" (.ref 0 .int))
  let ret := Var.of "ret" .int
  { name := "use_shr_pair"
    regions := [0]
    params := [a.decl, b.decl]
    locals := []
    retVar := ret
    retTy := .int
    body := seq [ret.assign_to (a.deref.copied.add b.deref.copied), .ret] }

def dupShrIntSafeDecl : SafeFunDecl := substGFunDecl θ_int dupShrGenDecl

def mainDupShrIntDecl : LLBC.FunDecl :=
  let (x, rx, ret) := (Var.of "x" .int, Var.of "rx" (.ref 0 .int), Var.of "ret" .int)
  { name := "main_dup_shr_int"
    regions := [0]
    params := []
    locals := [x.decl, rx.decl]
    retVar := ret
    retTy := .int
    body := seq [
      x.assign_to (i 21),
      rx.assign_to (x.borrowed Shr),
      call ret "dup_shr" [rx.moved],
      .ret
    ] }

def dupShrIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg
    [SafeFunDecl.ofDecl useShrPairIntDecl, dupShrIntSafeDecl, SafeFunDecl.ofDecl mainDupShrIntDecl]

def useShrPairIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol dupShrIntProg fnEnv
    (toSymbolicFunDecl useShrPairIntDecl) 200).get rfl

def dupShrIntCalleeEnv : FnEnv EmptyE :=
  fun nm => if nm == "use_shr_pair" then some (useShrPairIntSem (fun _ => none)) else none

noncomputable def fSemDupShrInt : FnSem EmptyE :=
  synthGenFnSemFlat dupShrReorgHint dupShrRelHint
    dupShrIntProg dupShrIntCalleeEnv θ_int [] [] dupShrGenDeriv dupShrFinalHint

noncomputable def dupShrIntMainEnv : FnEnv EmptyE :=
  fun nm =>
    if nm == "use_shr_pair" then some (useShrPairIntSem (fun _ => none))
    else if nm == "dup_shr" then some fSemDupShrInt
    else none

noncomputable def mainDupShrIntSem : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol dupShrIntProg dupShrIntMainEnv
    (toSymbolicFunDecl mainDupShrIntDecl) 200).get rfl

noncomputable def dupShrIntLP : LinkedProgNested EmptyE :=
  { externFuns := []
    safeFuns := [SafeFunDecl.ofDecl useShrPairIntDecl, dupShrIntSafeDecl,
                 SafeFunDecl.ofDecl mainDupShrIntDecl]
    safeFnEnv := fun nm =>
      if nm == "use_shr_pair" then some (useShrPairIntSem (fun _ => none))
      else if nm == "dup_shr" then some fSemDupShrInt
      else if nm == "main_dup_shr_int" then some mainDupShrIntSem
      else none }

theorem dup_shr_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_shr_int" [])
      (initPLProgRtState dupShrIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  have hnd : (dupShrIntLP.allSigs.map (·.name)).Nodup := by
    decide
  have hwf_safe : ∀ fd ∈ dupShrIntLP.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
    intro fd hfd
    simp only [dupShrIntLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl | rfl <;> decide
  have hbc : ∀ fd ∈ dupShrIntLP.safeFuns, ∃ f_sem, dupShrIntLP.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested dupShrIntLP.toSymbolicProg dupShrIntLP.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [dupShrIntLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl | rfl
    · refine ⟨useShrPairIntSem (fun _ => none), rfl, ?_⟩
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun _ hmem => by cases hmem) (borrowChecksSafeNested_of_synthSome rfl)
    · refine ⟨fSemDupShrInt, rfl, ?_⟩
      have h0 := dupShr_borrowChecksSafeNested dupShrIntLP.toSymbolicProg dupShrIntCalleeEnv
        θ_int validTySubst_dupShr_int (by decide) rfl rfl
        (toSymbolicFunDecl useShrPairIntDecl) rfl rfl rfl rfl rfl rfl rfl
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun fn hmem => by
          have hc : dupShrIntSafeDecl.toSymbolicFunDecl.body.calledFuns = ["use_shr_pair"] := rfl
          rw [hc, List.mem_singleton] at hmem; subst hmem; rfl)
        h0
    · refine ⟨mainDupShrIntSem, rfl, ?_⟩
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun fn hmem => by
          have hc : (SafeFunDecl.ofDecl mainDupShrIntDecl).toSymbolicFunDecl.body.calledFuns =
            ["dup_shr"] := rfl
          rw [hc, List.mem_singleton] at hmem; subst hmem; rfl)
        (borrowChecksSafeNested_of_synthSome rfl)
  have hsafe : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS dupShrIntLP
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) :=
    fun [_] => safeFnBodySoundNestedProp_of_stage1b _ (fun _ h => nomatch h) hwf_safe hbc
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS) (lp := dupShrIntLP)
    hnd (fun _ h => nomatch h) hbc (.int 42)
    (sig := mainDupShrIntDecl.sig) rfl rfl rfl
    (f_sem := mainDupShrIntSem) rfl (fun [_] _ => ?_) rfl
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact ⟨hsafe, fun _ h => nomatch h⟩
  · istart
    unfold mainDupShrIntSem
    conv => arg 2; arg 3; congr; · whnf
    dsimp only [Option.get]
    step_wp_itree
    wp_step_later
    wp_step_later
    dsimp only [ITree.Iris.wp]
    rw [wpWith_ret]; imodintro; ipureintro; decide

/-! ## Section 4: `dup_shr_cell_adequate` (`dup_shr<'0, Cell<Int>>(&c)`, returns `42`) -/

private abbrev cellIntTy : LLBC.Ty := .adt (cellSpec .int)

def useShrPairCellDecl : LLBC.FunDecl :=
  let (a, b) := (Var.of "a" (.ref 0 cellIntTy), Var.of "b" (.ref 0 cellIntTy))
  let (u, ret) := (Var.of "u" .unit, Var.of "ret" .int)
  { name := "use_shr_pair"
    regions := [0]
    params := [a.decl, b.decl]
    locals := [u.decl]
    retVar := ret
    retTy := .int
    body := seq [
      call u "cell_set" [a.moved, i 42],
      call ret "cell_get" [b.moved],
      .ret
    ] }

def dupShrCellSafeDecl : SafeFunDecl := substGFunDecl θ_cellInt dupShrGenDecl

def mainDupShrCellDecl : LLBC.FunDecl :=
  let (c, rc, ret) := (Var.of "c" cellIntTy, Var.of "rc" (.ref 0 cellIntTy), Var.of "ret" .int)
  { name := "main_dup_shr_cell"
    regions := [0]
    params := []
    locals := [c.decl, rc.decl]
    retVar := ret
    retTy := .int
    body := seq [
      call c "cell_new" [i 10],
      rc.assign_to (c.borrowed Shr),
      call ret "dup_shr" [rc.moved],
      .ret
    ] }

def dupShrCellProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg
    [SafeFunDecl.ofDecl useShrPairCellDecl, dupShrCellSafeDecl, SafeFunDecl.ofDecl mainDupShrCellDecl] ++
  cellExternFunsInt.map (·.toSymbolicStub)

noncomputable def cellOnlyFnEnv : FnEnv SpecE :=
  fun nm => (cellExternFunsInt.find? (fun ef => ef.sig.name == nm)).map (·.fSem)

def useShrPairCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol dupShrCellProg fnEnv
    (toSymbolicFunDecl useShrPairCellDecl) 200).get rfl

noncomputable def dupShrCellCalleeEnv : FnEnv SpecE :=
  fun nm =>
    if nm == "use_shr_pair" then some (useShrPairCellSem cellOnlyFnEnv)
    else cellOnlyFnEnv nm

noncomputable def fSemDupShrCell : FnSem SpecE :=
  synthGenFnSemFlat dupShrReorgHint dupShrRelHint
    dupShrCellProg dupShrCellCalleeEnv θ_cellInt [] [] dupShrGenDeriv dupShrFinalHint

noncomputable def dupShrCellMainEnv : FnEnv SpecE :=
  fun nm =>
    if nm == "use_shr_pair" then some (useShrPairCellSem cellOnlyFnEnv)
    else if nm == "dup_shr" then some fSemDupShrCell
    else cellOnlyFnEnv nm

def mainDupShrCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol dupShrCellProg fnEnv
    (toSymbolicFunDecl mainDupShrCellDecl) 200).get rfl

noncomputable def dupShrCellLP : LinkedProgNested SpecE :=
  { externFuns := cellExternFunsInt
    safeFuns := [SafeFunDecl.ofDecl useShrPairCellDecl, dupShrCellSafeDecl,
                 SafeFunDecl.ofDecl mainDupShrCellDecl]
    safeFnEnv := fun nm =>
      if nm == "use_shr_pair" then some (useShrPairCellSem cellOnlyFnEnv)
      else if nm == "dup_shr" then some fSemDupShrCell
      else if nm == "main_dup_shr_cell" then some (mainDupShrCellSem dupShrCellMainEnv)
      else none
    adtEnv := fun {_ _} => dynMgCellAdtEnv
    adtEnv_wf := fun {_ _} => dynMgCellAdtEnv_wf }

theorem dup_shr_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_shr_cell" [])
      (initPLProgRtState dupShrCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  have hnd : (dupShrCellLP.allSigs.map (·.name)).Nodup := by decide
  have hwf_safe : ∀ fd ∈ dupShrCellLP.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
    intro fd hfd
    simp only [dupShrCellLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl | rfl <;> decide
  have hbc : ∀ fd ∈ dupShrCellLP.safeFuns, ∃ f_sem, dupShrCellLP.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested dupShrCellLP.toSymbolicProg dupShrCellLP.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [dupShrCellLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl | rfl
    · refine ⟨useShrPairCellSem cellOnlyFnEnv, rfl, ?_⟩
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun fn hmem => by
          have hc : (SafeFunDecl.ofDecl useShrPairCellDecl).toSymbolicFunDecl.body.calledFuns =
            ["cell_set", "cell_get"] := rfl
          rw [hc] at hmem
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
          rcases hmem with rfl | rfl <;> rfl)
        (borrowChecksSafeNested_of_synthSome rfl)
    · refine ⟨fSemDupShrCell, rfl, ?_⟩
      have h0 := dupShr_borrowChecksSafeNested dupShrCellLP.toSymbolicProg dupShrCellCalleeEnv
        θ_cellInt validTySubst_dupShr_cellInt (by decide) rfl rfl
        (toSymbolicFunDecl useShrPairCellDecl) rfl rfl rfl rfl rfl rfl rfl
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun fn hmem => by
          have hc : dupShrCellSafeDecl.toSymbolicFunDecl.body.calledFuns = ["use_shr_pair"] := rfl
          rw [hc, List.mem_singleton] at hmem; subst hmem; rfl)
        h0
    · refine ⟨mainDupShrCellSem dupShrCellMainEnv, rfl, ?_⟩
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun fn hmem => by
          have hc : (SafeFunDecl.ofDecl mainDupShrCellDecl).toSymbolicFunDecl.body.calledFuns =
            ["cell_new", "dup_shr"] := rfl
          rw [hc] at hmem
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
          rcases hmem with rfl | rfl <;> rfl)
        (borrowChecksSafeNested_of_synthSome rfl)
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := MgCellS) (lp := dupShrCellLP)
    hnd cellExternFunsInt_wf hbc (.int 42)
    (sig := mainDupShrCellDecl.sig) rfl rfl rfl
    (f_sem := mainDupShrCellSem dupShrCellMainEnv) rfl (fun [_] γt => ?_) rfl
  letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS dupShrCellLP
  let hPair : Nonempty (MutexGuardLib.MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨(instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS)⟩
  let instPair := Classical.choice hPair
  letI : MutexGuardLib.MutexGuardGpreS MgCellS := instPair.1
  letI : CellGpreS MgCellS := instPair.2
  let MSpecs : LLBC.ThreadId → MagicSpecs MgCellS SpecE := fun t => mgCellMagicSpecs t
  have hsafe : SafeFnBodySoundNestedProp .NotStuck MgCellS dupShrCellLP MSpecs :=
    safeFnBodySoundNestedProp_of_stage1b MSpecs cellExternFunsInt_wf hwf_safe hbc
  have hadt : HasCellAdtEnv (hlc := .hasLC) (GF := MgCellS)
      (dupShrCellLP.adtEnv (hlc := .hasLC) (GF := MgCellS)) := by
    change HasCellAdtEnv (hlc := .hasLC) (GF := MgCellS)
      (dynMgCellAdtEnv (hlc := .hasLC) (GF := MgCellS))
    rw [dynMgCellAdtEnv_eq hPair]
    exact mgCellAdtEnv_hasCellAdtEnv
  have hext : ∀ ef ∈ dupShrCellLP.externFuns,
      @ExternFnBodySoundNested .hasLC .NotStuck MgCellS _ SpecE MSpecs dupShrCellLP ef :=
    cellExternFunsInt_sound (GF := MgCellS) (fun _ h => h) hnd hadt mgCellMagicSpecs_hasCellMagicSpecs
  have hin : CellMagicSpecsIn γt (MSpecs γt) := mgCellMagicSpecs_cellMagicSpecsIn γt
  imodintro; iexists MSpecs
  isplitl []
  · ipureintro; exact ⟨hsafe, hext⟩
  · istart
    generalize hEnvMain : dupShrCellMainEnv = envM
    unfold mainDupShrCellSem
    conv => arg 2; arg 3; congr; · whnf
    dsimp only [Option.get]
    subst hEnvMain
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellNew_int_fSem hin 10 "cell_new")
    iintro %cid Hmod
    step_wp_itree
    wp_step_later
    wp_step_later
    wp_step_later
    step_wp_itree
    wp_bind
    iapply (wp_cellSet_int_fSem hin rfl cid 42 "cell_set") $$ Hmod
    iintro Hmod
    step_wp_itree
    wp_step_later
    step_wp_itree
    wp_bind
    iapply (wp_cellGet_int_fSem hin rfl cid 42 "cell_get") $$ Hmod
    iintro _Hmod
    step_wp_itree

/-! ## Section 5: `pair_swap_int_cell_adequate` (`pair_swap<Int, Cell<Int>>`, returns `52`) -/

private def pairSwap_Ω_s2 : GState :=
  let Ω_er := pairSwap_Ω_exit.eraseIdent (.unnamed 0)
  let Ω_mp := (Ω_er.updateHole? (.inVar (.var "p") .hole) (.bot pairSwap_inTy)).getD Ω_er
  let Ω_cp := (Ω_mp.setIdent (.unnamed 0) (.pair (.bot (.tvar 0)) (.bot (.tvar 1)))).eraseIdent (.unnamed 0)
  (Ω_cp.substSymB 4 3).substSymB 5 2

private def pairSwap_Ω_p2 : GState :=
  pairSwap_Ω_s2.updateAbsProjs 2 [.projLoans 5 (.tvar 0) [10], .projBorrows 0 (.tvar 0) [10]]

private def pairSwapPermOkBool (θ : TySubst) : Bool :=
  (match (substGStateWith false (fun _ => 0) pairSwapGenDecl.tyParams θ pairSwap_Ω_s2).findAbs? 2 with
   | none => true
   | some A_c => decide (A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup)) &&
  (match (substGStateWith false (fun _ => 0) pairSwapGenDecl.tyParams θ pairSwap_Ω_p2).findAbs? 3 with
   | none => true
   | some A_c => decide (A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup))

private theorem pairSwap_borrowChecksSafeNested {E : Effect}
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv E) (θ : TySubst)
    (hval : ValidTySubst pairSwapGenDecl.tyParams pairSwapGenDecl.regions θ)
    (hwf_b : funDeclFlatSubstWFBool pairSwapGenDecl θ = true)
    (hperm_b : pairSwapPermOkBool θ = true) :
    BorrowChecksSafeNested prog fnEnv
      (substGFunDecl θ pairSwapGenDecl [] []).toSymbolicFunDecl
      (synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
        prog fnEnv θ [] [] pairSwapGenDeriv pairSwapFinalHint) := by
  simp only [pairSwapPermOkBool, Bool.and_eq_true] at hperm_b
  refine borrowChecksSafeNested_of_genDeriv_flat_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv θ [] [] (funDeclFlatSubstWF_of_bool hval hwf_b)
    pairSwapGenDeriv pairSwapFinalHint ?_ ?_
  · dsimp only [pairSwapGenDeriv, GenDeriv.hevalOf, pairSwap_eval,
      symEvalStmtGen_valid, symEvalContGen_valid]
    exact ⟨⟨rfl, rfl⟩, trivial, trivial⟩
  · intro p hp hret
    dsimp only [pairSwapGenDeriv, GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf,
      GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
      GenDeriv.Ω₀Of] at hp ⊢
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet]
    erw [pickFinal_some pairSwapFinalHint_exit]
    refine ⟨rfl, ?_⟩
    dsimp only [finalSymRelOf, pairSwapFinal, pairSwap_rel_final]
    refine ⟨stateRelValidSimpleBool_sound _ _ _ _ rfl,
      trivial,
      stateRelValidSimpleBool_sound _ _ _ _ rfl,
      (fun hf => by cases hf),
      (fun hf => by cases hf),
      ?_,
      stateRel_validForConcrete_cast _ _ ?_⟩
    · intro A_c hA_c
      have hp1 := hperm_b.1
      change (match (substGStateWith false (fun _ => 0) pairSwapGenDecl.tyParams θ pairSwap_Ω_s2).findAbs? 2 with
        | none => true | some A_c => decide _) = true at hp1
      erw [hA_c] at hp1
      simpa [decide_eq_true_eq] using hp1
    · intro A_c hA_c
      have hp2 := hperm_b.2
      change (match (substGStateWith false (fun _ => 0) pairSwapGenDecl.tyParams θ pairSwap_Ω_p2).findAbs? 3 with
        | none => true | some A_c => decide _) = true at hp2
      erw [hA_c] at hp2
      simpa [decide_eq_true_eq] using hp2

def pairSwapIntCellSafeDecl : SafeFunDecl := substGFunDecl θ_int_cellInt pairSwapGenDecl

noncomputable def fSemPairSwapIntCell : FnSem SpecE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
    [] (fun _ => none) θ_int_cellInt [] [] pairSwapGenDeriv pairSwapFinalHint

def mainPairSwapIntCellDecl : LLBC.FunDecl :=
  let inTy : LLBC.Ty := .pair .int cellIntTy
  let outTy : LLBC.Ty := .pair cellIntTy .int
  let c := Var.of "c" cellIntTy
  let p_in := Var.of "p_in" inTy
  let swapped := Var.of "swapped" outTy
  let rc := Var.of "rc" (.ref 0 cellIntTy)
  let u := Var.of "u" .unit
  let (v0, v1, ret) := (Var.of "v0" .int, Var.of "v1" .int, Var.of "ret" .int)
  { name := "main_pair_swap_int_cell"
    regions := [0]
    params := []
    locals := [c.decl, p_in.decl, swapped.decl, rc.decl, u.decl, v0.decl, v1.decl]
    retVar := ret
    retTy := .int
    body := seq [
      call c "cell_new" [i 20],
      p_in.assign_to (.op (.pair (i 10) c.moved)),
      call swapped "pair_swap" [p_in.moved],
      rc.assign_to ((swapped.toPlace.proj .fst).borrowed Shr),
      call u "cell_set" [rc.moved, i 42],
      call v0 "cell_into_inner" [(swapped.toPlace.proj .fst).moved],
      v1.assign_to (swapped.toPlace.proj .snd).copied,
      ret.assign_to (v0.copied.add v1.copied),
      .ret
    ] }

def pairSwapIntCellProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [pairSwapIntCellSafeDecl, SafeFunDecl.ofDecl mainPairSwapIntCellDecl] ++
  cellExternFunsInt.map (·.toSymbolicStub)

noncomputable def pairSwapIntCellMainEnv : FnEnv SpecE :=
  fun nm =>
    if nm == "pair_swap" then some fSemPairSwapIntCell
    else cellOnlyFnEnv nm

def mainPairSwapIntCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol pairSwapIntCellProg fnEnv
    (toSymbolicFunDecl mainPairSwapIntCellDecl) 250).get rfl

noncomputable def pairSwapIntCellLP : LinkedProgNested SpecE :=
  { externFuns := cellExternFunsInt
    safeFuns := [pairSwapIntCellSafeDecl, SafeFunDecl.ofDecl mainPairSwapIntCellDecl]
    safeFnEnv := fun nm =>
      if nm == "pair_swap" then some fSemPairSwapIntCell
      else if nm == "main_pair_swap_int_cell" then some (mainPairSwapIntCellSem pairSwapIntCellMainEnv)
      else none
    adtEnv := fun {_ _} => dynMgCellAdtEnv
    adtEnv_wf := fun {_ _} => dynMgCellAdtEnv_wf }

theorem pair_swap_int_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_int_cell" [])
      (initPLProgRtState pairSwapIntCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) := by
  have hnd : (pairSwapIntCellLP.allSigs.map (·.name)).Nodup := by decide
  have hwf_safe : ∀ fd ∈ pairSwapIntCellLP.safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
    intro fd hfd
    simp only [pairSwapIntCellLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl <;> decide
  have hbc : ∀ fd ∈ pairSwapIntCellLP.safeFuns,
      ∃ f_sem, pairSwapIntCellLP.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested pairSwapIntCellLP.toSymbolicProg pairSwapIntCellLP.fnEnv
        fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [pairSwapIntCellLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl
    · refine ⟨fSemPairSwapIntCell, rfl, ?_⟩
      have h0 := pairSwap_borrowChecksSafeNested (E := SpecE) pairSwapIntCellLP.toSymbolicProg
        (fun _ => none) θ_int_cellInt validTySubst_pairSwap_int_cellInt (by decide) (by decide)
      have hsem : synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
          pairSwapIntCellLP.toSymbolicProg (fun _ => (none : Option (FnSem SpecE))) θ_int_cellInt [] []
          pairSwapGenDeriv pairSwapFinalHint = fSemPairSwapIntCell := rfl
      rw [hsem] at h0
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun _ hmem => by cases hmem) h0
    · refine ⟨mainPairSwapIntCellSem pairSwapIntCellMainEnv, rfl, ?_⟩
      exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
        (fun fn hmem => by
          have hc : (SafeFunDecl.ofDecl mainPairSwapIntCellDecl).toSymbolicFunDecl.body.calledFuns =
              ["cell_new", "pair_swap", "cell_set", "cell_into_inner"] := rfl
          rw [hc] at hmem
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> rfl)
        (borrowChecksSafeNested_of_synthSome rfl)
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := MgCellS) (lp := pairSwapIntCellLP)
    hnd cellExternFunsInt_wf hbc (.int 52)
    (sig := mainPairSwapIntCellDecl.sig) rfl rfl rfl
    (f_sem := mainPairSwapIntCellSem pairSwapIntCellMainEnv) rfl (fun [_] γt => ?_) rfl
  letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS pairSwapIntCellLP
  let hPair : Nonempty (MutexGuardLib.MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨(instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS)⟩
  let instPair := Classical.choice hPair
  letI : MutexGuardLib.MutexGuardGpreS MgCellS := instPair.1
  letI : CellGpreS MgCellS := instPair.2
  let MSpecs : LLBC.ThreadId → MagicSpecs MgCellS SpecE := fun t => mgCellMagicSpecs t
  have hsafe : SafeFnBodySoundNestedProp .NotStuck MgCellS pairSwapIntCellLP MSpecs :=
    safeFnBodySoundNestedProp_of_stage1b MSpecs cellExternFunsInt_wf hwf_safe hbc
  have hadt : HasCellAdtEnv (hlc := .hasLC) (GF := MgCellS)
      (pairSwapIntCellLP.adtEnv (hlc := .hasLC) (GF := MgCellS)) := by
    change HasCellAdtEnv (hlc := .hasLC) (GF := MgCellS)
      (dynMgCellAdtEnv (hlc := .hasLC) (GF := MgCellS))
    rw [dynMgCellAdtEnv_eq hPair]
    exact mgCellAdtEnv_hasCellAdtEnv
  have hext : ∀ ef ∈ pairSwapIntCellLP.externFuns,
      @ExternFnBodySoundNested .hasLC .NotStuck MgCellS _ SpecE MSpecs pairSwapIntCellLP ef :=
    cellExternFunsInt_sound (GF := MgCellS) (fun _ h => h) hnd hadt mgCellMagicSpecs_hasCellMagicSpecs
  have hin : CellMagicSpecsIn γt (MSpecs γt) := mgCellMagicSpecs_cellMagicSpecsIn γt
  imodintro; iexists MSpecs
  isplitl []
  · ipureintro; exact ⟨hsafe, hext⟩
  · istart
    generalize hEnvPS : pairSwapIntCellMainEnv = envPS
    unfold mainPairSwapIntCellSem
    conv => arg 2; arg 3; congr; · whnf
    dsimp only [Option.get]
    subst hEnvPS
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellNew_int_fSem hin 20 "cell_new")
    iintro %cid Hmod
    step_wp_itree
    wp_step_later
    wp_step_later
    step_wp_itree
    wp_bind
    iapply (wp_cellSet_int_fSem hin rfl cid 42 "cell_set") $$ Hmod
    iintro Hmod
    step_wp_itree
    wp_step_later
    step_wp_itree
    wp_bind
    iapply (wp_cellIntoInner_int_fSem hin cid 42 "cell_into_inner") $$ Hmod
    step_wp_itree

/-! ## Section 6: `pair_swap_opt_shr2_adequate` (`pair_swap<Option<&'2 Int>, Option<&'3 Int>>`, returns `73`) -/

def θ_optShr2_optShr3 : TySubst :=
  fun i => if i == 0 then .sum (.ref 2 .int) .unit else .sum (.ref 3 .int) .unit

theorem validTySubst_pairSwap_optShr2_optShr3 :
    ValidTySubst pairSwapGenDecl.tyParams pairSwapGenDecl.regions θ_optShr2_optShr3 :=
  validTySubstBool_sound (by decide)

def pairSwapOptShr2SafeDecl : SafeFunDecl := substGFunDecl θ_optShr2_optShr3 pairSwapGenDecl

noncomputable def fSemPairSwapOptShr2 : FnSem EmptyE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
    [] (fun _ => none) θ_optShr2_optShr3 [] [] pairSwapGenDeriv pairSwapFinalHint

def mainPairSwapOptShr2Decl : LLBC.FunDecl :=
  let opt2Ty : LLBC.Ty := .sum (.ref 2 .int) .unit
  let opt3Ty : LLBC.Ty := .sum (.ref 3 .int) .unit
  let inPairTy : LLBC.Ty := .pair opt2Ty opt3Ty
  let outPairTy : LLBC.Ty := .pair opt3Ty opt2Ty
  let (x, y) := (Var.of "x" .int, Var.of "y" .int)
  let (rx, ry) := (Var.of "rx" (.ref 2 .int), Var.of "ry" (.ref 3 .int))
  let (ox, oy) := (Var.of "ox" opt2Ty, Var.of "oy" opt3Ty)
  let (p_in, swapped) := (Var.of "p_in" inPairTy, Var.of "swapped" outPairTy)
  let (o_y, o_x) := (Var.of "o_y" opt3Ty, Var.of "o_x" opt2Ty)
  let (vy, vx, ret) := (Var.of "vy" .int, Var.of "vx" .int, Var.of "ret" .int)
  let (c1, c2) := (Var.of "c1" .bool, Var.of "c2" .bool)
  { name := "main_pair_swap_opt_shr2"
    regions := [2, 3]
    params := []
    locals := [x.decl, y.decl, rx.decl, ry.decl, ox.decl, oy.decl,
               p_in.decl, swapped.decl, o_y.decl, o_x.decl, vy.decl, vx.decl, c1.decl, c2.decl]
    retVar := ret
    retTy := .int
    body := seq [
      x.assign_to (i 70),
      y.assign_to (i 3),
      rx.assign_to (x.borrowed Shr),
      ry.assign_to (y.borrowed Shr),
      ox.assign_to (.op (.left rx.moved .unit)),
      oy.assign_to (.op (.left ry.moved .unit)),
      p_in.assign_to (.op (.pair ox.moved oy.moved)),
      call swapped "pair_swap" [p_in.moved],
      o_y.assign_to (swapped.toPlace.proj .fst).moved,
      o_x.assign_to (swapped.toPlace.proj .snd).moved,
      matchon o_y.toPlace
        (vy.assign_to ((o_y.toPlace.proj .left).deref).copied)
        .panic,
      matchon o_x.toPlace
        (vx.assign_to ((o_x.toPlace.proj .left).deref).copied)
        .panic,
      c1.assign_to (vy.copied.eq (i 3)),
      assert_ c1.copied,
      c2.assign_to (vx.copied.eq (i 70)),
      assert_ c2.copied,
      ret.assign_to (vx.copied.add vy.copied),
      .ret
    ] }

def mainPairSwapOptShr2Prog : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [pairSwapOptShr2SafeDecl, SafeFunDecl.ofDecl mainPairSwapOptShr2Decl]

def mainPairSwapOptShr2Sem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainPairSwapOptShr2Prog fnEnv
    (toSymbolicFunDecl mainPairSwapOptShr2Decl) 300).get rfl

noncomputable def pairSwapOptShr2LP : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "pair_swap" then some fSemPairSwapOptShr2 else none
  pure2LinkedProg pairSwapOptShr2SafeDecl mainPairSwapOptShr2Decl
    fSemPairSwapOptShr2 (mainPairSwapOptShr2Sem baseEnv)

private theorem pairSwapOptShr2_hbc :
    BorrowChecksSafeNested pairSwapOptShr2LP.toSymbolicProg pairSwapOptShr2LP.fnEnv
      pairSwapOptShr2SafeDecl.toSymbolicFunDecl fSemPairSwapOptShr2 := by
  have h0 := pairSwap_borrowChecksSafeNested (E := EmptyE) pairSwapOptShr2LP.toSymbolicProg
    (fun _ => none) θ_optShr2_optShr3 validTySubst_pairSwap_optShr2_optShr3 (by decide) (by decide)
  have hsem : synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none)
      pairSwapOptShr2LP.toSymbolicProg (fun _ => (none : Option (FnSem EmptyE))) θ_optShr2_optShr3 [] []
      pairSwapGenDeriv pairSwapFinalHint = fSemPairSwapOptShr2 := rfl
  rw [hsem] at h0
  exact _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv
    (fun _ hmem => by cases hmem) h0

theorem pair_swap_opt_shr2_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_opt_shr2" [])
      (initPLProgRtState pairSwapOptShr2LP.toPLProg)
      (fun v _ => v = .val [.lit (.int 73)]) := by
  refine pure2_adequate_of_wp pairSwapOptShr2SafeDecl mainPairSwapOptShr2Decl
    fSemPairSwapOptShr2 mainPairSwapOptShr2Sem 73
    (by decide) (by decide) (by decide) (by decide)
    pairSwapOptShr2_hbc (borrowChecksSafeNested_of_synthSome rfl) (hwp := fun [_] => ?_)
  istart
  unfold mainPairSwapOptShr2Sem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  dsimp only [ITree.Iris.wp]
  rw [wpWith_ret]; imodintro; ipureintro; decide

end LeanDev.LLBC.GenericSafePolyShowcase
