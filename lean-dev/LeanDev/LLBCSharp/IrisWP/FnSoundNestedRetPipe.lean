import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedGuards

/-!
# Stage 1b Nested-Return Pipe-Region Companion (`FnSoundNestedRetPipe`)

Companion module to `FnSoundNestedTop` proving `pipe_entry_to_ConcreteAbsInterpPipeG_ret`,
generalizing `pipe_entry_to_ConcreteAbsInterpPipeG` to non-empty `A_ret_pipe_r` (`pendingBorrowsOut`)
and non-zero `outerParents` child-out slot counts (`nChild = nPendOut`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section PipeRetHelpers

private theorem toDataTupleD_fromDataTupleD_take_of_forall2 :
    ∀ {inTys : List DataTy} {inVals : List DataVal},
      List.Forall₂ DataValHasTy (inVals.take inTys.length) inTys →
      toDataTupleD inTys (fromDataTupleD inTys inVals) = inVals.take inTys.length
  | [], _, _ => rfl
  | [τ], dv :: _, h => by
    cases h with
    | cons hhd htl =>
      cases htl
      simp [fromDataTupleD, toDataTupleD, toDataValD_fromDataValD_of_hasTy hhd]
  | [_], [], h => by cases h
  | τ :: τ₁ :: τs, dv :: rest, h => by
    simp only [List.length_cons, List.take_succ_cons] at h
    cases h with
    | cons hhd htl =>
      have ih := toDataTupleD_fromDataTupleD_take_of_forall2 (inTys := τ₁ :: τs) (inVals := rest) htl
      simp only [fromDataTupleD, toDataTupleD, List.headD_cons, List.tail_cons,
        toDataValD_fromDataValD_of_hasTy hhd, List.length_cons, List.take_succ_cons]
      exact congrArg (dv :: ·) ih
  | _ :: _ :: _, [], h => by cases h

private theorem normalizeBackIn_take_of_forall2 {E : LeanDev.ITree.Effect}
    (b : BackClosure E) {inTys : List DataTy} {inVals : List DataVal}
    (h : List.Forall₂ DataValHasTy (inVals.take inTys.length) inTys) :
    normalizeBackIn inTys b inVals = b (inVals.take inTys.length) :=
  congrArg b (toDataTupleD_fromDataTupleD_take_of_forall2 h)

private theorem remLinksRes_append_rp {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar) :
    ∀ {ls₀ ls₁ : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls₀, (l.dataTy r).isSome = Bool.true) →
      (ls₀.filterMap (InternalLink.dataTy r)).length ≤ hvs.length →
      remLinksRes (GF := GF) γt L S_sym r (ls₀ ++ ls₁) hvs ⊣⊢
        remLinksRes γt L S_sym r ls₀ (hvs.take (ls₀.filterMap (InternalLink.dataTy r)).length) ∗
          remLinksRes γt L S_sym r ls₁ (hvs.drop (ls₀.filterMap (InternalLink.dataTy r)).length)
  | [], ls₁, hvs, _, _ => by
    simp only [List.nil_append, List.filterMap_nil, List.length_nil,
      List.take_zero, List.drop_zero, remLinksRes]
    exact BI.emp_sep.symm
  | l :: ls₀, ls₁, hvs, hvalid, hlen => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid l (.head _))
    cases hvs with
    | nil => simp [hdty] at hlen
    | cons hv hvs' =>
      simp only [List.cons_append, remLinksRes, hdty, List.filterMap_cons, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons]
      have hlen' : (ls₀.filterMap (InternalLink.dataTy r)).length ≤ hvs'.length := by
        simp [hdty] at hlen; omega
      exact (BI.sep_congr_right
        (remLinksRes_append_rp γt L S_sym r (fun q hq => hvalid q (.tail _ hq)) hlen')).trans
        BI.sep_assoc.symm

private theorem absProjShrInputs_nil_of_projBorrows_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps : List AbsProj) (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projBorrows σ τ [r]) :
    absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
    exact ih fun q hq => hps q (.tail _ hq)

private theorem absProjMutInputs_nil_of_projBorrows_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, ∃ σ τ R, p = .projBorrows σ τ R) →
      absProjMutInputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    obtain ⟨σ, τ, R, rfl⟩ := hp p (.head _)
    exact absProjMutInputs_nil_of_projBorrows_rp (ps := ps) fun q hq => hp q (List.mem_cons_of_mem _ hq)

private theorem concretePendingProjInputs_extract_dataValHasTy_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    ∀ {ps : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      concretePendingProjInputs (GF := GF) γt resBor r ps hvs ⊢
        concretePendingProjInputs γt resBor r ps hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (ps.filterMap fun p => giveBackDataTy? [r] p.2)⌝
  | [], [] => by
    iintro H
    isplitl [H]; · iexact H
    ipureintro; exact .nil
  | [], _ :: _ => by
    dsimp only [concretePendingProjInputs]; iintro H; iexfalso; iexact H
  | (ℓ_pl, τ) :: rest, hvs => by
    dsimp only [concretePendingProjInputs, List.filterMap_cons]
    cases hgb : giveBackDataTy? [r] τ with
    | none =>
      dsimp only
      iintro ⟨Hhd, Htl⟩
      icases concretePendingProjInputs_extract_dataValHasTy_rp γt resBor r $$ Htl with ⟨Htl', %hfa⟩
      isplitl [Hhd Htl']
      · isplitl [Hhd]; · iexact Hhd
        iexact Htl'
      · ipureintro; exact hfa
    | some dty =>
      dsimp only
      cases hvs with
      | nil => iintro H; iexfalso; iexact H
      | cons hv hvs' =>
        iintro ⟨Hhd, Htl⟩
        icases concretePendingProjInputs_extract_dataValHasTy_rp γt resBor r $$ Htl with ⟨Htl', %hfa⟩
        dsimp only [pendingProjLoanAtom]
        icases Hhd with ⟨%v_new, %shr_new, Hrb, Hps, Hpm⟩
        have hgb_eq : giveBackDataTy [r] τ = dty := by simp [giveBackDataTy, hgb]
        ihave Hpm_c : concreteProjMut γt r [(τ, v_new)] [hv] ∗
            ⌜List.Forall₂ DataValHasTy [hv] ([(τ, v_new)].map fun p => giveBackDataTy [r] p.1)⌝ $$ [Hpm]
        · iapply concreteProjMut_extract_dataValHasTy
          dsimp only [concreteProjMut]
          isplitl [Hpm]; · iexact Hpm
          ipureintro; trivial
        icases Hpm_c with ⟨Hpm_c', %hfa_c⟩
        have hdef : concreteProjMut (GF := GF) γt r [(τ, v_new)] [hv] ⊢
            iprop(ProjResMut γt [r] τ v_new hv ∗ ⌜True⌝) := by
          dsimp only [concreteProjMut]; iintro H; iexact H
        icases hdef $$ Hpm_c' with ⟨Hpm', _⟩
        cases hfa_c with
        | cons hdv _ =>
          dsimp only at hdv; rw [hgb_eq] at hdv
          isplitl [Hrb Hps Hpm' Htl']
          · isplitl [Hrb Hps Hpm']
            · iexists v_new, shr_new; iframe Hrb Hps Hpm'
            · iexact Htl'
          · ipureintro; exact .cons hdv hfa

private theorem concretePendingProjInputs_to_absPendingProjInputs_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List InitMutLeaf} {hvs : List DataVal},
      (∀ m ∈ ms, ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx.resBor m.ℓ_ext v shr) →
      concretePendingProjInputs (GF := GF) γt resBor r (ms.map fun m => (m.ℓ_pl, m.τ)) hvs ⊢
        absPendingProjInputs γt ctx (ms.map fun m => .pendingProjLoans m.ℓ_ext m.τ [r]) hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => by
    dsimp only [List.map, concretePendingProjInputs, absPendingProjInputs]
    iintro H; iexfalso; iexact H
  | m :: ms, hvs, hrb => by
    dsimp only [List.map, concretePendingProjInputs, absPendingProjInputs]
    cases hgb : giveBackDataTy? [r] m.τ with
    | none =>
      dsimp only [pendingProjLoanShrAtom, mkConcreteResCtx]
      iintro ⟨⟨%v_n, %shr_n, Hrb, Hps⟩, Htl⟩
      isplitl [Hrb Hps]
      · iexists v_n, shr_n
        isplitl [Hrb]; · iapply (hrb m (.head _)); iexact Hrb
        iexact Hps
      · iapply (concretePendingProjInputs_to_absPendingProjInputs_rp fun q hq => hrb q (.tail _ hq))
        iexact Htl
    | some _ =>
      cases hvs with
      | nil => iintro H; iexfalso; iexact H
      | cons hv hvs' =>
        dsimp only [pendingProjLoanAtom, mkConcreteResCtx]
        iintro ⟨⟨%v_n, %shr_n, Hrb, Hps, Hpm⟩, Htl⟩
        isplitl [Hrb Hps Hpm]
        · iexists v_n, shr_n
          isplitl [Hrb]; · iapply (hrb m (.head _)); iexact Hrb
          isplitl [Hps]; · iexact Hps
          iexact Hpm
        · iapply (concretePendingProjInputs_to_absPendingProjInputs_rp fun q hq => hrb q (.tail _ hq))
          iexact Htl

private theorem concretePendingProjShrInputs_to_absPendingProjShrInputs_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List InitMutLeaf},
      (∀ m ∈ ms, ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx.resBor m.ℓ_ext v shr) →
      concretePendingProjShrInputs (GF := GF) γt resBor r (ms.map fun m => (m.ℓ_pl, m.τ)) ⊢
        absPendingProjShrInputs γt ctx (ms.map fun m => .pendingProjLoans m.ℓ_ext m.τ [r])
  | [], _ => .rfl
  | m :: ms, hrb => by
    dsimp only [List.map, concretePendingProjShrInputs, absPendingProjShrInputs,
      pendingProjLoanShrAtom, mkConcreteResCtx]
    iintro ⟨⟨%v_n, %shr_n, Hrb, Hps⟩, Htl⟩
    isplitl [Hrb Hps]
    · iexists v_n, shr_n
      isplitl [Hrb]; · iapply (hrb m (.head _)); iexact Hrb
      iexact Hps
    · iapply (concretePendingProjShrInputs_to_absPendingProjShrInputs_rp fun q hq => hrb q (.tail _ hq))
      iexact Htl

private theorem absMutBorrowOutputs_to_remLinksRes_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {r : RegionVar} :
    ∀ {ls_mut : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx
          (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) hvs ⊢
        remLinksRes γt L S_sym r ls_mut hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => by
    dsimp only [List.filterMap_nil, absMutBorrowOutputsNested, remLinksRes]
    iintro H; iexfalso; iexact H
  | l :: ls, hvs, hmut => by
    obtain ⟨ℓ, τ, rfl, hnb⟩ := hmut l (.head _)
    have hnf : isNestedMutSlot τ = Bool.false := by
      cases τ <;> simp [isNestedMutSlot] at ⊢ hnb; all_goals simp_all
    cases hvs with
    | nil =>
      dsimp only [List.filterMap_cons, absMutBorrowOutputsNested, remLinksRes, InternalLink.dataTy]
      iintro H; iexfalso; iexact H
    | cons hv hvs' =>
      dsimp only [List.filterMap_cons, absMutBorrowOutputsNested, remLinksRes,
        InternalLink.dataTy, remLinkAtom]
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]; · iexact Hhd
      iapply (absMutBorrowOutputs_to_remLinksRes_rp fun q hq => hmut q (.tail _ hq))
      iexact Htl

private theorem absProjOutputs_to_remLinksRes_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls_sym : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) →
      (∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true) →
      absProjMutOutputs (GF := GF) γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) hvs ∗
        absProjShrOutputs γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) ⊢
        remLinksRes γt L S_sym r ls_sym hvs
  | [], [], _, _ => by
    dsimp only [List.filterMap_nil, absProjMutOutputs, absProjShrOutputs, remLinksRes]
    iintro ⟨_, _⟩; ipureintro; trivial
  | [], _ :: _, _, _ => by
    dsimp only [List.filterMap_nil, absProjMutOutputs]
    iintro ⟨H, _⟩; iexfalso; iexact H
  | l :: ls, hvs, hsym, hvalid => by
    obtain ⟨σ, τ, rfl⟩ := hsym l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    cases hvs with
    | nil =>
      dsimp only [List.filterMap_cons, absProjMutOutputs]
      rw [hdty]
      iintro ⟨H, _⟩; iexfalso; iexact H
    | cons hv hvs' =>
      dsimp only [List.filterMap_cons, absProjMutOutputs, absProjShrOutputs,
        remLinksRes, InternalLink.dataTy, remLinkAtom]
      rw [hdty]
      iintro ⟨⟨Hpm, Hpm_tl⟩, ⟨Hps, Hps_tl⟩⟩
      isplitl [Hpm Hps]
      · isplitl [Hpm]; · iexact Hpm
        iexact Hps
      · iapply (absProjOutputs_to_remLinksRes_rp
          (fun q hq => hsym q (.tail _ hq)) (fun q hq => hvalid q (.tail _ hq)))
        isplitl [Hpm_tl]; · iexact Hpm_tl
        iexact Hps_tl

private theorem absChildOutInputs_eq_bigSepL_of_childTys_nil_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId : AbsId} :
    ∀ {cids : List AbsId},
      (∀ cid ∈ cids, ctx.edgeChildTys cid consId = []) →
      ([∗list] cid ∈ cids, ctx.remAbs cid consId []) ⊢ absChildOutInputs ctx consId cids []
  | [], _ => by dsimp only [absChildOutInputs]; iintro _; ipureintro; trivial
  | cid :: cids, hnil => by
    have h0 := hnil cid (.head _)
    dsimp only [absChildOutInputs]
    rw [h0, List.length_nil, List.take_zero, List.drop_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    isplitl [Hhd]; · iexact Hhd
    iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil_rp fun q hq => hnil q (.tail _ hq))
    iexact Htl

private theorem absChildOutShrInputs_iff_bigSepL_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId : AbsId} :
    ∀ {cids : List AbsId},
      absChildOutShrInputs ctx consId cids ⊣⊢ [∗list] cid ∈ cids, ctx.remAbsShr cid consId
  | [] => by dsimp only [absChildOutShrInputs]; exact BI.BigSepL.bigSepL_nil.symm
  | cid :: cids => by
    dsimp only [absChildOutShrInputs]
    refine .trans ?_ BI.BigSepL.bigSepL_cons.symm
    exact BI.sep_congr .rfl absChildOutShrInputs_iff_bigSepL_rp

private theorem absPendingProjShrOutputs_to_concrete_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List RetMutLeaf},
      (∀ m ∈ ms, ∀ v shr hv, resLoan (L m.ℓ_ret) v shr hv ⊢ ctx.resLoan m.ℓ_ret v shr hv) →
      absPendingProjShrOutputs (GF := GF) γt E ctx
          (ms.map fun m => .pendingProjBorrows m.ℓ_ret m.τ [r]) ⊢
        concretePendingProjShrOutputs γt E resLoan r (ms.map fun m => (L m.ℓ_ret, m.τ))
  | [], _ => .rfl
  | m :: ms, hrl => by
    dsimp only [List.map, absPendingProjShrOutputs, concretePendingProjShrOutputs,
      pendingProjBorrowShrAtom, mkConcreteResCtx]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iintro %v_gb %shr_gb %hv_gb Hres
      ihave Hres' := hrl m (.head _) v_gb shr_gb hv_gb $$ Hres
      iapply Hhd $$ %v_gb %shr_gb %hv_gb Hres'
    · iapply (absPendingProjShrOutputs_to_concrete_rp fun q hq => hrl q (.tail _ hq))
      iexact Htl

private theorem absPendingProjOutputs_append_emp_tail_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₀ ++ ps₁) hvs =
        absPendingProjOutputs γt M ctx inTable ps₀ hvs
  | [], ps₁, hvs, hnp => by
    cases hvs with
    | nil =>
      simp only [List.nil_append]
      induction ps₁ with
      | nil => rfl
      | cons p ps ih =>
        have hp := hnp p (.head _)
        cases p with
        | pendingProjBorrows _ _ _ => simp [AbsProj.isPendingProjBorrows] at hp
        | _ => exact ih (fun q hq => hnp q (.tail _ hq))
    | cons hv hvs' =>
      simp only [List.nil_append]
      induction ps₁ with
      | nil => rfl
      | cons p ps ih =>
        have hp := hnp p (.head _)
        cases p with
        | pendingProjBorrows _ _ _ => simp [AbsProj.isPendingProjBorrows] at hp
        | _ => exact ih (fun q hq => hnp q (.tail _ hq))
  | .pendingProjBorrows ℓ τ R :: ps₀, ps₁, hvs, hnp => by
    simp only [List.cons_append, absPendingProjOutputs]
    cases giveBackDataTy? R τ with
    | none =>
      exact congrArg (fun q => iprop(_ ∗ q))
        (absPendingProjOutputs_append_emp_tail_rp (ps₀ := ps₀) (ps₁ := ps₁) (hvs := hvs) hnp)
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv hvs' =>
        exact congrArg (fun q => iprop(_ ∗ q))
          (absPendingProjOutputs_append_emp_tail_rp (ps₀ := ps₀) (ps₁ := ps₁) (hvs := hvs') hnp)
  | .projLoans _ _ _ :: ps₀, ps₁, hvs, hnp
  | .projBorrows _ _ _ :: ps₀, ps₁, hvs, hnp
  | .pendingProjLoans _ _ _ :: ps₀, ps₁, hvs, hnp =>
    absPendingProjOutputs_append_emp_tail_rp (ps₀ := ps₀) (ps₁ := ps₁) (hvs := hvs) hnp

private theorem absPendingProjOutputs_to_concrete_rp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} {inTable : List ((SlotKey × DataTy) × DataVal)}
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂) :
    ∀ {ms : List RetMutLeaf} {childHVs retHVs : List DataVal},
      (∀ m ∈ ms, ∀ v shr hv, resLoan (L m.ℓ_ret) v shr hv ⊢ ctx.resLoan m.ℓ_ret v shr hv) →
      childHVs.length = ((ms.map fun m => (L m.ℓ_ret, m.τ)).filterMap fun p => giveBackDataTy? [r] p.2).length →
      absPendingProjOutputs (GF := GF) γt E ctx inTable
          (ms.map fun m => .pendingProjBorrows m.ℓ_ret m.τ [r]) retHVs ⊢
        concretePendingProjOutputs γt E resLoan r childHVs
          (ms.map fun m => (L m.ℓ_ret, m.τ)) retHVs
  | [], childHVs, [], _, hcl => by
    cases childHVs with
    | nil => exact .rfl
    | cons _ _ => simp at hcl
  | [], _, _ :: _, _, _ => by
    dsimp only [List.map, absPendingProjOutputs]
    iintro H; iexfalso; iexact H
  | m :: ms, childHVs, retHVs, hrl, hcl => by
    dsimp only [List.map, absPendingProjOutputs]
    cases hgb : giveBackDataTy? [r] m.τ with
    | none =>
      have hconc_none : concretePendingProjOutputs (GF := GF) γt E resLoan r childHVs
          ((L m.ℓ_ret, m.τ) :: ms.map fun q => (L q.ℓ_ret, q.τ)) retHVs =
          iprop(pendingProjBorrowShrAtom γt E (mkConcreteResCtx (fun _ _ _ => iprop(emp)) resLoan)
            (L m.ℓ_ret) m.τ [r] ∗
            concretePendingProjOutputs γt E resLoan r childHVs
              (ms.map fun q => (L q.ℓ_ret, q.τ)) retHVs) := by
        cases childHVs <;> cases retHVs <;> simp [concretePendingProjOutputs, hgb]
      rw [hconc_none]
      dsimp only [pendingProjBorrowShrAtom, mkConcreteResCtx]
      have hcl' : childHVs.length =
          ((ms.map fun q => (L q.ℓ_ret, q.τ)).filterMap fun p => giveBackDataTy? [r] p.2).length := by
        simpa [List.map, hgb] using hcl
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · iintro %v_gb %shr_gb %hv_gb Hres
        ihave Hres' := hrl m (.head _) v_gb shr_gb hv_gb $$ Hres
        iapply Hhd $$ %v_gb %shr_gb %hv_gb Hres'
      · iapply (absPendingProjOutputs_to_concrete_rp hresLoan_indep
          (fun q hq => hrl q (.tail _ hq)) hcl')
        iexact Htl
    | some dty =>
      cases retHVs with
      | nil =>
        iintro H; iexfalso; iexact H
      | cons hv_ret retHVs' =>
        cases childHVs with
        | nil => simp [List.map, hgb] at hcl
        | cons hv_in childHVs' =>
          dsimp only [concretePendingProjOutputs]
          rw [hgb]
          have hcl' : childHVs'.length =
              ((ms.map fun q => (L q.ℓ_ret, q.τ)).filterMap fun p => giveBackDataTy? [r] p.2).length := by
            simpa [List.map, hgb] using hcl
          iintro ⟨Hhd, Htl⟩
          isplitl [Hhd]
          · ihave Hhd' := pendingProjBorrowAtom_congr_hv_in (hv₂ := hv_in) hresLoan_indep $$ Hhd
            dsimp only [pendingProjBorrowAtom, mkConcreteResCtx]
            iintro %v_gb %shr_gb Hres
            ihave Hres' := hrl m (.head _) v_gb shr_gb hv_in $$ Hres
            iapply Hhd' $$ %v_gb %shr_gb Hres'
          · iapply (absPendingProjOutputs_to_concrete_rp hresLoan_indep
              (fun q hq => hrl q (.tail _ hq)) hcl')
            iexact Htl

end PipeRetHelpers

section Stage1bNestedRetPipe

/-- Generalized `pipe_entry_to_ConcreteAbsInterpPipeG` for nested-return Stage 1b calls
    with non-empty `A_ret_pipe_r` (`pendingBorrowsOut`) and non-zero `outerParents`
    child-out counts (`nChild = nPendOut`). -/
theorem pipe_entry_to_ConcreteAbsInterpPipeG_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {id_p : AbsId}
    {links_r ls_mut ls_sym : List InternalLink}
    {A_ret_pipe_r A_ext_pipe_r : List AbsProj}
    {outerWaits : List AbsId}
    {pipeEdgeOutTys : List (AbsId × List DataTy)}
    {edges : List (HandoffEdge GF)}
    {muts_ret : List RetMutLeaf}
    {muts : List InitMutLeaf}
    {pendingLoansIn pendingBorrowsOut : List (LLBC.Loan × Ty)}
    {outerParents : List (RegionVar × Nat)}
    {pipeInTys : List DataTy}
    {remTysLen nPendIn nRem : Nat}
    (hne_r : r ≠ staticRegion)
    (hlinks_eq : links_r = ls_mut ++ ls_sym)
    (hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false)
    (hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ)
    (hlinksValid : ∀ l ∈ links_r, (l.dataTy r).isSome = Bool.true)
    (hlinkTys : (links_r.filterMap (InternalLink.dataTy r)).length = remTysLen)
    (hpipe_ret : A_ret_pipe_r = (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => .pendingProjBorrows m.ℓ_ret m.τ [r])
    (hpend_out : pendingBorrowsOut = (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => (L m.ℓ_ret, m.τ))
    (hpipe_ext : A_ext_pipe_r = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => .pendingProjLoans m.ℓ_ext m.τ [r])
    (hpending_eq : pendingLoansIn = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => (m.ℓ_pl, m.τ))
    (hpending_tys : (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2) = pipeInTys)
    (hnPendIn : nPendIn = (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length)
    (hnRem : nRem = remTysLen)
    (hnChild_eq : (outerParents.map Prod.snd).sum =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length)
    (hresBor_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr)
    (hresLoan_in : ∀ m ∈ muts_ret, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr hv, resLoan (L m.ℓ_ret) v shr hv ⊢ ctx₁.resLoan m.ℓ_ret v shr hv)
    (hresLoan_indep₁ : ∀ ℓ v shr hv₁ hv₂, ctx₁.resLoan ℓ v shr hv₁ ⊢ ctx₁.resLoan ℓ v shr hv₂)
    (hrem_def : ∀ hvs, remAbs r hvs =
      iprop(remLinksRes (GF := GF) γt L S_sym r links_r hvs ∗
        absChildOutOutputs ctx₁ id_p (ctx₁.consumers id_p) [] ∗
        extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []))
    (hremShr_def : remAbsShr r =
      iprop(absChildOutShrOutputs ctx₁ id_p (ctx₁.consumers id_p) ∗
        extraShrEval (edgesExtraShrOuts edges id_p)))
    (hchild_nil : ∀ cid ∈ outerWaits, ctx₁.edgeChildTys cid id_p = [])
    (hpipe_child_nil : ctx₁.childTys id_p = [])
    (hchild_extract : ∀ cvs : List DataVal, cvs.length = (outerParents.map Prod.snd).sum →
      concreteChildEdgesIn outerChildEdge r outerParents cvs ⊢
        ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
        extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [])
    (hchild_shr_extract :
      ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ⊢
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗
        extraShrEval (edgesExtraShrIns edges id_p))
    (noPureShr : Bool := Bool.false) :
    let pipe_r : RegionAbs :=
      { absId := id_p, regions := [r], vals := links_r.flatMap InternalLink.pipeVals,
        projs := A_ret_pipe_r ++ A_ext_pipe_r ++ links_r.flatMap (InternalLink.pipeProjs r),
        waitsOn := outerWaits, edgeOutTys := pipeEdgeOutTys, noPureShr := noPureShr }
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ FracMap.empty FracMap.empty pipe_r
        (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
        (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_p = some v_back⌝ ∗
        ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge
          remAbsShr outerChildEdgeShr r
          pendingLoansIn outerParents pendingBorrowsOut remTysLen
          (normalizeBackIn pipeInTys (fun ins =>
            LeanDev.ITree.ITree.bind (v_back (ins.take nPendIn)) fun outs =>
              .ret (outs.drop nRem ++ outs.take nRem)))
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro pipe_r
  have hmut_valid : ∀ l ∈ ls_mut, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_left _ hl)
  have hsym_valid : ∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_right _ hl)
  have hpipe_vals : pipe_r.vals = ls_mut.filterMap (fun l => match l with
      | .mutLoan ℓ τ => some (Val.borrowMut ℓ (.ignored τ))
      | _ => none) := by
    dsimp only [pipe_r]; rw [hlinks_eq, List.flatMap_append]
    have h1 : (ls_sym.flatMap InternalLink.pipeVals) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; rfl
    rw [h1, List.append_nil]
    clear h1 hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.pipeVals, List.filterMap_cons, List.singleton_append,
        ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hbor_tys : regionAbsBorrowMutTys pipe_r = ls_mut.filterMap (fun l => match l with
      | .mutLoan ℓ τ => some (ℓ, τ)
      | _ => none) := by
    rw [regionAbsBorrowMutTys, hpipe_vals]
    clear hpipe_vals hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, activeBorrowMutTys, Val.ty, List.singleton_append,
        ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_projs : links_r.flatMap (InternalLink.pipeProjs r) =
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) := by
    rw [hlinks_eq, List.flatMap_append]
    have h1 : ls_mut.flatMap (InternalLink.pipeProjs r) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl, _⟩ := hmut_l l hl; rfl
    rw [h1, List.nil_append]
    clear h1 hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.pipeProjs, List.filterMap_cons, List.singleton_append]
      rw [ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hpipe_projs : pipe_r.projs = A_ret_pipe_r ++ A_ext_pipe_r ++
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) := by
    dsimp only [pipe_r]; rw [hsym_projs]
  have hno_loan_mut : regionAbsLoanMutTys pipe_r = [] := by
    dsimp only [regionAbsLoanMutTys]; rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [activeLoanMutTys, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hloansMutI_nil : pipe_r.loansMutI = [] := by
    dsimp only [RegionAbs.loansMutI]; rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys hno_loan_mut
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeLoansMutI, List.nil_append]
      exact ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))
  have hloansMutData_nil : pipe_r.vals.flatMap Val.activeLoansMutData = [] := by
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys hno_loan_mut hloansMutI_nil
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeLoansMutData, List.nil_append]
      exact ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))
  have hnumLoans : pipe_r.numLoansMut = 0 := by
    dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]; rw [hloansMutI_nil]; rfl
  have hprojLoans_nil : pipe_r.projLoansData = [] := by
    rw [RegionAbs.projLoansData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h0 : A_ret_pipe_r.filterMap AbsProj.projLoansSlotData? = [] := by
      rw [hpipe_ret]; induction muts_ret <;> simp_all [AbsProj.projLoansSlotData?]
    have h1 : A_ext_pipe_r.filterMap AbsProj.projLoansSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.projLoansSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap AbsProj.projLoansSlotData? = [] := by
      clear h0 h1 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h0, h1, h2]; rfl
  have hchildOut_nil : pipe_r.childOutSlotData ctx₁.edgeChildTys = [] := by
    dsimp only [RegionAbs.childOutSlotData, pipe_r]
    rw [List.flatMap_eq_nil_iff]
    intro cid hcid
    simp [hchild_nil cid hcid]
  have hpendIn_len : pipe_r.pendingProjLoansData.length = nPendIn := by
    rw [RegionAbs.pendingProjLoansData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h0 : A_ret_pipe_r.filterMap AbsProj.pendingProjLoansSlotData? = [] := by
      rw [hpipe_ret]; induction muts_ret <;> simp_all [AbsProj.pendingProjLoansSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap
        AbsProj.pendingProjLoansSlotData? = [] := by
      clear h0 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hlinks_eq
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h0, h2, List.nil_append, List.append_nil, hnPendIn, hpipe_ext, hpending_eq]
    clear h0 h2 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hlinks_eq
    induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
      cases giveBackDataTy? [r] m.τ
      · exact ih
      · dsimp only [List.length_cons]; exact congrArg Nat.succ ih
  have hallIn_len : (pipe_r.allInSlotData ctx₁.edgeChildTys).length = nPendIn := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData]
    rw [List.length_append, List.length_append, List.length_append, List.length_map,
      hloansMutData_nil, hprojLoans_nil, hchildOut_nil, hpendIn_len]
    simp
  have hmut_tys_len : (ls_mut.filterMap (InternalLink.dataTy r)).length = ls_mut.length := by
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [InternalLink.dataTy, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_tys_len : (ls_sym.filterMap (InternalLink.dataTy r)).length = ls_sym.length := by
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp [InternalLink.dataTy, hdty, ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hnumBor_eq : pipe_r.numBorrowsMut = ls_mut.length := by
    dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hmut_tys_len hsym_tys_len
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeBorrowsMutI, List.singleton_append, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq)))
  have hborrowsMutData_len : (pipe_r.vals.flatMap Val.activeBorrowsMutData).length = ls_mut.length := by
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hmut_tys_len hsym_tys_len
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeBorrowsMutData, List.singleton_append, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq)))
  have hprojBor_len : pipe_r.projBorrowsData.length = ls_sym.length := by
    rw [RegionAbs.projBorrowsData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h0 : A_ret_pipe_r.filterMap AbsProj.projBorrowsSlotData? = [] := by
      rw [hpipe_ret]; induction muts_ret <;> simp_all [AbsProj.projBorrowsSlotData?]
    have h1 : A_ext_pipe_r.filterMap AbsProj.projBorrowsSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.projBorrowsSlotData?]
    rw [h0, h1, List.nil_append, List.nil_append]
    clear h0 h1 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hmut_tys_len hsym_tys_len
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?, hdty, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq)))
  have hpendOut_len : pipe_r.pendingProjBorrowsData.length =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    rw [RegionAbs.pendingProjBorrowsData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h1 : A_ext_pipe_r.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.pendingProjBorrowsSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap
        AbsProj.pendingProjBorrowsSlotData? = [] := by
      clear h1 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hprojBor_len hmut_tys_len hsym_tys_len
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h1, h2, List.append_nil, List.append_nil, hpipe_ret, hpend_out]
    clear h1 h2 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hprojBor_len hmut_tys_len hsym_tys_len
    induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
      cases giveBackDataTy? [r] m.τ
      · exact ih
      · dsimp only [List.length_cons]; exact congrArg Nat.succ ih
  have hnumOut : pipe_r.numOutSlots = nRem := by
    rw [RegionAbs.numOutSlots_eq, hnumBor_eq, hnRem]
    change ls_mut.length + pipe_r.projBorrowsData.length = _
    rw [hprojBor_len, ← hmut_tys_len, ← hsym_tys_len, ← List.length_append,
      ← List.filterMap_append, ← hlinks_eq, hlinkTys]
  have hallOut_len : pipe_r.allOutSlotData.length =
      nRem + (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData]
    rw [List.length_append, List.length_append, List.length_map,
      hpendOut_len, hborrowsMutData_len, hprojBor_len, hnRem,
      ← hmut_tys_len, ← hsym_tys_len, ← List.length_append, ← List.filterMap_append, ← hlinks_eq, hlinkTys]
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hback, _, _, hex_in⟩, Hraw, Hpsh, Hpm, Hres, Hinterp⟩
  dsimp only [InterpAbsNested]
  icases Hinterp with ⟨_, Hfull⟩
  iexists v_back
  isplitl []
  · ipureintro; exact hback
  dsimp only [ConcreteAbsInterpPipeG]
  isplit
  · icases BI.and_elim_l $$ Hfull with Hshr_pure
    iintro %hpure Hpend_shr_in Hchild_shr
    have ⟨_, hpure_m⟩ := (Bool.and_eq_true _ _).mp hpure
    have hnp_f : noPureShr = Bool.false := by cases noPureShr <;> simp_all
    have hpshr_abs_nil : absProjShrInputs (GF := GF) γt S_sym pipe_r.projs = iprop(emp) := by
      rw [hpipe_projs]
      have hskip : ∀ ps, absProjShrInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ A_ext_pipe_r ++ ps) =
          absProjShrInputs γt S_sym ps := fun ps => by
        rw [List.append_assoc]
        have h1 : ∀ qs, absProjShrInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) =
            absProjShrInputs γt S_sym qs := fun qs => by
          rw [hpipe_ret]
          induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
          | nil => rfl
          | cons m ms ih => simp [absProjShrInputs, ih]
        rw [h1, hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrInputs, ih]
      rw [hskip]
      exact absProjShrInputs_nil_of_projBorrows_rp _ fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl
        cases hlm; exact ⟨σ, τ, rfl⟩
    have hpend_shr_in_ent : concretePendingProjShrInputs γt resBor r pendingLoansIn ⊢
        absPendingProjShrInputs γt ctx₁ pipe_r.projs := by
      rw [hpipe_projs, List.append_assoc]
      have hskip1 : ∀ qs, absPendingProjShrInputs (GF := GF) γt ctx₁ (A_ret_pipe_r ++ qs) =
          absPendingProjShrInputs γt ctx₁ qs := fun qs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absPendingProjShrInputs, ih]
      have hskip2 : ∀ qs, (∀ p ∈ qs, ∃ σ τ, p = .projBorrows σ τ [r]) →
          absPendingProjShrInputs (GF := GF) γt ctx₁ (A_ext_pipe_r ++ qs) =
            absPendingProjShrInputs γt ctx₁ A_ext_pipe_r := fun qs hqs => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil =>
          induction qs with
          | nil => rfl
          | cons q qs' ihq =>
            obtain ⟨σ, τ, rfl⟩ := hqs q (.head _)
            exact ihq fun x hx => hqs x (.tail _ hx)
        | cons m ms ihm =>
          simp only [List.map_cons, List.cons_append, absPendingProjShrInputs, ihm]
      rw [hskip1, hskip2 _ (fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, rfl⟩)]
      rw [hpending_eq, hpipe_ext]
      exact concretePendingProjShrInputs_to_absPendingProjShrInputs_rp fun m hm v shr =>
        have hm' := List.mem_filter.mp hm
        have hba := (Bool.and_eq_true _ _).mp hm'.2
        hresBor_eq m hm'.1 hba.1 hba.2 v shr
    ihave Hpend_shr_abs : absPendingProjShrInputs γt ctx₁ pipe_r.projs $$ [Hpend_shr_in]
    · iapply hpend_shr_in_ent; iexact Hpend_shr_in
    have hshr_emp : (emp : IProp GF) ⊢ shrTokBag γt L S FracMap.empty [] := by
      iintro _; dsimp only [shrTokBag]; ipureintro; trivial
    ihave ⟨Hrem_waits_shr, Hex_shr_in⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗ extraShrEval (edgesExtraShrIns edges id_p) $$ [Hchild_shr]
    · iapply hchild_shr_extract; iexact Hchild_shr
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ pipe_r.absId pipe_r.waitsOn $$ [Hrem_waits_shr]
    · iapply absChildOutShrInputs_iff_bigSepL_rp.mpr; iexact Hrem_waits_shr
    let emp_ls : List Loan := []
    imod Hshr_pure $$ %⟨hpure_m, hnp_f⟩ %emp_ls %⟨.nil, fun ℓ hq => by simp [FracMap.empty] at hq⟩
      [] Hraw Hpsh [] Hpend_shr_abs Hch_shr_abs Hex_shr_in with
        ⟨%ls_out, _, _Hshr_out, _Hpso, Hpend_shr_out, Hrem_shr_out, Hextra_shr_out⟩
    · iapply hshr_emp; ipureintro; trivial
    · rw [hpshr_abs_nil]; ipureintro; trivial
    · have hpend_shr_out_eq : absPendingProjShrOutputs (GF := GF) γt E ctx₁ pipe_r.projs =
          absPendingProjShrOutputs γt E ctx₁ A_ret_pipe_r := by
        rw [hpipe_projs, List.append_assoc]
        have htail_emp : absPendingProjShrOutputs (GF := GF) γt E ctx₁
            (A_ext_pipe_r ++ ls_sym.filterMap fun l => match l with
              | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) = iprop(emp) := by
          have h1 : ∀ qs, absPendingProjShrOutputs (GF := GF) γt E ctx₁ (A_ext_pipe_r ++ qs) =
              absPendingProjShrOutputs γt E ctx₁ qs := fun qs => by
            rw [hpipe_ext]
            induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
            | nil => rfl
            | cons m ms ih => simp [absPendingProjShrOutputs, ih]
          rw [h1]
          clear h1 hlinks_eq hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut
            hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hchildOut_nil hpendIn_len
            hallIn_len hmut_tys_len hsym_tys_len hnumBor_eq hborrowsMutData_len hprojBor_len
            hpendOut_len hnumOut hallOut_len
          induction ls_sym with
          | nil => rfl
          | cons l ls ih =>
            obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
            simp only [List.filterMap_cons, absPendingProjShrOutputs]
            exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
        have happ : ∀ ps₁ ps₂, absPendingProjShrOutputs (GF := GF) γt E ctx₁ ps₂ = iprop(emp) →
            absPendingProjShrOutputs γt E ctx₁ (ps₁ ++ ps₂) = absPendingProjShrOutputs γt E ctx₁ ps₁ := by
          intro ps₁ ps₂ h₂
          induction ps₁ with
          | nil => simp [h₂]; rfl
          | cons p ps ih =>
            cases p <;> simp [absPendingProjShrOutputs, ih]
        exact happ _ _ htail_emp
      irevert Hpend_shr_out
      rw [hpend_shr_out_eq, hpipe_ret, hpend_out]
      iintro Hpend_shr_out
      imodintro
      isplitl [Hpend_shr_out]
      · iapply (absPendingProjShrOutputs_to_concrete_rp (L := L) fun m hm v shr hv =>
          have hm' := List.mem_filter.mp hm
          have hba := (Bool.and_eq_true _ _).mp hm'.2
          hresLoan_in m hm'.1 hba.1 hba.2 v shr hv)
        iexact Hpend_shr_out
      · rw [hremShr_def]
        isplitl [Hrem_shr_out]
        · iexact Hrem_shr_out
        · iexact Hextra_shr_out
  · icases BI.and_elim_r $$ Hfull with Hrun
    iintro %pipeIns %Φ_fail %Ψ %hlen_p Hwp_norm Hpend Hchild Hchild_shr
    irevert Hpend Hchild
    rw [← hnPendIn]
    iintro Hpend Hchild
    have hpipeInTys_len : pipeInTys.length = nPendIn := by
      rw [← hpending_tys, ← hnPendIn]
    have hlen_take : (pipeIns.take nPendIn).length = nPendIn := by
      rw [List.length_take]; omega
    have hlen_drop : (pipeIns.drop nPendIn).length = (outerParents.map Prod.snd).sum := by
      rw [List.length_drop]; omega
    icases concretePendingProjInputs_extract_dataValHasTy_rp γt resBor r $$ Hpend with ⟨Hpend', %hfa_in⟩
    rw [hpending_tys] at hfa_in
    have hfa_in' : List.Forall₂ DataValHasTy (pipeIns.take pipeInTys.length) pipeInTys := by
      rw [hpipeInTys_len]; exact hfa_in
    irevert Hwp_norm
    rw [normalizeBackIn_take_of_forall2 _ hfa_in', hpipeInTys_len, List.take_take, Nat.min_self]
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iintro Hwp
    ihave ⟨Hrem_waits, Hex_in_out⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗ extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] $$ [Hchild]
    · iapply (hchild_extract (pipeIns.drop nPendIn) hlen_drop)
      iexact Hchild
    ihave Hch_abs : absChildOutInputs ctx₁ pipe_r.absId pipe_r.waitsOn
        ((pipeIns.take nPendIn).drop (pipe_r.numInSlots + pipe_r.pendingProjLoansData.length)) $$ [Hrem_waits]
    · have hnumIn : pipe_r.numInSlots = 0 := by
        rw [RegionAbs.numInSlots_eq, hnumLoans]
        change 0 + pipe_r.projLoansData.length = 0
        rw [hprojLoans_nil]; rfl
      rw [hnumIn, Nat.zero_add, hpendIn_len, List.drop_of_length_le (Nat.le_of_eq hlen_take)]
      iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil_rp hchild_nil)
      iexact Hrem_waits
    ihave ⟨Hrem_waits_shr, Hex_shr_in⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗ extraShrEval (edgesExtraShrIns edges id_p) $$ [Hchild_shr]
    · iapply hchild_shr_extract; iexact Hchild_shr
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ pipe_r.absId pipe_r.waitsOn $$ [Hrem_waits_shr]
    · iapply absChildOutShrInputs_iff_bigSepL_rp.mpr; iexact Hrem_waits_shr
    ihave Hex_in : extraInsEval ctx₁ id_p (edgesExtraIns edges id_p)
        (appliedTable ++ (pipe_r.allInSlotData ctx₁.edgeChildTys).zip (pipeIns.take nPendIn)) $$ [Hex_in_out]
    · iapply (extraInsEval_eq_extraOutsEval_of_childTys_nil _ fun p hp =>
        hchild_nil p.1 (hex_in p hp)).mpr
      iexact Hex_in_out
    have hno_pend_shr : absProjShrInputs (GF := GF) γt S_sym pipe_r.projs = iprop(emp) := by
      rw [hpipe_projs, List.append_assoc]
      have h1 : ∀ qs, absProjShrInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) =
          absProjShrInputs γt S_sym qs := fun qs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrInputs, ih]
      have h2 : ∀ qs, absProjShrInputs (GF := GF) γt S_sym (A_ext_pipe_r ++ qs) =
          absProjShrInputs γt S_sym qs := fun qs => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrInputs, ih]
      rw [h1, h2]
      exact absProjShrInputs_nil_of_projBorrows_rp _ fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl
        cases hlm; exact ⟨σ, τ, rfl⟩
    have hpend_in' : concretePendingProjInputs γt resBor r pendingLoansIn (pipeIns.take nPendIn) ⊢
        absPendingProjInputs γt ctx₁ pipe_r.projs
          (((pipeIns.take nPendIn).drop pipe_r.numInSlots).take pipe_r.pendingProjLoansData.length) := by
      have hnumIn : pipe_r.numInSlots = 0 := by
        rw [RegionAbs.numInSlots_eq, hnumLoans]
        change 0 + pipe_r.projLoansData.length = 0
        rw [hprojLoans_nil]; rfl
      rw [hnumIn, List.drop_zero, hpendIn_len, List.take_of_length_le (Nat.le_of_eq hlen_take)]
      rw [hpipe_projs, List.append_assoc]
      have hskip_ret : ∀ ps vs, absPendingProjInputs (GF := GF) γt ctx₁ (A_ret_pipe_r ++ ps) vs =
          absPendingProjInputs γt ctx₁ ps vs := fun ps vs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absPendingProjInputs, ih]
      have hskip_b : ∀ ps, (∀ p ∈ ps, ∃ σ τ, p = .projBorrows σ τ [r]) →
          ∀ vs, absPendingProjInputs (GF := GF) γt ctx₁ (A_ext_pipe_r ++ ps) vs =
            absPendingProjInputs γt ctx₁ A_ext_pipe_r vs := fun ps hps vs => by
        rw [hpipe_ext]
        clear hnumIn hskip_ret
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) generalizing vs with
        | nil =>
          induction ps generalizing vs with
          | nil => rfl
          | cons p ps ihp =>
            obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
            exact ihp (fun q hq => hps q (.tail _ hq)) vs
        | cons m ms ihm =>
          simp only [List.map_cons, List.cons_append, absPendingProjInputs]
          cases giveBackDataTy? [r] m.τ <;> dsimp only
          · rw [ihm]
          · cases vs with
            | nil => rfl
            | cons v vs' => dsimp only; rw [ihm vs']
      rw [hskip_ret, hskip_b _ (fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, rfl⟩)]
      rw [hpending_eq, hpipe_ext]
      exact concretePendingProjInputs_to_absPendingProjInputs_rp fun m hm v shr =>
        have hm' := List.mem_filter.mp hm
        have hba := (Bool.and_eq_true _ _).mp hm'.2
        hresBor_eq m hm'.1 hba.1 hba.2 v shr
    ihave Hpend_abs : absPendingProjInputs γt ctx₁ pipe_r.projs
        (((pipeIns.take nPendIn).drop pipe_r.numInSlots).take pipe_r.pendingProjLoansData.length) $$ [Hpend']
    · iapply hpend_in'; iexact Hpend'
    have hmut_nil : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys pipe_r)
        ((pipeIns.take nPendIn).take pipe_r.numLoansMut) [] = iprop(emp) := by
      rw [hno_loan_mut, hnumLoans, List.take_zero]; rfl
    have hpmut_nil : absProjMutInputs (GF := GF) γt S_sym pipe_r.projs
        (((pipeIns.take nPendIn).drop pipe_r.numLoansMut).take pipe_r.projLoansData.length) = iprop(emp) := by
      rw [hprojLoans_nil, List.length_nil, List.take_zero]
      rw [hpipe_projs, List.append_assoc]
      have h0 : ∀ qs, absProjMutInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) [] =
          absProjMutInputs γt S_sym qs [] := fun qs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutInputs, ih]
      have h1 : ∀ qs, absProjMutInputs (GF := GF) γt S_sym (A_ext_pipe_r ++ qs) [] =
          absProjMutInputs γt S_sym qs [] := fun qs => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutInputs, ih]
      rw [h0, h1]
      exact absProjMutInputs_nil_of_projBorrows_rp fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, [r], rfl⟩
    have hshr_emp : (emp : IProp GF) ⊢ shrTokBag γt L S FracMap.empty [] := by
      iintro _; dsimp only [shrTokBag]; ipureintro; trivial
    let emp_nis : List (LLBC.Val × ShrList) := []
    let emp_ls : List Loan := []
    imod Hrun $$ %(pipeIns.take nPendIn) %emp_nis %Φ_fail
      %(fun outs => LeanDev.ITree.Iris.wpMWithFail E Φ_fail (.ret (outs.drop nRem ++ outs.take nRem)) Ψ)
      %emp_ls %⟨hlen_take.trans hallIn_len.symm, .nil, fun ℓ hq => by simp [FracMap.empty] at hq⟩
      Hwp [] [] Hpend_abs Hch_abs Hch_shr_abs Hpm Hres Hex_in Hex_shr_in [] Hraw Hpsh [] with
      ⟨%outs, %ls_out, %⟨hallOut_eq, _, _⟩, Hwp_ret, Hbm, Hpout, Hpend_out, _Hres_out,
        Hrem_out, Hrem_shr_out, _Hshr_out, Hpso, Hextra_out, Hextra_shr_out⟩
    · rw [hmut_nil]; ipureintro; trivial
    · rw [hpmut_nil]; ipureintro; trivial
    · iapply hshr_emp; ipureintro; trivial
    · rw [hno_pend_shr]; ipureintro; trivial
    · let nPendOut := (pendingBorrowsOut.filterMap fun p => giveBackDataTy? [r] p.2).length
      have hlen_outs : outs.length = nRem + nPendOut := by
        rw [hallOut_eq, hpipe_child_nil, List.length_nil, Nat.add_zero, hallOut_len]
      have htake_all : outs.take pipe_r.allOutSlotData.length = outs :=
        List.take_of_length_le (by rw [hallOut_eq, hpipe_child_nil]; simp)
      have hdrop_all : outs.drop pipe_r.allOutSlotData.length = [] :=
        List.drop_of_length_le (by rw [hallOut_eq, hpipe_child_nil]; simp)
      have htake_rem : (outs.drop nRem ++ outs.take nRem).take nPendOut = outs.drop nRem := by
        have hdn : (outs.drop nRem).length = nPendOut := by rw [List.length_drop, hlen_outs]; omega
        rw [List.take_append_of_le_length (Nat.le_of_eq hdn.symm),
          List.take_of_length_le (Nat.le_of_eq hdn)]
      have hdrop_rem : (outs.drop nRem ++ outs.take nRem).drop nPendOut = outs.take nRem := by
        have hdn : (outs.drop nRem).length = nPendOut := by rw [List.length_drop, hlen_outs]; omega
        rw [List.drop_append_of_le_length (Nat.le_of_eq hdn.symm),
          List.drop_of_length_le (Nat.le_of_eq hdn), List.nil_append]
      irevert Hwp_ret
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro HΨ_fupd
      imod HΨ_fupd with HΨ
      irevert Hbm Hpout Hpend_out Hrem_out Hextra_out
      rw [htake_all, hdrop_all, hnumOut]
      iintro Hbm Hpout Hpend_out Hrem_out Hextra_out
      have hp_take1 : outs.take pipe_r.numBorrowsMut =
          (outs.take nRem).take (ls_mut.filterMap (InternalLink.dataTy r)).length := by
        rw [List.take_take, hnumBor_eq, ← hmut_tys_len, Nat.min_eq_left (by
          rw [hnRem, ← hlinkTys, hlinks_eq, List.filterMap_append, List.length_append]
          exact Nat.le_add_right _ _)]
      have hp_drop1 : (outs.take nRem).drop pipe_r.numBorrowsMut =
          (outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length := by
        rw [hnumBor_eq, hmut_tys_len]
      irevert Hbm Hpout
      rw [hp_take1, hp_drop1]
      iintro Hbm Hpout
      ihave Hrem_mut : remLinksRes γt L S_sym r ls_mut
          ((outs.take nRem).take (ls_mut.filterMap (InternalLink.dataTy r)).length) $$ [Hbm]
      · irevert Hbm; rw [hbor_tys]; iintro Hbm
        iapply (absMutBorrowOutputs_to_remLinksRes_rp hmut_l)
        iexact Hbm
      have hskip_pout : ∀ ps, absProjMutOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ A_ext_pipe_r ++ ps)
            ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) =
          absProjMutOutputs γt S_sym ps
            ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) := fun ps => by
        rw [List.append_assoc]
        have h0 : ∀ qs, absProjMutOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs)
              ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) =
            absProjMutOutputs γt S_sym qs
              ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) := fun qs => by
          rw [hpipe_ret]
          induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
          | nil => rfl
          | cons m ms ih => simp [absProjMutOutputs, ih]
        rw [h0, hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutOutputs, ih]
      have hskip_pshr : ∀ ps, absProjShrOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ A_ext_pipe_r ++ ps) =
          absProjShrOutputs γt S_sym ps := fun ps => by
        rw [List.append_assoc]
        have h0 : ∀ qs, absProjShrOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) =
            absProjShrOutputs γt S_sym qs := fun qs => by
          rw [hpipe_ret]
          induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
          | nil => rfl
          | cons m ms ih => simp [absProjShrOutputs, ih]
        rw [h0, hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrOutputs, ih]
      irevert Hpout Hpso
      rw [hpipe_projs, hskip_pout, hskip_pshr]
      iintro Hpout Hpso
      ihave Hrem_sym : remLinksRes γt L S_sym r ls_sym
          ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) $$ [Hpout Hpso]
      · iapply (absProjOutputs_to_remLinksRes_rp hsym_l hsym_valid)
        isplitl [Hpout]; · iexact Hpout
        iexact Hpso
      have hle_mut : (ls_mut.filterMap (InternalLink.dataTy r)).length ≤ (outs.take nRem).length := by
        rw [List.length_take, Nat.min_eq_left (by rw [hlen_outs]; exact Nat.le_add_right _ _),
          hnRem, ← hlinkTys, hlinks_eq, List.filterMap_append, List.length_append]
        exact Nat.le_add_right _ _
      ihave Hrem_all : remLinksRes γt L S_sym r links_r (outs.take nRem) $$ [Hrem_mut Hrem_sym]
      · rw [hlinks_eq]
        iapply (remLinksRes_append_rp γt L S_sym r hmut_valid hle_mut).mpr
        isplitl [Hrem_mut]; · iexact Hrem_mut
        iexact Hrem_sym
      have hpend_out_eq : absPendingProjOutputs (GF := GF) γt E ctx₁
            (appliedTable ++ (pipe_r.allInSlotData ctx₁.edgeChildTys).zip (pipeIns.take nPendIn))
            (A_ret_pipe_r ++ A_ext_pipe_r ++ ls_sym.filterMap fun l => match l with
              | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none)
            (outs.drop nRem) =
          absPendingProjOutputs γt E ctx₁
            (appliedTable ++ (pipe_r.allInSlotData ctx₁.edgeChildTys).zip (pipeIns.take nPendIn))
            A_ret_pipe_r (outs.drop nRem) := by
        rw [List.append_assoc]
        refine absPendingProjOutputs_append_emp_tail_rp ?_
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rw [hpipe_ext] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
        · obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp h2
          obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; rfl
      irevert Hpend_out
      rw [hpend_out_eq, hpipe_ret]
      iintro Hpend_out
      ihave Hpend_conc : concretePendingProjOutputs γt E resLoan r (pipeIns.drop nPendIn)
          pendingBorrowsOut ((outs.drop nRem ++ outs.take nRem).take nPendOut) $$ [Hpend_out]
      · rw [htake_rem, hpend_out]
        have hcl_drop : (pipeIns.drop nPendIn).length =
            (((muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
              fun m => (L m.ℓ_ret, m.τ)).filterMap fun p => giveBackDataTy? [r] p.2).length := by
          rw [hlen_drop, hnChild_eq, hpend_out]
        iapply (absPendingProjOutputs_to_concrete_rp (L := L) hresLoan_indep₁
          (fun m hm v shr hv =>
            have hm' := List.mem_filter.mp hm
            have hba := (Bool.and_eq_true _ _).mp hm'.2
            hresLoan_in m hm'.1 hba.1 hba.2 v shr hv)
          hcl_drop)
        iexact Hpend_out
      imodintro
      iexists (outs.drop nRem ++ outs.take nRem)
      isplitl []
      · ipureintro
        rw [List.length_append, List.length_drop, List.length_take, hlen_outs]
        change (nRem + nPendOut - nRem) + min nRem (nRem + nPendOut) = nPendOut + remTysLen
        rw [hnRem]; omega
      isplitl [HΨ]; · iexact HΨ
      isplitl [Hpend_conc]; · iexact Hpend_conc
      isplitl [Hrem_all Hrem_out Hextra_out]
      · rw [hdrop_rem, hrem_def (outs.take nRem)]
        isplitl [Hrem_all]; · iexact Hrem_all
        isplitl [Hrem_out]; · iexact Hrem_out
        iexact Hextra_out
      · rw [hremShr_def]
        isplitl [Hrem_shr_out]; · iexact Hrem_shr_out
        iexact Hextra_shr_out

end Stage1bNestedRetPipe

end LeanDev.LLBCSharp.IrisWP
