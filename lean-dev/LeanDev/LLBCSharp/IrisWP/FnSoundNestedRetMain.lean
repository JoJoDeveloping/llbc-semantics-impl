import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedGuards

/-!
# Stage 1b Nested-Return `main_r` Adapter (`FnSoundNestedRetMain`)

Companion module to `FnSoundNestedTop` generalizing `main_entry_to_ConcreteAbsInterpMainNestedG`
to `main_entry_to_ConcreteAbsInterpMainNestedG_ret`, removing:
- `hlinks_align` (via `permMainIns` slot permutation),
- `hlinks_sym_pure` (via `hlinks_shr_in` under `pureShrM GF Eff = Bool.true`), and
- global `hmut_ret_noBor` (weakened to `hmut_ret_noBor_r` for region `r`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Input Slot Permutation `permMainIns` -/

/-- Permutes `ConcreteAbsInterpMainNestedG` input ordering `[loans, projMutIn, rem_mut, rem_sym]`
    into `main_r.allInSlotData` ordering `[loans, rem_mut, projMutIn, rem_sym]`. -/
def permMainIns (nL nP nLM : Nat) (ins : List DataVal) : List DataVal :=
  ins.take nL ++ (ins.drop (nL + nP)).take nLM ++ (ins.drop nL).take nP ++ (ins.drop (nL + nP)).drop nLM

private theorem permMainIns_eq {nL nP nLM nLS : Nat} {ins : List DataVal}
    (_hlen : ins.length = nL + nP + (nLM + nLS)) :
    permMainIns nL nP nLM ins =
      ins.take nL ++ (ins.drop (nL + nP)).take nLM ++
        ((ins.take (nL + nP)).drop nL ++ (ins.drop (nL + nP)).drop nLM) := by
  dsimp only [permMainIns]
  have hdrop : (ins.take (nL + nP)).drop nL = (ins.drop nL).take nP := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  simp only [List.append_assoc, hdrop]

private theorem permMainIns_length {nL nP nLM nLS : Nat} {ins : List DataVal}
    (hlen : ins.length = nL + nP + (nLM + nLS)) :
    (permMainIns nL nP nLM ins).length = ins.length := by
  rw [permMainIns_eq hlen]
  simp only [List.length_append, List.length_take, List.length_drop, hlen]
  omega

private theorem permMainIns_take_loans {nL nP nLM nLS : Nat} {ins : List DataVal}
    (hlen : ins.length = nL + nP + (nLM + nLS)) :
    (permMainIns nL nP nLM ins).take (nL + nLM) =
      ins.take nL ++ (ins.drop (nL + nP)).take nLM := by
  rw [permMainIns_eq hlen]
  have hlen1 : (ins.take nL ++ (ins.drop (nL + nP)).take nLM).length = nL + nLM := by
    simp only [List.length_append, List.length_take, List.length_drop, hlen]
    omega
  exact List.take_left' hlen1

private theorem permMainIns_drop_take_proj {nL nP nLM nLS : Nat} {ins : List DataVal}
    (hlen : ins.length = nL + nP + (nLM + nLS)) :
    ((permMainIns nL nP nLM ins).drop (nL + nLM)).take (nP + nLS) =
      (ins.take (nL + nP)).drop nL ++ (ins.drop (nL + nP)).drop nLM := by
  rw [permMainIns_eq hlen]
  have hlen1 : (ins.take nL ++ (ins.drop (nL + nP)).take nLM).length = nL + nLM := by
    simp only [List.length_append, List.length_take, List.length_drop, hlen]
    omega
  have hlen2 : ((ins.take (nL + nP)).drop nL ++ (ins.drop (nL + nP)).drop nLM).length = nP + nLS := by
    simp only [List.length_append, List.length_drop, List.length_take, hlen]
    omega
  rw [List.drop_left' hlen1, List.take_of_length_le (Nat.le_of_eq hlen2)]

/-! ## Section 2: Local Copies of Private Helpers from `FnSoundNestedTop` -/

private theorem absMutLoanInputs_id_map_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan)
    (xs : List (Loan × Ty)) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt id (xs.map fun p => (L p.1, p.2)) hvs ⊢
      absMutLoanInputs γt L xs hvs := by
  induction xs generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons p xs ih => cases hvs with | nil => exact .rfl | cons hv hvs => exact BI.sep_mono .rfl (ih hvs)

private theorem concreteAbsMutOutputs_eq_absMutBorrowOutputs_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      concreteAbsMutOutputs (GF := GF) γt slots hvs = absMutBorrowOutputs γt id slots hvs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [concreteAbsMutOutputs, absMutBorrowOutputs]
    exact congrArg _ (concreteAbsMutOutputs_eq_absMutBorrowOutputs_ret (slots := rest) (hvs := hvs))

private theorem absMutBorrowOutputs_map_eq_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {α : Type} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {k₁ : α → Loan} {k₂ : α → LLBC.Loan} {τ_fn : α → Ty} :
    ∀ {ms : List α} {hvs : List DataVal},
      (∀ m ∈ ms, L (k₁ m) = k₂ m) →
      absMutBorrowOutputs (GF := GF) γt L (ms.map fun m => (k₁ m, τ_fn m)) hvs ⊢
        absMutBorrowOutputs γt id (ms.map fun m => (k₂ m, τ_fn m)) hvs
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | m :: ms, hv :: hvs, h => by
    dsimp only [List.map, absMutBorrowOutputs]
    rw [h m (.head _)]
    exact BI.sep_mono .rfl (absMutBorrowOutputs_map_eq_ret fun x hx => h x (.tail _ hx))

private theorem absProjShrInputs_nil_of_projBorrows_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps : List AbsProj) (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projBorrows σ τ [r]) :
    absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
    exact ih fun q hq => hps q (.tail _ hq)

private theorem absProjMutOutputs_append_projLoans_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps₁ ps₂ : List AbsProj) (vs : List DataVal)
    (hps₁ : ∀ p ∈ ps₁, ∃ σ τ, p = AbsProj.projLoans σ τ [r]) :
    absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
      absProjMutOutputs γt S_sym ps₂ vs := by
  induction ps₁ with
  | nil => rfl
  | cons p ps₁ ih =>
    obtain ⟨σ, τ, rfl⟩ := hps₁ p (.head _)
    exact ih fun q hq => hps₁ q (.tail _ hq)

private theorem absPendingProjInputs_nil_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} {r : RegionVar}
    (ps : List AbsProj) (hvs : List DataVal)
    (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∨ p = AbsProj.projBorrows σ τ [r]) :
    absPendingProjInputs (GF := GF) γt ctx ps hvs = if hvs.isEmpty then iprop(emp) else iprop(False) := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases hps p (.head _) with ⟨σ, τ, hp | hp⟩ <;>
      · rw [hp]; simp only [absPendingProjInputs]; exact ih hvs fun q hq => hps q (.tail _ hq)

private theorem absPendingProjShrInputs_nil_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} {r : RegionVar}
    (ps : List AbsProj)
    (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∨ p = AbsProj.projBorrows σ τ [r]) :
    absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases hps p (.head _) with ⟨σ, τ, hp | hp⟩ <;>
      · rw [hp]; simp only [absPendingProjShrInputs]; exact ih fun q hq => hps q (.tail _ hq)

private theorem ownAbsEntryNested_extract_qreq_dom_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ∗
      ⌜∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ :=
  ownAbsEntryNested_extract_qreq_dom_static

private theorem remLinksRes_append_ret {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar) :
    ∀ {ls₀ ls₁ : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls₀, (l.dataTy r).isSome = Bool.true) →
      (ls₀.filterMap (InternalLink.dataTy r)).length ≤ hvs.length →
      remLinksRes (GF := GF) γt L S_sym r (ls₀ ++ ls₁) hvs ⊣⊢
        remLinksRes γt L S_sym r ls₀ (hvs.take (ls₀.filterMap (InternalLink.dataTy r)).length) ∗
          remLinksRes γt L S_sym r ls₁ (hvs.drop (ls₀.filterMap (InternalLink.dataTy r)).length)
  | [], _, _, _, _ => by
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
      exact (BI.sep_congr_right (remLinksRes_append_ret γt L S_sym r
        (fun q hq => hvalid q (.tail _ hq)) hlen')).trans BI.sep_assoc.symm

private theorem remLinksRes_to_absMutLoanInputsNested_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls_mut : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) →
      remLinksRes (GF := GF) γt L S_sym r ls_mut hvs ⊢
        absMutLoanInputsNested γt L
          (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) hvs []
  | [], [], _ => .rfl
  | [], _ :: _, _ => by
    dsimp only [List.filterMap_nil, absMutLoanInputsNested, remLinksRes]
    iintro H; iexfalso; iexact H
  | l :: ls, [], hmut => by
    obtain ⟨ℓ, τ, rfl, _⟩ := hmut l (.head _)
    dsimp only [remLinksRes, InternalLink.dataTy]
    iintro H; iexfalso; iexact H
  | l :: ls, hv :: hvs', hmut => by
    obtain ⟨ℓ, τ, rfl, hnb⟩ := hmut l (.head _)
    have hnf : isNestedMutSlot τ = Bool.false := by
      cases τ <;> simp [isNestedMutSlot] at ⊢ hnb; all_goals simp_all
    dsimp only [List.filterMap_cons, remLinksRes, InternalLink.dataTy, remLinkAtom,
      absMutLoanInputsNested]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iexact Hhd
    · iapply (remLinksRes_to_absMutLoanInputsNested_ret fun q hq => hmut q (.tail _ hq))
      iexact Htl

private theorem remLinksRes_to_absProjInputs_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls_sym : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) →
      (∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true) →
      remLinksRes (GF := GF) γt L S_sym r ls_sym hvs ⊢
        absProjMutInputs γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projLoans σ τ [r]) | _ => none) hvs ∗
        absProjShrInputs γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projLoans σ τ [r]) | _ => none)
  | [], [], _, _ => by
    dsimp only [List.filterMap_nil, absProjMutInputs, absProjShrInputs, remLinksRes]
    iintro _; isplitl [] <;> (ipureintro; trivial)
  | [], _ :: _, _, _ => by
    dsimp only [remLinksRes]; iintro H; iexfalso; iexact H
  | l :: ls, hvs, hsym, hvalid => by
    obtain ⟨σ, τ, rfl⟩ := hsym l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    cases hvs with
    | nil =>
      dsimp only [remLinksRes, InternalLink.dataTy]; rw [hdty]
      iintro H; iexfalso; iexact H
    | cons hv hvs' =>
      dsimp only [List.filterMap_cons, remLinksRes, InternalLink.dataTy, remLinkAtom,
        absProjMutInputs, absProjShrInputs]
      rw [hdty]
      iintro ⟨⟨Hpm, Hps⟩, Htl⟩
      icases remLinksRes_to_absProjInputs_ret
        (fun q hq => hsym q (.tail _ hq)) (fun q hq => hvalid q (.tail _ hq)) $$ Htl with ⟨Hpm_tl, Hps_tl⟩
      isplitl [Hpm Hpm_tl]
      · isplitl [Hpm]
        · iexact Hpm
        · iexact Hpm_tl
      · isplitl [Hps]
        · iexact Hps
        · iexact Hps_tl

private theorem absChildOutInputs_eq_bigSepL_of_childTys_nil_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId : AbsId} :
    ∀ {pids : List AbsId},
      (∀ pid ∈ pids, ctx.edgeChildTys pid consId = []) →
      ([∗list] pid ∈ pids, ctx.remAbs pid consId []) ⊢ absChildOutInputs ctx consId pids []
  | [], _ => by dsimp only [absChildOutInputs]; iintro _; ipureintro; trivial
  | pid :: pids, hnil => by
    have h0 := hnil pid (.head _)
    dsimp only [absChildOutInputs]
    rw [h0, List.length_nil, List.take_zero, List.drop_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iexact Hhd
    · iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil_ret fun q hq => hnil q (.tail _ hq))
      iexact Htl

private theorem absProjMutInputs_middle_projBorrows_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar} :
    ∀ (ps₁ ps₂ ps₃ : List AbsProj) (vs : List DataVal),
      (∀ p ∈ ps₂, ∃ σ τ, p = .projBorrows σ τ [r]) →
      absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ (ps₂ ++ ps₃)) vs =
        absProjMutInputs γt S_sym (ps₁ ++ ps₃) vs
  | [], ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.nil_append]
    induction ps₂ with
    | nil => rfl
    | cons p ps₂ ih =>
      obtain ⟨σ, τ, rfl⟩ := hps₂ p (.head _)
      exact ih (fun q hq => hps₂ q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.cons_append]
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjMutInputs]
      cases giveBackDataTy? R τ
      · exact absProjMutInputs_middle_projBorrows_ret ps₁ ps₂ ps₃ vs hps₂
      · cases vs with
        | nil => rfl
        | cons v vs' =>
          dsimp only
          rw [absProjMutInputs_middle_projBorrows_ret ps₁ ps₂ ps₃ vs' hps₂]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact absProjMutInputs_middle_projBorrows_ret ps₁ ps₂ ps₃ vs hps₂

private theorem absProjMutInputs_split_projLoans_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ : List AbsProj) (n : Nat) (hvs : List DataVal),
      (∀ p ∈ ps₁, ∃ σ τ R, p = .projLoans σ τ R) →
      (ps₁.filterMap AbsProj.projLoansSlotData?).length = n →
      n ≤ hvs.length →
      absProjMutInputs (GF := GF) γt S_sym ps₁ (hvs.take n) ∗
          absProjMutInputs γt S_sym ps₂ (hvs.drop n) ⊢
        absProjMutInputs γt S_sym (ps₁ ++ ps₂) hvs
  | [], ps₂, n, hvs, _, hn, _ => by
    dsimp only [List.filterMap, List.length] at hn
    subst hn
    dsimp only [List.take_zero, List.drop_zero, List.nil_append, absProjMutInputs]
    exact BI.emp_sep.1
  | p :: ps₁, ps₂, n, hvs, hp₁, hn, hle => by
    obtain ⟨σ, τ, R, rfl⟩ := hp₁ p (.head _)
    have hp₁' : ∀ q ∈ ps₁, ∃ σ τ R, q = .projLoans σ τ R := fun q hq => hp₁ q (List.mem_cons_of_mem _ hq)
    dsimp only [List.filterMap, AbsProj.projLoansSlotData?, List.cons_append, absProjMutInputs] at hn ⊢
    cases hgb : giveBackDataTy? R τ with
    | none =>
      rw [hgb] at hn
      dsimp only at hn ⊢
      exact absProjMutInputs_split_projLoans_ret ps₁ ps₂ n hvs hp₁' hn hle
    | some dty =>
      rw [hgb] at hn
      simp only [Option.map_some, List.length_cons] at hn
      subst hn
      cases hvs with
      | nil => simp at hle
      | cons hv hvs' =>
        simp only [List.take_succ_cons, List.drop_succ_cons]
        exact BI.sep_assoc.1.trans (BI.sep_mono .rfl (absProjMutInputs_split_projLoans_ret ps₁ ps₂ _ hvs' hp₁' rfl (Nat.le_of_succ_le_succ hle)))

private theorem absProjMutOutputs_append_projLoans_right_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ : List AbsProj) (vs : List DataVal),
      (∀ p ∈ ps₂, ∃ σ τ R, p = .projLoans σ τ R) →
      absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
        absProjMutOutputs γt S_sym ps₁ vs
  | [], ps₂, vs, hps₂ => by
    dsimp only [List.nil_append]
    induction ps₂ with
    | nil => rfl
    | cons p ps₂ ih =>
      obtain ⟨σ, τ, R, rfl⟩ := hps₂ p (.head _)
      exact ih (fun q hq => hps₂ q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, vs, hps₂ => by
    dsimp only [List.cons_append]
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjMutOutputs]
      cases giveBackDataTy? R τ
      · exact absProjMutOutputs_append_projLoans_right_ret ps₁ ps₂ vs hps₂
      · cases vs with
        | nil => rfl
        | cons v vs' =>
          dsimp only
          rw [absProjMutOutputs_append_projLoans_right_ret ps₁ ps₂ vs' hps₂]
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact absProjMutOutputs_append_projLoans_right_ret ps₁ ps₂ vs hps₂

private theorem absMutLoanInputsNested_append_noNested_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ (s₁ s₂ : List (Loan × Ty)) (hvs : List DataVal),
      (∀ p ∈ s₁, isNestedMutSlot p.2 = Bool.false) →
      (∀ p ∈ s₂, isNestedMutSlot p.2 = Bool.false) →
      s₁.length ≤ hvs.length →
      absMutLoanInputsNested (GF := GF) γt L s₁ (hvs.take s₁.length) [] ∗
          absMutLoanInputsNested γt L s₂ (hvs.drop s₁.length) [] ⊢
        absMutLoanInputsNested γt L (s₁ ++ s₂) hvs []
  | [], _, _, _, _, _ => by
    dsimp only [List.length_nil, List.take_zero, List.drop_zero, List.nil_append, absMutLoanInputsNested]
    exact BI.emp_sep.1
  | (ℓ, τ) :: s₁, s₂, hvs, h₁, h₂, hle => by
    cases hvs with
    | nil => simp at hle
    | cons hv hvs' =>
      have hn : isNestedMutSlot τ = Bool.false := h₁ (ℓ, τ) (.head _)
      dsimp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
        absMutLoanInputsNested]
      rw [hn]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact BI.sep_assoc.1.trans (BI.sep_mono .rfl (absMutLoanInputsNested_append_noNested_ret s₁ s₂ hvs'
        (fun q hq => h₁ q (List.mem_cons_of_mem _ hq)) h₂ (Nat.le_of_succ_le_succ hle)))

private theorem activeLoanMutTys_length_ret : ∀ (w : Val),
    (activeLoanMutTys w).length = (Val.activeLoansMutI w).length
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ | .loanMut _ _ => rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => activeLoanMutTys_length_ret v
  | .pair v₀ v₁ => by
    simp [activeLoanMutTys, Val.activeLoansMutI, activeLoanMutTys_length_ret v₀,
      activeLoanMutTys_length_ret v₁]

private theorem activeBorrowMutTys_length_ret : ∀ (w : Val),
    (activeBorrowMutTys w).length = (Val.activeBorrowsMutI w).length
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _
  | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ | .borrowMut _ _ => rfl
  | .left v _ | .right v _ | .loanShr _ v => activeBorrowMutTys_length_ret v
  | .pair v₀ v₁ => by
    simp [activeBorrowMutTys, Val.activeBorrowsMutI, activeBorrowMutTys_length_ret v₀,
      activeBorrowMutTys_length_ret v₁]

private theorem flatMap_activeLoanMutTys_length_ret (vs : List Val) :
    (vs.flatMap activeLoanMutTys).length = (vs.flatMap Val.activeLoansMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, activeLoanMutTys_length_ret, ih]

private theorem flatMap_activeBorrowMutTys_length_ret (vs : List Val) :
    (vs.flatMap activeBorrowMutTys).length = (vs.flatMap Val.activeBorrowsMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, activeBorrowMutTys_length_ret, ih]

private theorem flatMap_activeLoansMutData_length_ret (vs : List Val) :
    (vs.flatMap Val.activeLoansMutData).length = (vs.flatMap Val.activeLoansMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, Val.activeLoansMutData_length, ih]

private theorem flatMap_activeBorrowsMutData_length_ret (vs : List Val) :
    (vs.flatMap Val.activeBorrowsMutData).length = (vs.flatMap Val.activeBorrowsMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, Val.activeBorrowsMutData_length, ih]

private theorem rawShrTokBag_to_shrTokBag_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {shrs : List RetShrLeaf},
      (∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)) →
      (shrs.map RetShrLeaf.ℓ_ret).Nodup →
      rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
        shrTokBag γt L S (retShrFold shrs) (shrs.map RetShrLeaf.ℓ_ret)
  | [], _, _ => .rfl
  | e :: es, hLS, hnd => by
    obtain ⟨hne, hnd_tl⟩ := List.nodup_cons.mp hnd
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    dsimp only [List.map, rawShrTokBag, rawShrTok, shrTokBag]
    iintro ⟨⟨%a_pl, Htok, Haddr⟩, Htl⟩
    have hnone_tl : retShrFold es e.ℓ_ret = none := by
      rw [retShrFold_apply hnd_tl]
      have hf : es.find? (fun x => x.ℓ_ret == e.ℓ_ret) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [beq_iff_eq]; intro heq
        exact hne (heq ▸ List.mem_map_of_mem hx)
      simp [hf]
    have hhd : retShrFold (e :: es) e.ℓ_ret = some e.q.toShrFrac := by
      change FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) e.ℓ_ret = some e.q.toShrFrac
      simp [FracMap.add_apply, FracMap.single, hnone_tl, optQpAdd]
    ihave Htail := rawShrTokBag_to_shrTokBag_ret (fun x hx => hLS x (.tail _ hx)) hnd_tl $$ Htl
    isplitl [Htok Haddr]
    · rw [hhd]; dsimp only [optShrTok]; iexists a_pl, e.u_pl, e.hv
      rw [← hLe]; isplitl []; · ipureintro; exact hSe
      · iframe Htok Haddr
    · have hcongr : shrTokBag (GF := GF) γt L S (retShrFold (e :: es))
          (es.map RetShrLeaf.ℓ_ret) =
          shrTokBag γt L S (retShrFold es) (es.map RetShrLeaf.ℓ_ret) := by
        apply shrTokBag_congr_ns
        intro ℓ hmem
        have hne_e : ℓ ≠ e.ℓ_ret := fun heq => hne (heq ▸ hmem)
        change FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) ℓ = retShrFold es ℓ
        simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hne_e, optQpAdd]
      rw [hcongr]; iexact Htail

private theorem shrTokBag_to_rawShrTokBag_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {es : List InitShrLeaf},
      (∀ e ∈ es, e.ρ ≠ staticRegion) →
      (∀ e ∈ es, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv)) →
      (es.map InitShrLeaf.ℓ_ext).Nodup →
      shrTokBag (GF := GF) γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) ⊢
        rawShrTokBag γt (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl))
  | [], _, _, _ => .rfl
  | e :: es, hns, hLS, hnd => by
    obtain ⟨hne, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hns_e : e.ρ ≠ staticRegion := hns e (.head _)
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    dsimp only [List.map, rawShrTokBag, rawShrTok, shrTokBag]
    iintro ⟨Hhd, Htl⟩
    have hnone_tl : shrExtFullFold es e.ℓ_ext = none := by
      clear hnd_tl hLS hnd hns
      induction es with
      | nil => rfl
      | cons x xs ih =>
        have hmem : x.ℓ_ext ≠ e.ℓ_ext := fun heq => hne (by simp [heq])
        have hne' : e.ℓ_ext ∉ xs.map InitShrLeaf.ℓ_ext := fun hm => hne (by simp [hm])
        dsimp only [shrExtFullFold]
        split
        · exact ih hne'
        · simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hmem.symm, optQpAdd, ih hne']
    have hhd : shrExtFullFold (e :: es) e.ℓ_ext = some e.q.toShrFrac := by
      rw [shrExtFullFold_cons_of_ne_static hns_e]
      simp [FracMap.add_apply, FracMap.single, hnone_tl, optQpAdd]
    irevert Hhd; rw [hhd]; dsimp only [optShrTok]; iintro Hhd
    icases Hhd with ⟨%a_pl, %u_s, %hv_s, %hS_eq, Htok, Haddr⟩
    rw [hSe] at hS_eq; cases hS_eq
    have hcongr : shrTokBag (GF := GF) γt L S (shrExtFullFold (e :: es))
        (es.map InitShrLeaf.ℓ_ext) =
        shrTokBag γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) := by
      apply shrTokBag_congr_ns
      intro ℓ hmem
      have hne_e : ℓ ≠ e.ℓ_ext := fun heq => hne (heq ▸ hmem)
      rw [shrExtFullFold_cons_of_ne_static hns_e]
      simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hne_e, optQpAdd]
    irevert Htl; rw [hcongr]; iintro Htl
    isplitl [Htok Haddr]
    · rw [← hLe]; iexists a_pl; iframe Htok Haddr
    · iapply (shrTokBag_to_rawShrTokBag_ret (fun x hx => hns x (.tail _ hx))
        (fun x hx => hLS x (.tail _ hx)) hnd_tl)
      iexact Htl

private def mergeNodupLs_ret (xs ys : List Loan) : List Loan :=
  xs.foldr (fun x acc => if x ∈ acc then acc else x :: acc) ys

private theorem mem_mergeNodupLs_ret {x : Loan} {xs ys : List Loan} :
    x ∈ mergeNodupLs_ret xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [mergeNodupLs_ret]
  | cons a xs ih =>
    dsimp only [mergeNodupLs_ret, List.foldr_cons]
    change (x ∈ if a ∈ mergeNodupLs_ret xs ys then mergeNodupLs_ret xs ys else a :: mergeNodupLs_ret xs ys) ↔ _
    by_cases ha : a ∈ mergeNodupLs_ret xs ys
    · simp only [ha, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; exact h.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr
      · intro h; rcases h with (rfl | h1) | h2
        · exact ih.mp ha
        · exact Or.inl h1
        · exact Or.inr h2
    · simp only [ha, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | h1 | h2
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      · intro h; rcases h with (rfl | h1) | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)

private theorem mergeNodupLs_nodup_ret {xs ys : List Loan} (hy : ys.Nodup) :
    (mergeNodupLs_ret xs ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    dsimp only [mergeNodupLs_ret, List.foldr_cons]
    change (if a ∈ mergeNodupLs_ret xs ys then mergeNodupLs_ret xs ys else a :: mergeNodupLs_ret xs ys).Nodup
    by_cases ha : a ∈ mergeNodupLs_ret xs ys
    · simp only [ha, ↓reduceIte]; exact ih
    · simp only [ha, ↓reduceIte]; exact List.nodup_cons.mpr ⟨ha, ih⟩

private theorem shr_pool_in_split_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {f_pool_r q_req : FracMap} {r : RegionVar}
    (hne_r : r ≠ staticRegion)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      ((f_pool_r.add (retShrFold (shrs_ret.filter (·.ρ == r)))) ℓ)) :
    let shrs_ret_r := shrs_ret.filter (·.ρ == r)
    let ls_all := regionPoolInLs shrs_ret paramShrs_flat r
    shrTokBag (GF := GF) γt L S f_pool_r ls_all ∗
        rawShrTokBag γt (shrs_ret_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      shrTokBag γt L S q_req ls_all ∗
        shrTokBag γt L S ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ls_all := by
  intro shrs_ret_r ls_all
  have hnd_all : ls_all.Nodup := regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r
  have hnd_ret_r : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd_ret
  iintro ⟨Hpool, Hraw⟩
  ihave Hret_bag : shrTokBag γt L S (retShrFold shrs_ret_r) (shrs_ret_r.map RetShrLeaf.ℓ_ret) $$ [Hraw]
  · iapply (rawShrTokBag_to_shrTokBag_ret (fun e he => hLS_ret e (List.mem_filter.mp he).1) hnd_ret_r)
    iexact Hraw
  ihave Hret_all : shrTokBag γt L S (retShrFold shrs_ret_r) ls_all $$ [Hret_bag]
  · dsimp only [ls_all, regionPoolInLs]
    iapply (shrTokBag_subset (γt := γt) (L := L) (S := S) (f := retShrFold shrs_ret_r)
        (fun ℓ hℓ => List.mem_append_left _ hℓ) hnd_ret_r hnd_all
        (fun ℓ _ hnin => by
          cases h : retShrFold shrs_ret_r ℓ with
          | none => rfl
          | some q =>
            exfalso; apply hnin
            exact retShrFold_mem_ns (by rw [h]; rfl))).mp
    iexact Hret_bag
  ihave Hcomb : shrTokBag γt L S (f_pool_r.add (retShrFold shrs_ret_r)) ls_all $$ [Hpool Hret_all]
  · iapply (shrTokBag_add γt L S f_pool_r (retShrFold shrs_ret_r) ls_all).mpr
    isplitl [Hpool]
    · iexact Hpool
    · iexact Hret_all
  icases (shrTokBag_split_le γt L S hreq_le ls_all).mp $$ Hcomb with ⟨Hreq, Hrem⟩
  isplitl [Hreq]
  · iexact Hreq
  · iexact Hrem

private theorem shr_pool_out_collect_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {f_pool_r q_req f_out : FracMap} {r : RegionVar} {ls_out : List Loan}
    (hne_r : r ≠ staticRegion)
    (hLS_ext : ∀ e ∈ paramShrs_flat, e.ρ ≠ staticRegion → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hls_out : ls_out.Nodup)
    (hcov_out : ∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)
    (hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none)
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd (f_pool_r e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac) :
    let shrs_ret_r := shrs_ret.filter (·.ρ == r)
    let paramShrs_r := paramShrs_flat.filter (·.ρ == r)
    let ls_all := regionPoolInLs shrs_ret paramShrs_flat r
    shrTokBag (GF := GF) γt L S ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ls_all ∗
        shrTokBag γt L S f_out ls_out ⊢
      rawShrTokBag γt (paramShrs_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) := by
  intro shrs_ret_r paramShrs_r ls_all
  have hnd_all : ls_all.Nodup := regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r
  have hnd_ext_r : (paramShrs_r.map InitShrLeaf.ℓ_ext).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd_ext
  let ls_comb := mergeNodupLs_ret ls_all ls_out
  have hnd_comb : ls_comb.Nodup := mergeNodupLs_nodup_ret hls_out
  let f_rem : FracMap := fun ℓ => if ℓ ∈ ls_all then ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ℓ else none
  iintro ⟨Hrem, Hout⟩
  ihave Hrem_f : shrTokBag γt L S f_rem ls_all $$ [Hrem]
  · rw [shrTokBag_congr_ns (L := L) (S := S) (g := f_rem) (fun ℓ hℓ => by simp [f_rem, hℓ])]
    iexact Hrem
  ihave Hrem_c : shrTokBag γt L S f_rem ls_comb $$ [Hrem_f]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S)
        (fun ℓ hℓ => (mem_mergeNodupLs_ret (xs := ls_all) (ys := ls_out)).mpr (.inl hℓ))
        hnd_all hnd_comb (fun ℓ _ hnin => by simp [f_rem, hnin])).mp
    iexact Hrem_f
  ihave Hout_c : shrTokBag γt L S f_out ls_comb $$ [Hout]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S)
        (fun ℓ hℓ => (mem_mergeNodupLs_ret (xs := ls_all) (ys := ls_out)).mpr (.inr hℓ))
        hls_out hnd_comb (fun ℓ _ hnin => by
          cases h : f_out ℓ with
          | none => rfl
          | some q => exfalso; exact hnin (hcov_out ℓ (by simp [h])))).mp
    iexact Hout
  ihave Hmerged : shrTokBag γt L S (f_rem.add f_out) ls_comb $$ [Hrem_c Hout_c]
  · iapply (shrTokBag_add γt L S f_rem f_out ls_comb).mpr
    isplitl [Hrem_c]
    · iexact Hrem_c
    · iexact Hout_c
  have hle_ext : ∀ ℓ, optQpLe (shrExtFullFold paramShrs_r ℓ) ((f_rem.add f_out) ℓ) := by
    intro ℓ
    cases h : shrExtFullFold paramShrs_r ℓ with
    | none => exact optQpLe_none _
    | some q =>
      have hmem_m : ℓ ∈ paramShrs_r.map InitShrLeaf.ℓ_ext :=
        shrExtFullFold_mem_ns (by rw [h]; rfl)
      obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hmem_m
      have he_flat := (List.mem_filter.mp he_mem).1
      have he_rho : e.ρ = r := beq_iff_eq.mp (List.mem_filter.mp he_mem).2
      have hq_eq : shrExtFullFold paramShrs_r e.ℓ_ext = some e.q.toShrFrac :=
        shrExtFullFold_apply_uniq_ns hnd_ext_r e he_mem (he_rho.symm ▸ hne_r)
      rw [h] at hq_eq
      have hmem_all : e.ℓ_ext ∈ ls_all :=
        List.mem_append_right _ hmem_m
      have hret_none : retShrFold shrs_ret_r e.ℓ_ext = none := by
        cases hrt : retShrFold shrs_ret_r e.ℓ_ext with
        | none => rfl
        | some q' =>
          exfalso
          have hm := retShrFold_mem_ns (by rw [hrt]; rfl)
          obtain ⟨er, her, heq⟩ := List.mem_map.mp hm
          exact hdisj_ri er (List.mem_filter.mp her).1 e he_flat (he_rho.symm ▸ hne_r) heq
      have hrem_eq : f_rem e.ℓ_ext = f_pool_r e.ℓ_ext := by
        dsimp only [f_rem, FracMap.sub]
        simp only [hmem_all, ↓reduceIte, hreq_disj_ext e he_flat he_rho, FracMap.add, hret_none]
        have hadd0 : optQpAdd (f_pool_r e.ℓ_ext) none = f_pool_r e.ℓ_ext := by
          cases f_pool_r e.ℓ_ext <;> rfl
        rw [hadd0, optQpSub_none_right]
      dsimp only [FracMap.add]
      rw [hrem_eq, hout_sum e he_flat he_rho, ← hq_eq]
      exact optQpLe_refl _
  icases (shrTokBag_split_le γt L S hle_ext ls_comb).mp $$ Hmerged with ⟨Hext_c, _⟩
  ihave Hext : shrTokBag γt L S (shrExtFullFold paramShrs_r) (paramShrs_r.map InitShrLeaf.ℓ_ext) $$ [Hext_c]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S) (f := shrExtFullFold paramShrs_r)
        (fun ℓ hℓ => (mem_mergeNodupLs_ret (xs := ls_all) (ys := ls_out)).mpr (.inl (List.mem_append_right _ hℓ)))
        hnd_ext_r hnd_comb (fun ℓ _ hnin => by
          cases h : shrExtFullFold paramShrs_r ℓ with
          | none => rfl
          | some q => exfalso; exact hnin (shrExtFullFold_mem_ns (by rw [h]; rfl)))).mpr
    iexact Hext_c
  have hns_param_r : ∀ e ∈ paramShrs_r, e.ρ ≠ staticRegion := fun e he => by
    obtain ⟨_, hr_e⟩ := List.mem_filter.mp he
    have hr_eq : e.ρ = r := beq_iff_eq.mp hr_e
    exact hr_eq ▸ hne_r
  iapply (shrTokBag_to_rawShrTokBag_ret hns_param_r
    (fun e he => hLS_ext e (List.mem_filter.mp he).1 (hns_param_r e he)) hnd_ext_r)
  iexact Hext

/-! ## Section 3: Generalized Nested-Return `main_r` Theorem -/

theorem main_entry_to_ConcreteAbsInterpMainNestedG_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {id_m id_p : AbsId}
    {links_r ls_mut ls_sym : List InternalLink}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {mainEdgeOutTys : List (AbsId × List DataTy)}
    {edges : List (HandoffEdge GF)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {muts : List InitMutLeaf} {paramShrs_flat : List InitShrLeaf} {symBs : List InitSymBLeaf}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {fracsAbsReq : AbsId → FracMap}
    {q_req f_out f_pool : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {remTysLen : Nat}
    (hne_r : r ≠ staticRegion)
    (hlinks_eq : links_r = ls_mut ++ ls_sym)
    (hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false)
    (hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ)
    (hlinksValid : ∀ l ∈ links_r, (l.dataTy r).isSome = Bool.true)
    (hlinkTys : (links_r.filterMap (InternalLink.dataTy r)).length = remTysLen)
    (hmain_child_nil : ctx₁.childTys id_m = [])
    (hpipe_edge_nil : ctx₁.edgeChildTys id_p id_m = [])
    (hrem_def : ∀ hvs, remAbs r hvs =
      iprop(remLinksRes (GF := GF) γt L S_sym r links_r hvs ∗ ctx₁.remAbs id_p id_m [] ∗
        extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []))
    (hremShr_def : remAbsShr r =
      iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p)))
    (hex_in_main : ∀ p ∈ edgesExtraIns edges id_m, p.1 = id_p)
    (hex_out_pipe_to_main :
      extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] ⊢
        extraOutsEval ctx₁ id_m (edgesExtraIns edges id_m) [])
    (hex_shr_pipe_to_main :
      extraShrEval (edgesExtraShrOuts edges id_p) ⊢
        extraShrEval (edgesExtraShrIns edges id_m))
    (_hex_out_main : edgesExtraOuts edges id_m = [])
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hmut_ret_noBor_r : ∀ m ∈ muts_ret, m.ρ = r → m.τ.hasBorrows = Bool.false)
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_ext = m.ℓ_pl)
    (hmut_ext_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hpmut_in : ∀ hvs : List DataVal, hvs.length = projMutIn.length →
      concreteProjMut (GF := GF) γt r projMutIn hvs ⊢ absProjMutInputs γt S_sym A_out_ret_projs hvs)
    (hpshr_in : rawShrTokBag (GF := GF) γt (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r projShrIn ⊢ absProjShrInputs γt S_sym A_out_ret_projs)
    (hpmut_out : ∀ hvs : List DataVal, hvs.length = projMutOut.length →
      absProjMutOutputs (GF := GF) γt S_sym A_ext_projs hvs ⊢ concreteProjMut γt r projMutOut hvs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗ concreteProjShr γt r projShrOut)
    (hshr_perm_in : (shrTokAt r shrRets).Perm
      ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)))
    (hshr_perm_out : (shrTokAt r shrArgs).Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)))
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r))) ℓ))
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hLS_ext : ∀ e ∈ paramShrs_flat, e.ρ ≠ staticRegion → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hdisj_A_shr : ∀ w ∈ A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals,
      ∀ e ∈ paramShrs_flat, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false)
    (hcls_cov : ∀ w ∈ A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals,
      ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r)
    {noPureShr : Bool}
    (hlinks_shr_in : noPureShr = Bool.false → LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      ⊢@{IProp GF} absProjShrInputs (GF := GF) γt S_sym (ls_sym.flatMap (InternalLink.mainProjs r))) :
    let main_r : RegionAbs :=
      { absId := id_m, regions := [r],
        vals := A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals,
        projs := A_out_ret_projs ++ A_ext_projs ++ links_r.flatMap (InternalLink.mainProjs r),
        waitsOn := [id_p], edgeOutTys := mainEdgeOutTys, noPureShr := noPureShr }
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out main_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTysLen
          borrowsOut projMutOut projShrOut
          (shrTokAt r shrRets) (shrTokAt r shrArgs)
          (fun ins => v_back (permMainIns loansIn.length projMutIn.length ls_mut.length ins))
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro main_r
  have hmut_valid : ∀ l ∈ ls_mut, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_left _ hl)
  have hsym_valid : ∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_right _ hl)
  have hlinks_vals : links_r.flatMap InternalLink.mainVals =
      ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (Val.loanMut ℓ τ) | _ => none) := by
    rw [hlinks_eq, List.flatMap_append]
    have h1 : ls_sym.flatMap InternalLink.mainVals = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl⟩ := hsym_l l hl; rfl
    rw [h1, List.append_nil]
    clear h1 hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_shr_in
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.mainVals, List.filterMap_cons, List.singleton_append]
      rw [ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hlinks_projs : links_r.flatMap (InternalLink.mainProjs r) =
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projLoans σ τ [r]) | _ => none) := by
    rw [hlinks_eq, List.flatMap_append]
    have h1 : ls_mut.flatMap (InternalLink.mainProjs r) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl, _⟩ := hmut_l l hl; rfl
    rw [h1, List.nil_append]
    clear h1 hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys hlinks_shr_in
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.mainProjs, List.filterMap_cons, List.singleton_append]
      rw [ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hlinks_projs_eq_sym :
      links_r.flatMap (InternalLink.mainProjs r) = ls_sym.flatMap (InternalLink.mainProjs r) := by
    rw [hlinks_eq, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun l hl => by obtain ⟨_, _, rfl, _⟩ := hmut_l l hl; rfl),
      List.nil_append]
  have hlinks_loan_tys : (links_r.flatMap InternalLink.mainVals).flatMap activeLoanMutTys =
      ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) := by
    rw [hlinks_vals]
    clear hlinks_vals hlinks_projs hlinks_projs_eq_sym hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_shr_in
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, activeLoanMutTys, List.singleton_append]
      rw [ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hlinks_bor_nil : ∀ w ∈ links_r.flatMap InternalLink.mainVals, activeBorrowMutTys w = [] := by
    intro w hw; rw [hlinks_vals] at hw
    obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hw
    obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l hl
    cases hlm; rfl
  have hregionLoanMut : regionAbsLoanMutTys main_r =
      (muts_ret.filter (·.ρ == r)).map (fun m => (m.ℓ_ret, m.τ)) ++
      ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) := by
    dsimp only [regionAbsLoanMutTys, main_r]
    rw [List.flatMap_append, List.flatMap_append, hA_mut_out, hlinks_loan_tys]
    have h2 : A_ext_vals.flatMap activeLoanMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr hA_ext_noLoan
    rw [h2, List.append_nil]
  have hregionBorrowMut : regionAbsBorrowMutTys main_r =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, main_r]
    rw [List.flatMap_append, List.flatMap_append]
    have h1 : A_out_ret_vals.flatMap activeBorrowMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr hA_out_noBor
    have h3 : (links_r.flatMap InternalLink.mainVals).flatMap activeBorrowMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr hlinks_bor_nil
    rw [h1, List.nil_append, h3, List.append_nil, hA_mut_ext]
  have hmut_tys_len : (ls_mut.filterMap (InternalLink.dataTy r)).length = ls_mut.length := by
    clear hlinks_vals hlinks_projs hlinks_projs_eq_sym hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_shr_in
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [InternalLink.dataTy, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_tys_len : (ls_sym.filterMap (InternalLink.dataTy r)).length = ls_sym.length := by
    clear hlinks_vals hlinks_projs hlinks_projs_eq_sym hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hmut_tys_len hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys hlinks_shr_in
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp [InternalLink.dataTy, hdty, ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hrem_tys_eq : remTysLen = ls_mut.length + ls_sym.length := by
    rw [← hlinkTys, hlinks_eq, List.filterMap_append, List.length_append, hmut_tys_len, hsym_tys_len]
  have hls_mut_raw_len : (ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none)).length = ls_mut.length := by
    clear hlinks_vals hlinks_projs hlinks_projs_eq_sym hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hmut_tys_len hsym_tys_len hrem_tys_eq hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_shr_in
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hnumLoans : main_r.numLoansMut = loansIn.length + ls_mut.length := by
    dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI]
    rw [← flatMap_activeLoanMutTys_length_ret]
    change (regionAbsLoanMutTys main_r).length = _
    rw [hregionLoanMut, List.length_append, hls_mut_raw_len, hloans_mut, List.length_map, List.length_map]
  have hnumBorrows : main_r.numBorrowsMut = borrowsOut.length := by
    dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
    rw [← flatMap_activeBorrowMutTys_length_ret]
    change (regionAbsBorrowMutTys main_r).length = _
    rw [hregionBorrowMut, hbor_mut, List.length_map, List.length_map]
  have hls_sym_projs_len : ((links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projLoansSlotData?).length = ls_sym.length := by
    rw [hlinks_projs]
    clear hlinks_vals hlinks_projs hlinks_projs_eq_sym hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hmut_tys_len hsym_tys_len hrem_tys_eq hls_mut_raw_len hnumLoans hnumBorrows hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys hlinks_shr_in
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hdty, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq)))
  have hprojLoans_len : main_r.projLoansData.length = projMutIn.length + ls_sym.length := by
    dsimp only [RegionAbs.projLoansData, main_r]
    rw [List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, hret_proj_len]
    have h2 : A_ext_projs.filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    rw [h2, List.length_nil, Nat.add_zero, hls_sym_projs_len]
  have hprojBor_len : main_r.projBorrowsData.length = projMutOut.length := by
    dsimp only [RegionAbs.projBorrowsData, main_r]
    rw [List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, hext_proj_len]
    have h1 : A_out_ret_projs.filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h3 : (links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projBorrowsSlotData? = [] := by
      rw [hlinks_projs]
      exact List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨_, _, rfl⟩ := hsym_l l hl; cases hlm; rfl
    rw [h1, h3, List.length_nil, Nat.zero_add, Nat.add_zero]
  have hpendLoans_nil : main_r.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData, main_r]
    rw [List.filterMap_append, List.filterMap_append]
    have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h2 : A_ext_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    have h3 : (links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.pendingProjLoansSlotData? = [] := by
      rw [hlinks_projs]
      exact List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨_, _, rfl⟩ := hsym_l l hl; cases hlm; rfl
    rw [h1, h2, h3]; rfl
  have hpendBor_nil : main_r.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData, main_r]
    rw [List.filterMap_append, List.filterMap_append]
    have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h2 : A_ext_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    have h3 : (links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
      rw [hlinks_projs]
      exact List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨_, _, rfl⟩ := hsym_l l hl; cases hlm; rfl
    rw [h1, h2, h3]; rfl
  have hchildOut_nil : main_r.childOutSlotData ctx₁.edgeChildTys = [] := by
    dsimp only [RegionAbs.childOutSlotData, main_r]
    simp [hpipe_edge_nil]
  have hallIn_len : (main_r.allInSlotData ctx₁.edgeChildTys).length = loansIn.length + projMutIn.length + remTysLen := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData]
    rw [List.length_append, List.length_append, List.length_append, List.length_map,
      flatMap_activeLoansMutData_length_ret, hpendLoans_nil, hchildOut_nil]
    change main_r.numLoansMut + main_r.projLoansData.length + 0 + 0 = _
    rw [hnumLoans, hprojLoans_len, hrem_tys_eq]; omega
  have hallOut_len : main_r.allOutSlotData.length = borrowsOut.length + projMutOut.length := by
    dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData]
    rw [List.length_append, List.length_append, List.length_map,
      flatMap_activeBorrowsMutData_length_ret, hpendBor_nil, List.length_nil, Nat.add_zero]
    change main_r.numBorrowsMut + main_r.projBorrowsData.length = _
    rw [hnumBorrows, hprojBor_len]
  have hnumIn : main_r.numInSlots = loansIn.length + projMutIn.length + remTysLen := by
    rw [RegionAbs.numInSlots_eq]
    change main_r.numLoansMut + main_r.projLoansData.length = _
    rw [hnumLoans, hprojLoans_len, hrem_tys_eq]; omega
  have hnumOut : main_r.numOutSlots = borrowsOut.length + projMutOut.length := by
    rw [RegionAbs.numOutSlots_eq]
    change main_r.numBorrowsMut + main_r.projBorrowsData.length = _
    rw [hnumBorrows, hprojBor_len]
  iintro ⟨Hentry, Hpool⟩
  icases ownAbsEntryNested_extract_qreq_dom_ret $$ Hentry with ⟨Hentry, %hdom_req⟩
  have hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none := fun e he her => by
    cases hq : q_req e.ℓ_ext with
    | none => rfl
    | some q =>
      exfalso
      have hcon := hdom_req e.ℓ_ext (by simp [hq])
      dsimp only [RegionAbs.containsLoanShr, main_r] at hcon
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
      rw [hdisj_A_shr w hw e he her] at hcw; cases hcw
  irevert Hentry
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hback, hdom_out, _hct_table, _⟩, Hraw, Hpsh, Hpm, Hres, Hinterp⟩
  dsimp only [InterpAbsNested]
  icases Hinterp with ⟨_, Hinterp⟩
  iexists v_back
  isplitl []
  · ipureintro; exact hback
  dsimp only [ConcreteAbsInterpMainNestedG]
  isplit
  · icases BI.and_elim_l $$ Hinterp with Hshr_pure
    iintro %hpure Hraw_in Hpshr_in Hrem_shr
    have ⟨hnp_not, hpure_m⟩ := (Bool.and_eq_true _ _).mp hpure
    have hnp_f : noPureShr = Bool.false := by cases noPureShr <;> simp_all
    icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
    icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
    ihave ⟨Hreq, Hrem_shr_pool⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
        shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
          (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
    · iapply (shr_pool_in_split_ret hne_r hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
      isplitl [Hpool]
      · iexact Hpool
      · iexact Hraw_ret
    ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
    · iapply hpshr_in
      isplitl [Hraw_sym]
      · iexact Hraw_sym
      · iexact Hpshr_in
    ihave Hpshr_links : absProjShrInputs (GF := GF) γt S_sym (ls_sym.flatMap (InternalLink.mainProjs r)) $$ []
    · iapply (hlinks_shr_in hnp_f hpure_m)
    ihave Hpshr_abs : absProjShrInputs γt S_sym main_r.projs $$ [Hpshr_abs_ret Hpshr_links]
    · dsimp only [main_r]
      rw [List.append_assoc]
      iapply (absProjShrInputs_append A_out_ret_projs _).mpr
      isplitl [Hpshr_abs_ret]
      · iexact Hpshr_abs_ret
      · iapply (absProjShrInputs_append A_ext_projs _).mpr
        isplitl []
        · rw [absProjShrInputs_nil_of_projBorrows_ret A_ext_projs hprojs_ext_only]
          ipureintro; trivial
        · rw [hlinks_projs_eq_sym]; iexact Hpshr_links
    have hpshr_pend : absPendingProjShrInputs (GF := GF) γt ctx₁ main_r.projs = iprop(emp) := by
      dsimp only [main_r]
      exact absPendingProjShrInputs_nil_ret (r := r) _ (fun p hp => by
        rcases List.mem_append.mp hp with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, Or.inl rfl⟩
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, Or.inr rfl⟩
        · rw [hlinks_projs] at h3
          obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp h3
          obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, Or.inl rfl⟩)
    irevert Hrem_shr; rw [hremShr_def]; iintro ⟨Hrem_shr_pipe, Hextra_shr_pipe⟩
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn $$ [Hrem_shr_pipe]
    · dsimp only [main_r, absChildOutShrInputs]
      isplitl [Hrem_shr_pipe]
      · iexact Hrem_shr_pipe
      · ipureintro; trivial
    ihave Hex_shr_in : extraShrEval (edgesExtraShrIns edges id_m) $$ [Hextra_shr_pipe]
    · iapply hex_shr_pipe_to_main; iexact Hextra_shr_pipe
    imod Hshr_pure $$ %⟨hpure_m, hnp_f⟩ %(regionPoolInLs shrs_ret paramShrs_flat r)
      %⟨regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r, fun ℓ hq => by
        have hcon := hdom_req ℓ hq
        dsimp only [RegionAbs.containsLoanShr, main_r] at hcon
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
        exact hcls_cov w hw ℓ hcw⟩
      Hreq Hraw Hpsh Hpshr_abs [] Hch_shr_abs Hex_shr_in with
      ⟨%ls_out, %⟨hls_out, hcov_out⟩, Hshr_out, Hpso, _Hpend_out, _Hrem_shr_out, _Hextra_shr_out⟩
    · rw [hpshr_pend]; ipureintro; trivial
    · ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr_pool Hshr_out]
      · iapply (shr_pool_out_collect_ret hne_r hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out hreq_disj_ext hout_sum)
        isplitl [Hrem_shr_pool]
        · iexact Hrem_shr_pool
        · iexact Hshr_out
      ihave Hpso_ext : absProjShrOutputs γt S_sym A_ext_projs $$ [Hpso]
      · irevert Hpso; dsimp only [main_r]; rw [List.append_assoc]; iintro Hpso
        icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_out_ret_projs _).mp $$ Hpso with ⟨_, Hext_l⟩
        icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_ext_projs _).mp $$ Hext_l with ⟨Hext, _⟩
        iexact Hext
      icases hpshr_out $$ Hpso_ext with ⟨Hraw_sym_out, Hpshr_out'⟩
      imodintro
      isplitl [Hraw_param Hraw_sym_out]
      · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
        iapply (rawShrTokBag_append _ _).mpr
        isplitl [Hraw_param]
        · iexact Hraw_param
        · iexact Hraw_sym_out
      · iexact Hpshr_out'
  · icases BI.and_elim_r $$ Hinterp with Hfull
    iintro %mainIns %Φ_panic %Ψ %hlen_in Hwp Hloans_in Hpmut_in Hrem Hrem_shr Hraw_in Hpshr_in
    irevert Hrem_shr; rw [hremShr_def]; iintro ⟨Hrem_shr_pipe, Hextra_shr_pipe⟩
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn $$ [Hrem_shr_pipe]
    · dsimp only [main_r, absChildOutShrInputs]
      isplitl [Hrem_shr_pipe]
      · iexact Hrem_shr_pipe
      · ipureintro; trivial
    ihave Hex_shr_in : extraShrEval (edgesExtraShrIns edges id_m) $$ [Hextra_shr_pipe]
    · iapply hex_shr_pipe_to_main; iexact Hextra_shr_pipe
    let mainIns' := permMainIns loansIn.length projMutIn.length ls_mut.length mainIns
    let loans_hv := mainIns.take loansIn.length
    let pmut_hv := (mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length
    let rem_all := mainIns.drop (loansIn.length + projMutIn.length)
    let rem_mut := rem_all.take ls_mut.length
    let rem_sym := rem_all.drop ls_mut.length
    have hlen_in_exp : mainIns.length = loansIn.length + projMutIn.length + (ls_mut.length + ls_sym.length) := by
      rw [hlen_in, hrem_tys_eq]
    have hrem_len : rem_all.length = ls_mut.length + ls_sym.length := by
      dsimp only [rem_all]; rw [List.length_drop, hlen_in, hrem_tys_eq]; omega
    have hlen_perm : mainIns'.length = mainIns.length :=
      permMainIns_length hlen_in_exp
    have htake_loans : mainIns'.take main_r.numLoansMut = loans_hv ++ rem_mut := by
      rw [hnumLoans]
      exact permMainIns_take_loans hlen_in_exp
    have hdrop_proj : (mainIns'.drop main_r.numLoansMut).take main_r.projLoansData.length = pmut_hv ++ rem_sym := by
      rw [hnumLoans, hprojLoans_len]
      exact permMainIns_drop_take_proj hlen_in_exp
    have hrem_mut_len : rem_mut.length = (ls_mut.filterMap (InternalLink.dataTy r)).length := by
      dsimp only [rem_mut]
      rw [List.length_take_of_le (by rw [hrem_len]; exact Nat.le_add_right _ _), hmut_tys_len]
    have hrem_mut_eq : rem_mut.length = ls_mut.length := by
      dsimp only [rem_mut]
      exact List.length_take_of_le (by rw [hrem_len]; exact Nat.le_add_right _ _)
    have hrem_sym_eq : rem_sym.length = ls_sym.length := by
      dsimp only [rem_sym]
      rw [List.length_drop, hrem_len]; omega
    irevert Hrem; rw [hrem_def rem_all]; iintro ⟨Hrem_links, Hrem_pipe, Hextra_pipe⟩
    ihave Hrem_links' : remLinksRes γt L S_sym r ls_mut rem_mut ∗ remLinksRes γt L S_sym r ls_sym rem_sym $$ [Hrem_links]
    · irevert Hrem_links; rw [hlinks_eq]; iintro Hrem_links
      have htake_m : rem_all.take (ls_mut.filterMap (InternalLink.dataTy r)).length = rem_mut := by
        rw [hmut_tys_len]
      have hdrop_m : rem_all.drop (ls_mut.filterMap (InternalLink.dataTy r)).length = rem_sym := by
        rw [hmut_tys_len]
      rw [← htake_m, ← hdrop_m]
      iapply (remLinksRes_append_ret γt L S_sym r (ls₁ := ls_sym) (hvs := rem_all) hmut_valid
        (by rw [hmut_tys_len, hrem_len]; exact Nat.le_add_right _ _)).mp
      iexact Hrem_links
    icases Hrem_links' with ⟨Hrem_mut_res, Hrem_sym_res⟩
    ihave Hrem_mut_in : absMutLoanInputsNested γt L
        (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) rem_mut [] $$ [Hrem_mut_res]
    · iapply (remLinksRes_to_absMutLoanInputsNested_ret hmut_l)
      iexact Hrem_mut_res
    icases remLinksRes_to_absProjInputs_ret hsym_l hsym_valid $$ Hrem_sym_res with ⟨Hrem_sym_pmut, Hrem_sym_pshr⟩
    ihave Hloans_ret_in : absMutLoanInputsNested γt L
        ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)) loans_hv [] $$ [Hloans_in]
    · rw [absMutLoanInputs_eq_nested_of_noNested (fun p hp => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
          have hmf := List.mem_filter.mp hm
          simp [isNestedMutSlot, hmut_ret_noBor_r m hmf.1 (beq_iff_eq.mp hmf.2)])]
      have hmap_l : (muts_ret.filter (·.ρ == r)).map (fun m => (L m.ℓ_ret, m.τ)) =
          ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).map (fun p => (L p.1, p.2)) := by
        rw [List.map_map]; rfl
      dsimp only [loans_hv]
      irevert Hloans_in; rw [hloans_mut, hmap_l]; iintro Hloans_in
      iapply (absMutLoanInputs_id_map_ret γt L _ _)
      iexact Hloans_in
    ihave Hloans_all : absMutLoanInputsNested γt L (regionAbsLoanMutTys main_r)
        (mainIns'.take main_r.numLoansMut) [] $$ [Hloans_ret_in Hrem_mut_in]
    · rw [hregionLoanMut, htake_loans]
      have hlen_loans_eq : ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = loans_hv.length := by
        dsimp only [loans_hv]
        rw [List.length_take_of_le (by rw [hlen_in, hloans_mut, List.length_map]; omega),
          hloans_mut, List.length_map, List.length_map]
      have htake_l : (loans_hv ++ rem_mut).take ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = loans_hv := by
        rw [hlen_loans_eq, List.take_left]
      have hdrop_l : (loans_hv ++ rem_mut).drop ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = rem_mut := by
        rw [hlen_loans_eq, List.drop_left]
      iapply (absMutLoanInputsNested_append_noNested_ret
        ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
        (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none)
        (loans_hv ++ rem_mut)
        (fun p hp => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
          have hmf := List.mem_filter.mp hm
          have hb := hmut_ret_noBor_r m hmf.1 (beq_iff_eq.mp hmf.2)
          simp [isNestedMutSlot, hb])
        (fun p hp => by
          obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
          obtain ⟨ℓ, τ, rfl, hb⟩ := hmut_l l hl
          cases hlm; simp [isNestedMutSlot, hb])
        (by rw [hlen_loans_eq, List.length_append]; exact Nat.le_add_right _ _))
      rw [htake_l, hdrop_l]
      isplitl [Hloans_ret_in]
      · iexact Hloans_ret_in
      · iexact Hrem_mut_in
    ihave Hpmut_ret_in : absProjMutInputs γt S_sym A_out_ret_projs pmut_hv $$ [Hpmut_in]
    · iapply hpmut_in
      · dsimp only [pmut_hv]
        rw [List.length_drop, List.length_take_of_le (by rw [hlen_in]; omega)]
        omega
      · iexact Hpmut_in
    ihave Hpmut_all : absProjMutInputs γt S_sym main_r.projs
        ((mainIns'.drop main_r.numLoansMut).take main_r.projLoansData.length) $$ [Hpmut_ret_in Hrem_sym_pmut]
    · rw [hdrop_proj]
      dsimp only [main_r]
      rw [List.append_assoc, absProjMutInputs_middle_projBorrows_ret A_out_ret_projs A_ext_projs _ _ hprojs_ext_only,
        hlinks_projs]
      have hlen_pmut : pmut_hv.length = projMutIn.length := by
        dsimp only [pmut_hv]
        rw [List.length_drop, List.length_take_of_le (by rw [hlen_in]; omega)]; omega
      have htake_pm : (pmut_hv ++ rem_sym).take (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = pmut_hv := by
        rw [hret_proj_len, ← hlen_pmut, List.take_left]
      have hdrop_pm : (pmut_hv ++ rem_sym).drop (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = rem_sym := by
        rw [hret_proj_len, ← hlen_pmut, List.drop_left]
      iapply (absProjMutInputs_split_projLoans_ret A_out_ret_projs _ (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length
        (pmut_hv ++ rem_sym) (fun p hp => by obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p hp; exact ⟨σ, τ, [r], rfl⟩)
        rfl (by rw [hret_proj_len, ← hlen_pmut, List.length_append]; exact Nat.le_add_right _ _))
      rw [htake_pm, hdrop_pm]
      isplitl [Hpmut_ret_in]
      · iexact Hpmut_ret_in
      · iexact Hrem_sym_pmut
    ihave Hpend_all : absPendingProjInputs γt ctx₁ main_r.projs
        ((mainIns'.drop main_r.numInSlots).take main_r.pendingProjLoansData.length) $$ []
    · rw [hpendLoans_nil, List.length_nil, List.take_zero]
      rw [absPendingProjInputs_nil_ret (r := r) main_r.projs [] (fun p hp => by
        dsimp only [main_r] at hp
        rcases List.mem_append.mp hp with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, Or.inl rfl⟩
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, Or.inr rfl⟩
        · rw [hlinks_projs] at h3
          obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp h3
          obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, Or.inl rfl⟩)]
      dsimp only [List.isEmpty]; simp only [↓reduceIte]; ipureintro; trivial
    ihave Hch_abs : absChildOutInputs ctx₁ main_r.absId main_r.waitsOn
        (mainIns'.drop (main_r.numInSlots + main_r.pendingProjLoansData.length)) $$ [Hrem_pipe]
    · rw [hpendLoans_nil, List.length_nil, Nat.add_zero,
        List.drop_of_length_le (by rw [hlen_perm, hlen_in, hnumIn]; exact Nat.le_refl _)]
      iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil_ret fun cid hcid => by
        dsimp only [main_r] at hcid; cases List.mem_singleton.mp hcid; exact hpipe_edge_nil)
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hrem_pipe]
      · iexact Hrem_pipe
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    ihave Hex_in : extraInsEval ctx₁ id_m (edgesExtraIns edges id_m)
        (appliedTable ++ (main_r.allInSlotData ctx₁.edgeChildTys).zip mainIns') $$ [Hextra_pipe]
    · iapply (extraInsEval_eq_extraOutsEval_of_childTys_nil _ fun p hp => by
        rw [hex_in_main p hp]; exact hpipe_edge_nil).mpr
      iapply hex_out_pipe_to_main
      iexact Hextra_pipe
    icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
    icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
    ihave ⟨Hreq, Hrem_shr⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
        shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
          (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
    · iapply (shr_pool_in_split_ret hne_r hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
      isplitl [Hpool]
      · iexact Hpool
      · iexact Hraw_ret
    ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
    · iapply hpshr_in
      isplitl [Hraw_sym]
      · iexact Hraw_sym
      · iexact Hpshr_in
    ihave Hpshr_all : absProjShrInputs γt S_sym main_r.projs $$ [Hpshr_abs_ret Hrem_sym_pshr]
    · dsimp only [main_r]
      rw [List.append_assoc]
      iapply (absProjShrInputs_append A_out_ret_projs _).mpr
      isplitl [Hpshr_abs_ret]
      · iexact Hpshr_abs_ret
      · iapply (absProjShrInputs_append A_ext_projs _).mpr
        isplitl []
        · rw [absProjShrInputs_nil_of_projBorrows_ret A_ext_projs hprojs_ext_only]; ipureintro; trivial
        · rw [hlinks_projs]; iexact Hrem_sym_pshr
    let emp_nis : List (LLBC.Val × ShrList) := []
    imod Hfull $$ %mainIns' %emp_nis %Φ_panic %Ψ
      %(regionPoolInLs shrs_ret paramShrs_flat r)
      %⟨(hlen_perm.trans hlen_in).trans hallIn_len.symm, regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r,
        fun ℓ hq => by
          have hcon := hdom_req ℓ hq
          dsimp only [RegionAbs.containsLoanShr, main_r] at hcon
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
          exact hcls_cov w hw ℓ hcw⟩
      Hwp Hloans_all Hpmut_all Hpend_all Hch_abs Hch_shr_abs Hpm Hres Hex_in Hex_shr_in Hreq Hraw Hpsh Hpshr_all with
      ⟨%mainOuts, %ls_out, %⟨hallOut_eq, hls_out, hcov_out⟩, HΨ_out, Hbm, Hpout, _Hpend_out, _Hres_out,
        _Hrem_out, _Hrem_shr_out, Hshr_out, Hpso, _Hextra_out, _Hextra_shr_out⟩
    have hlen_out : mainOuts.length = borrowsOut.length + projMutOut.length := by
      rw [hallOut_eq, hmain_child_nil, List.length_nil, Nat.add_zero, hallOut_len]
    have htake_all : mainOuts.take main_r.allOutSlotData.length = mainOuts :=
      List.take_of_length_le (by rw [hallOut_eq, hmain_child_nil]; simp)
    have htake_nout : mainOuts.take main_r.numOutSlots = mainOuts :=
      List.take_of_length_le (by rw [hlen_out, hnumOut]; exact Nat.le_refl _)
    irevert Hbm Hpout
    rw [htake_all, htake_nout, hnumBorrows]
    iintro Hbm Hpout
    ihave Hbm_c : concreteAbsMutOutputs γt borrowsOut
        (mainOuts.take borrowsOut.length) $$ [Hbm]
    · rw [concreteAbsMutOutputs_eq_absMutBorrowOutputs_ret, hbor_mut]
      irevert Hbm
      rw [absMutBorrowOutputsNested_eq_stage1a (fun p hp => by
        rw [hregionBorrowMut] at hp
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        simp [isNestedMutSlot, hmut_ext_noBor m (List.mem_filter.mp hm).1]), hregionBorrowMut]
      iintro Hbm
      iapply (absMutBorrowOutputs_map_eq_ret fun m hm => by
        obtain ⟨hm_m, hm_r⟩ := List.mem_filter.mp hm
        have hr_eq : m.ρ = r := beq_iff_eq.mp hm_r
        exact hL_mut m hm_m (hr_eq ▸ hne_r))
      iexact Hbm
    ihave Hpout_c : concreteProjMut γt r projMutOut (mainOuts.drop borrowsOut.length) $$ [Hpout]
    · iapply hpmut_out
      · rw [List.length_drop, hlen_out]; omega
      · irevert Hpout
        dsimp only [main_r]
        rw [List.append_assoc,
          absProjMutOutputs_append_projLoans_ret A_out_ret_projs _ _ hprojs_ret_only,
          absProjMutOutputs_append_projLoans_right_ret A_ext_projs _ _ (fun p hp => by
            rw [hlinks_projs] at hp
            obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
            obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, [r], rfl⟩)]
        iintro Hpout
        iexact Hpout
    ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr Hshr_out]
    · iapply (shr_pool_out_collect_ret hne_r hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out hreq_disj_ext hout_sum)
      isplitl [Hrem_shr]
      · iexact Hrem_shr
      · iexact Hshr_out
    ihave Hpso_ext : absProjShrOutputs γt S_sym A_ext_projs $$ [Hpso]
    · irevert Hpso; dsimp only [main_r]; rw [List.append_assoc]; iintro Hpso
      icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_out_ret_projs _).mp $$ Hpso with ⟨_, Hext_l⟩
      icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_ext_projs _).mp $$ Hext_l with ⟨Hext, _⟩
      iexact Hext
    icases hpshr_out $$ Hpso_ext with ⟨Hraw_sym_out, Hpshr_out'⟩
    imodintro
    iexists mainOuts
    isplitl []
    · ipureintro; exact hlen_out
    isplitl [HΨ_out]
    · iexact HΨ_out
    isplitl [Hbm_c]
    · iexact Hbm_c
    isplitl [Hpout_c]
    · iexact Hpout_c
    isplitl [Hraw_param Hraw_sym_out]
    · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
      iapply (rawShrTokBag_append (γt := γt) _ _).mpr
      isplitl [Hraw_param]
      · iexact Hraw_param
      · iexact Hraw_sym_out
    · iexact Hpshr_out'

end LeanDev.LLBCSharp.IrisWP
