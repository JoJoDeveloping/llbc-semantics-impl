import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandLift
import LeanDev.LLBCSharp.IrisWP.ReorgDagWFBridge

/-!
# Nested `expandSymRefMutNested` Soundness (`ReorgSoundExpandNested`)

Proves soundness of `ReorgITreeM.expandSymRefMutNested` (`applyReorgExpandSymRefMutNestedITree`)
directly over `OwnStateNestedBaseFrameAt`, `NestedReorgBaseWF`, and `UniversalNestedCtxWF`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris
open Iris.BI
open LeanDev.LLBCSharp

section ExpandSymRefMutNestedSound

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Context Loan Drop & `OwnAbsEntryNested.congr_resLoan` -/

/-- Drop `resLoan` for the newly materialized nested mutable loan `ℓ` to `iprop(emp)`. -/
def resCtxDropLoan (ctx : NestedResCtx GF) (ℓ : Loan) : NestedResCtx GF :=
  { ctx with resLoan := fun ℓ' v shr hv => if ℓ' == ℓ then iprop(emp) else ctx.resLoan ℓ' v shr hv }

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem UniversalNestedCtxWF.resCtxDropLoan {ctx : NestedResCtx GF}
    (h : UniversalNestedCtxWF ctx) (ℓ : Loan) :
    UniversalNestedCtxWF (resCtxDropLoan ctx ℓ) where
  loanChildSlot_isChildOut := h.loanChildSlot_isChildOut
  hresLoan_indep := fun ℓ' v shr hv₁ hv₂ => by
    dsimp only [LeanDev.LLBCSharp.IrisWP.resCtxDropLoan]; split
    · exact .rfl
    · exact h.hresLoan_indep ℓ' v shr hv₁ hv₂
  hresLoan_dup := fun ℓ' v shr hv => by
    dsimp only [LeanDev.LLBCSharp.IrisWP.resCtxDropLoan]; split
    · exact BI.emp_sep.mpr
    · exact h.hresLoan_dup ℓ' v shr hv
  hresBor_dup := h.hresBor_dup

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_resCtxDropLoan_eq {ctx : NestedResCtx GF} {ℓ : Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {ns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, p.1 ≠ ℓ) →
      absNestedLoanResiduals (resCtxDropLoan ctx ℓ) slots hvs ns =
        absNestedLoanResiduals ctx slots hvs ns
  | [], [], [], _ | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => rfl
  | (ℓ', τ) :: rest, hv :: hvs, ns, hnot => by
    dsimp only [absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases ns with
      | nil => rfl
      | cons nr resRest =>
        rcases nr with ⟨v_gb, shr_gb⟩
        have hne : ℓ' ≠ ℓ := hnot (ℓ', τ) (.head _)
        have hres : (resCtxDropLoan ctx ℓ).resLoan ℓ' v_gb shr_gb hv = ctx.resLoan ℓ' v_gb shr_gb hv := by
          dsimp only [resCtxDropLoan]; simp [beq_false_of_ne hne]
        dsimp only [absNestedLoanResiduals]
        rw [hres, absNestedLoanResiduals_resCtxDropLoan_eq fun p hp => hnot p (.tail _ hp)]
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_resCtxDropLoan_eq fun p hp => hnot p (.tail _ hp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_resCtxDropLoan_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {ℓ : Loan} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.true → p.containsLoan ℓ = Bool.false) →
      absPendingProjShrOutputs (GF := GF) γt M (resCtxDropLoan ctx ℓ) ps =
        absPendingProjShrOutputs γt M ctx ps
  | [], _ => rfl
  | .pendingProjBorrows ℓ' τ R :: ps, hnot => by
    have hne : ℓ' ≠ ℓ := fun he => by
      have hf := hnot (.pendingProjBorrows ℓ' τ R) (.head _) rfl
      simp [AbsProj.containsLoan, he] at hf
    have hat : pendingProjBorrowShrAtom (GF := GF) γt M (resCtxDropLoan ctx ℓ) ℓ' τ R =
        pendingProjBorrowShrAtom γt M ctx ℓ' τ R := by
      dsimp only [pendingProjBorrowShrAtom, resCtxDropLoan]
      simp [beq_false_of_ne hne]
    dsimp only [absPendingProjShrOutputs]
    rw [hat, absPendingProjShrOutputs_resCtxDropLoan_eq (ps := ps) fun p hp => hnot p (.tail _ hp)]
  | .projLoans _ _ _ :: ps, hnot | .projBorrows _ _ _ :: ps, hnot
  | .pendingProjLoans _ _ _ :: ps, hnot =>
    absPendingProjShrOutputs_resCtxDropLoan_eq (ps := ps) fun p hp => hnot p (.tail _ hp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_resCtxDropLoan_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {ℓ : Loan} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.true → p.containsLoan ℓ = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M (resCtxDropLoan ctx ℓ) inTable ps hvs =
        absPendingProjOutputs γt M ctx inTable ps hvs
  | [], [], _ | [], _ :: _, _ => rfl
  | .pendingProjBorrows ℓ' τ R :: ps, hvs, hnot => by
    have hne : ℓ' ≠ ℓ := fun he => by
      have hf := hnot (.pendingProjBorrows ℓ' τ R) (.head _) rfl
      simp [AbsProj.containsLoan, he] at hf
    have hres : ∀ v_gb shr_gb hv,
        (resCtxDropLoan ctx ℓ).resLoan ℓ' v_gb shr_gb hv = ctx.resLoan ℓ' v_gb shr_gb hv :=
      fun v_gb shr_gb hv => by dsimp only [resCtxDropLoan]; simp [beq_false_of_ne hne]
    have hslot : (resCtxDropLoan ctx ℓ).loanChildSlot? = ctx.loanChildSlot? := rfl
    dsimp only [absPendingProjOutputs]
    cases giveBackDataTy? R τ with
    | none =>
      have hat : pendingProjBorrowShrAtom (GF := GF) γt M (resCtxDropLoan ctx ℓ) ℓ' τ R =
          pendingProjBorrowShrAtom γt M ctx ℓ' τ R := by
        dsimp only [pendingProjBorrowShrAtom]; simp only [hres]
      dsimp only
      rw [hat, absPendingProjOutputs_resCtxDropLoan_eq (ps := ps) (hvs := hvs) fun p hp => hnot p (.tail _ hp)]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv_ret hvs' =>
        have hlk : lookupPendingLoanInVal (resCtxDropLoan ctx ℓ) inTable ℓ' τ =
            lookupPendingLoanInVal ctx inTable ℓ' τ := by
          dsimp only [lookupPendingLoanInVal]; rw [hslot]
        have hat : pendingProjBorrowAtom (GF := GF) γt M (resCtxDropLoan ctx ℓ) ℓ' τ R
            (lookupPendingLoanInVal (resCtxDropLoan ctx ℓ) inTable ℓ' τ) hv_ret =
            pendingProjBorrowAtom γt M ctx ℓ' τ R (lookupPendingLoanInVal ctx inTable ℓ' τ) hv_ret := by
          dsimp only [pendingProjBorrowAtom]; simp only [hres, hlk]
        dsimp only
        rw [hat, absPendingProjOutputs_resCtxDropLoan_eq (ps := ps) (hvs := hvs') fun p hp => hnot p (.tail _ hp)]
  | .projLoans _ _ _ :: ps, hvs, hnot | .projBorrows _ _ _ :: ps, hvs, hnot
  | .pendingProjLoans _ _ _ :: ps, hvs, hnot =>
    absPendingProjOutputs_resCtxDropLoan_eq (ps := ps) (hvs := hvs) fun p hp => hnot p (.tail _ hp)

private theorem OwnAbsEntryNested.congr_resCtxDropLoan {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {ℓ : Loan} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hfresh_A : A.containsLoan ℓ = Bool.false) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ (resCtxDropLoan ctx ℓ) q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn := by
  have hno_lm : ∀ p ∈ regionAbsLoanMutTys A, p.1 ≠ ℓ := fun p hp he => by
    have hc := mem_regionAbsLoanMutTys_containsLoan hp
    rw [he, hfresh_A] at hc; cases hc
  have hno_pb : ∀ p ∈ A.projs, p.isPendingProjBorrows = Bool.true → p.containsLoan ℓ = Bool.false :=
    fun p hp _ => by
      cases hcl : p.containsLoan ℓ with
      | false => rfl
      | true =>
        exfalso
        have hca : A.containsLoan ℓ = Bool.true := by
          simp only [RegionAbs.containsLoan, RegionAbs.containsProjsLoan, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p, hp, hcl⟩
        rw [hfresh_A] at hca; cases hca
  have hct_eq : (resCtxDropLoan ctx ℓ).edgeChildTys = ctx.edgeChildTys := rfl
  have hcons_eq : (resCtxDropLoan ctx ℓ).consumers = ctx.consumers := rfl
  have hchil_eq : (resCtxDropLoan ctx ℓ).childTys = ctx.childTys := rfl
  have hresBor_eq : (resCtxDropLoan ctx ℓ).resBor = ctx.resBor := rfl
  have hrem_eq : (resCtxDropLoan ctx ℓ).remAbs = ctx.remAbs := rfl
  have hremS_eq : (resCtxDropLoan ctx ℓ).remAbsShr = ctx.remAbsShr := rfl
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  by_cases hs : A.isStatic = Bool.true
  · simp only [hs, ↓reduceIte]; exact .rfl
  have hns : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hmeta, Hraw, Hpsh, Hpmut, Hres, %hfout, Hboth⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact hmeta
  iframe Hraw Hpsh Hpmut Hres
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn
    have hpsi_c : absPendingProjShrInputs (GF := GF) γt (resCtxDropLoan ctx ℓ) A.projs =
        absPendingProjShrInputs γt ctx A.projs := by
      induction A.projs with
      | nil => rfl
      | cons q qs ih =>
        cases q <;> simp only [absPendingProjShrInputs, pendingProjLoanShrAtom, hresBor_eq] <;>
          first | exact congrArg _ ih | exact ih
    have hchs_c : absChildOutShrInputs (resCtxDropLoan ctx ℓ) A.absId A.waitsOn =
        absChildOutShrInputs ctx A.absId A.waitsOn := by
      induction A.waitsOn with
      | nil => rfl
      | cons w ws ih => simp only [absChildOutShrInputs, hremS_eq]; exact congrArg _ ih
    irevert Hpend_s Hch_s; rw [hpsi_c, hchs_c]; iintro Hpend_s Hch_s
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    have hchso_c : absChildOutShrOutputs (resCtxDropLoan ctx ℓ) A.absId (ctx.consumers A.absId) =
        absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) := by
      induction ctx.consumers A.absId with
      | nil => rfl
      | cons w ws ih => simp only [absChildOutShrOutputs, hremS_eq]; exact congrArg _ ih
    rw [hcons_eq, hchso_c, absPendingProjShrOutputs_resCtxDropLoan_eq hno_pb]
    iframe Hshr_out Hpso Hpend_so Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi
    have hpend_c : ∀ vs, absPendingProjInputs (GF := GF) γt (resCtxDropLoan ctx ℓ) A.projs vs =
        absPendingProjInputs γt ctx A.projs vs := fun vs => by
      induction A.projs generalizing vs with
      | nil => cases vs <;> rfl
      | cons q qs ih =>
        cases q with
        | pendingProjLoans ℓ₀ τ₀ R₀ =>
          dsimp only [absPendingProjInputs]
          cases giveBackDataTy? R₀ τ₀ with
          | none => simp only [pendingProjLoanShrAtom, hresBor_eq, ih vs]
          | some _ =>
            cases vs with
            | nil => rfl
            | cons _ vs' => simp only [pendingProjLoanAtom, hresBor_eq, ih vs']
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact ih vs
    have hch_c : ∀ vs, absChildOutInputs (resCtxDropLoan ctx ℓ) A.absId A.waitsOn vs =
        absChildOutInputs ctx A.absId A.waitsOn vs := fun vs => by
      induction A.waitsOn generalizing vs with
      | nil => cases vs <;> rfl
      | cons w ws ih =>
        dsimp only [absChildOutInputs]; rw [hct_eq, hrem_eq]; simp only [ih]
    have hchs_c : absChildOutShrInputs (resCtxDropLoan ctx ℓ) A.absId A.waitsOn =
        absChildOutShrInputs ctx A.absId A.waitsOn := by
      induction A.waitsOn with
      | nil => rfl
      | cons w ws ih => simp only [absChildOutShrInputs, hremS_eq]; exact congrArg _ ih
    have hex_c : ∀ tbl, extraInsEval (resCtxDropLoan ctx ℓ) A.absId extraIn tbl =
        extraInsEval ctx A.absId extraIn tbl := fun tbl => by
      induction extraIn with
      | nil => rfl
      | cons p ps ih => simp only [extraInsEval, List.foldr_cons, extractChildVals, hct_eq]
    rw [hct_eq] at hlen ⊢
    irevert Hpend Hch Hch_s HexIn; rw [hpend_c, hch_c, hchs_c, hex_c]; iintro Hpend Hch Hch_s HexIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnd, hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; rw [hchil_eq]; exact hout
    have hbm_c : ∀ vs, absMutBorrowOutputsNested (GF := GF) γt L (resCtxDropLoan ctx ℓ)
        (regionAbsBorrowMutTys A) vs =
        absMutBorrowOutputsNested γt L ctx (regionAbsBorrowMutTys A) vs := fun vs => by
      generalize regionAbsBorrowMutTys A = slots
      induction slots generalizing vs with
      | nil => cases vs <;> rfl
      | cons p ps ih =>
        cases vs with
        | nil => rfl
        | cons _ vs' =>
          dsimp only [absMutBorrowOutputsNested]; split <;> simp only [hresBor_eq, ih vs']
    have hcho_c : ∀ vs, absChildOutOutputs (resCtxDropLoan ctx ℓ) A.absId (ctx.consumers A.absId) vs =
        absChildOutOutputs ctx A.absId (ctx.consumers A.absId) vs := fun vs => by
      induction ctx.consumers A.absId generalizing vs with
      | nil => cases vs <;> rfl
      | cons w ws ih =>
        dsimp only [absChildOutOutputs]; rw [hct_eq, hrem_eq]; simp only [ih]
    have hchso_c : absChildOutShrOutputs (resCtxDropLoan ctx ℓ) A.absId (ctx.consumers A.absId) =
        absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) := by
      induction ctx.consumers A.absId with
      | nil => rfl
      | cons w ws ih => simp only [absChildOutShrOutputs, hremS_eq]; exact congrArg _ ih
    have hexo_c : ∀ vs, extraOutsEval (resCtxDropLoan ctx ℓ) A.absId extraOuts vs =
        extraOutsEval ctx A.absId extraOuts vs := fun vs => by
      induction extraOuts with
      | nil => rfl
      | cons p ps ih =>
        simp only [extraOutsEval, List.foldr_cons, edgeSliceOf, hcons_eq, hct_eq]
    rw [hbm_c, absPendingProjOutputs_resCtxDropLoan_eq hno_pb,
      absNestedLoanResiduals_resCtxDropLoan_eq hno_lm, hcons_eq, hcho_c, hchso_c, hexo_c]
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem HchShrOut Hshr_out Hpso Hextra HexShrOut

/-! ## Section 2: `ProjResShrCore`, `OwnShrPayload`, `ValMatchesLLBCShr`, & `ExtSymCtxPin` Helpers -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem symShrLeaves_nil_of_hasRef_false' :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → symShrLeaves τ v hv = []
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .unsafeCell _, _, _, _ | .adt _, _, _, _ => by cases ‹LLBC.Val› <;> cases ‹DataVal› <;> rfl
  | .pair _ _, v, hv, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> try rfl
    simp [symShrLeaves, symShrLeaves_nil_of_hasRef_false' h.1, symShrLeaves_nil_of_hasRef_false' h.2]
  | .sum τ₀ τ₁, v, hv, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v with
    | left v₀ _ =>
      cases hv with
      | inl hv₀ => exact symShrLeaves_nil_of_hasRef_false' (τ := τ₀) h.1
      | _ => rfl
    | right v₁ _ =>
      cases hv with
      | inr hv₁ => exact symShrLeaves_nil_of_hasRef_false' (τ := τ₁) h.2
      | _ => rfl
    | _ => rfl
  | .ref _ _, _, _, h => by simp [Ty.hasRef] at h
  | .refMut _ _, v, _, h => by
    cases v <;> try rfl
    simp only [Ty.hasRef] at h
    simp [symShrLeaves, h]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ProjResShrCore_allowAdt_true_imp_false {γt : LLBC.ThreadId}
    {R : List RegionVar} (shr : ShrList) (τ : Ty) (v : LLBC.Val) :
    ProjResShrCore (GF := GF) Bool.true γt R shr τ v ⊢
      ProjResShrCore Bool.false γt R shr τ v := by
  cases τ with
  | bool => rw [ProjResShrCore_bool, ProjResShrCore_bool]
  | int => rw [ProjResShrCore_int, ProjResShrCore_int]
  | unit => rw [ProjResShrCore_unit, ProjResShrCore_unit]
  | rawPtr _ => rw [ProjResShrCore_rawPtr, ProjResShrCore_rawPtr]
  | unsafeCell _ => rw [ProjResShrCore_unsafeCell, ProjResShrCore_unsafeCell]
  | adt _ =>
    rw [ProjResShrCore_adt, ProjResShrCore_adt]
    simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
    iintro _; ipureintro; trivial
  | ref _ _ => rw [ProjResShrCore_ref, ProjResShrCore_ref]
  | refMut _ _ => rw [ProjResShrCore_refMut, ProjResShrCore_refMut]
  | pair τ₀ τ₁ =>
    cases v with
    | pair v₀ v₁ =>
      rw [ProjResShrCore_pair, ProjResShrCore_pair]
      cases hsp : splitShrFor τ₀ v₀ shr with
      | none => exact .rfl
      | some pair =>
        have hsp' := splitShrListFor_eq_some_append _ hsp
        have hle₀ : pair.1.length ≤ shr.length := by rw [← hsp'.1]; simp
        have hle₁ : pair.2.length ≤ shr.length := by rw [← hsp'.1]; simp
        dsimp only
        exact BI.sep_mono
          (ProjResShrCore_allowAdt_true_imp_false pair.1 τ₀ v₀)
          (ProjResShrCore_allowAdt_true_imp_false pair.2 τ₁ v₁)
    | _ =>
      have hbad : ∀ b w, ¬ (∃ a b', w = LLBC.Val.pair a b') →
          ProjResShrCore (GF := GF) b γt R shr (.pair τ₀ τ₁) w = iprop(False) := by
        intro b w hw; cases w <;> first | exact False.elim (hw ⟨_, _, rfl⟩) | (rw [ProjResShrCore]; intro _ _ hc; exact hw ⟨_, _, hc⟩)
      rw [hbad Bool.true _ (by rintro ⟨_, _, hc⟩; cases hc), hbad Bool.false _ (by rintro ⟨_, _, hc⟩; cases hc)]
  | sum τ₀ τ₁ =>
    cases v with
    | left v₀ _ =>
      rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left]
      exact ProjResShrCore_allowAdt_true_imp_false shr τ₀ v₀
    | right v₁ _ =>
      rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right]
      exact ProjResShrCore_allowAdt_true_imp_false shr τ₁ v₁
    | _ =>
      have hbad : ∀ b w, (∀ a c, w ≠ .left a c) → (∀ a c, w ≠ .right a c) →
          ProjResShrCore (GF := GF) b γt R shr (.sum τ₀ τ₁) w = iprop(False) := by
        intro b w h1 h2; cases w <;> first | exact False.elim (h1 _ _ rfl) | exact False.elim (h2 _ _ rfl) |
          (rw [ProjResShrCore]; exact fun _ _ hc => h1 _ _ hc; exact fun _ _ hc => h2 _ _ hc)
      rw [hbad Bool.true _ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
        hbad Bool.false _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
termination_by (shr.length, sizeOf τ)
decreasing_by
  all_goals simp_wf
  · rcases Nat.lt_or_eq_of_le hle₀ with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by omega)
  · rcases Nat.lt_or_eq_of_le hle₁ with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem OwnShrPayload.expandSymRefMutNested {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_b f_l : FracMap}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
    {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {shrOrig : ShrList}
    (hbor : τ₀.hasBorrows = Bool.true)
    (hS_old : S_sym σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig))
    (hL_new : L' ℓ = ℓ_pl)
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hu)
    (hS_new : S_sym' σ₀ = some (.shared v_in shrOrig)) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu S_sym ⊢
      ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
      OwnShrPayload γt L' S ρ' q_amb a FracMap.empty FracMap.empty
        (.borrowMut ℓ (.symB σ₀ τ₀)) u_llbc hu S_sym' := by
  dsimp only [OwnShrPayload]
  iintro ⟨%shr', ⟨_, %hS', %hm', %htok', _, %hfb, %hfl⟩, Hcells⟩
  rw [hS_old] at hS'; injection hS' with heq_sr
  have heq_u : u_llbc = .borrowMut ℓ_pl v_in := (SymReal.shared.inj heq_sr).1.symm
  have heq_shr : shr' = shrOrig := (SymReal.shared.inj heq_sr).2.symm
  subst heq_u; subst heq_shr
  cases hm' with | @refMut _ _ _ _ _ _ _ _ hsz _ _ fbor =>
  have hmatch₀ := fbor hbor
  have htok₀ : SymShrTokMatch shr' (symShrLeaves τ₀ v_in hu) := by
    dsimp only [symShrLeaves] at htok'
    cases hhs : τ₀.hasRef
    · simp only [hhs, Bool.false_eq_true, ↓reduceIte] at htok'
      rwa [symShrLeaves_nil_of_hasRef_false' hhs]
    · simpa [hhs] using htok'
  isplitl []; · ipureintro; exact ⟨hfb, hfl⟩
  have hpos : 0 < (q_amb.val.here).val := q_amb.property []
  have hact : valActive q_amb.val (.borrowMut ℓ_pl v_in) = Bool.true := by
    simp [valActive, hpos]
  dsimp only [shrValCellsN]; simp only [hact, ↓reduceIte]
  icases Hcells with ⟨%a', #Haddr, Hptr, Hsub⟩
  dsimp only [pointsToCellQnn]; simp only [hpos, ↓reduceDIte]
  have hhere : (⟨(q_amb.val.here).val, hpos⟩ : Qp) = q_amb.here := Subtype.ext rfl
  have hst : q_amb.val.step .borrowMut = (q_amb.step .borrowMut).val := rfl
  rw [hhere, hst]
  iexists a', v_in; rw [hL_new]; iframe Haddr Hptr
  isplitl []; · ipureintro; rfl
  iexists shr'; iframe Hsub
  ipureintro; exact ⟨hρ₀, hS_new, hmatch₀, htok₀, hsz, trivial, trivial⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ValMatchesLLBCShr.expandSymRefMutNested {L L' : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym S_sym' : SymCtx} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {shrOrig : ShrList}
    (hbor : τ₀.hasBorrows = Bool.true)
    (hS_old : S_sym σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig))
    (hL_new : L' ℓ = ℓ_pl)
    {u_llbc : LLBC.Val} {hu : DataVal}
    (hρ₀ : ρ.lookup? (.sym σ₀) = some hu)
    (hS_new : S_sym' σ₀ = some (.shared v_in shrOrig))
    (hvm : ValMatchesLLBCShr L S ρ (.symB σ (.refMut r τ₀)) u_llbc hu S_sym) :
    ValMatchesLLBCShr L' S ρ (.borrowMut ℓ (.symB σ₀ τ₀)) u_llbc hu S_sym' := by
  dsimp only [ValMatchesLLBCShr] at hvm
  rcases hvm with ⟨shr', _, hsym', hm', htok', _⟩
  rw [hS_old] at hsym'; injection hsym' with heq_sr
  have heq_u : u_llbc = .borrowMut ℓ_pl v_in := (SymReal.shared.inj heq_sr).1.symm
  have heq_shr : shr' = shrOrig := (SymReal.shared.inj heq_sr).2.symm
  subst heq_u; subst heq_shr
  cases hm' with | @refMut _ _ _ _ _ _ _ _ hsz _ _ fbor =>
  have htok₀ : SymShrTokMatch shr' (symShrLeaves τ₀ v_in hu) := by
    dsimp only [symShrLeaves] at htok'
    cases hhs : τ₀.hasRef
    · simp only [hhs, Bool.false_eq_true, ↓reduceIte] at htok'
      rwa [symShrLeaves_nil_of_hasRef_false' hhs]
    · simpa [hhs] using htok'
  exact ⟨v_in, by simp [hL_new], shr', hρ₀, hS_new, fbor hbor, htok₀, hsz⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ExtSymCtxPin.of_expandSymRefMutNested {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh₀ : Ω.FreshSym σ₀) (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
    (hS : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ExtSymCtxPin S_sym_ext S_sym' (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) := by
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows' hB hpB
  have hne₀ : σ₀ ≠ σ_e := fun he => hfresh₀ (he ▸ hcs)
  have hprojs₁ := State.abs_map_projs_update' hupd
  refine ⟨?_, ?_, ?_, (hS σ_e fun hfr => hfr hcs).trans hss⟩
  · obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    refine ⟨_, List.mem_map_of_mem hB₁, τ_b, R_b, ?_⟩
    have hp_exp : AbsProj.projBorrows σ_e τ_b R_b ∈ B₁.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) :=
      List.mem_flatMap.mpr ⟨.projBorrows σ_e τ_b R_b, hpeq₁ ▸ hpB, by simp [AbsProj.expandSymRefMutNested]⟩
    split <;> exact hp_exp
  · intro B' hB' p hp hpl hpid
    dsimp only [State.expandSymRefMutNestedProjs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    have hp_exp : p ∈ C₁.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
      split at hp <;> exact hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp_exp
    obtain ⟨C₀, hC₀, hpeq₀⟩ := List.mem_map.mp (hprojs₁.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hC₁)
    cases q with
    | projLoans s t R_q =>
      cases t with
      | refMut r' t' =>
        dsimp only [AbsProj.expandSymRefMutNested] at hpq
        split at hpq
        · split at hpq
          · cases hpq
          · split at hpq
            · simp only [List.mem_singleton] at hpq; subst hpq; exact hne₀ hpid
            · cases hpq
        · simp only [List.mem_singleton] at hpq; subst hpq
          exact hnl C₀ hC₀ (.projLoans s (.refMut r' t') R_q) (hpeq₀ ▸ hq) rfl hpid
      | _ =>
        simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hpq; subst hpq
        exact hnl C₀ hC₀ (.projLoans s _ _) (hpeq₀ ▸ hq) rfl hpid
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    have hc₁ : Ω₁.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [State.expandSymRefMutNestedProjs] at hB'
        obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
        by_cases hoid : (C₁.absId == ownerId) = Bool.true
        · simp only [hoid, ↓reduceIte, RegionAbs.containsValsSym, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hv
          rcases hv with hC_v | hloan_v
          · exact .inr ⟨C₁, hC₁, hC_v⟩
          · simp [Val.containsSym] at hloan_v
        · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · simp only [Val.containsSym, beq_iff_eq] at hwc; exact hne₀ hwc.symm
    · exact hnv hΩc

/-! ## Section 3: Pure Slot Lemmas & `OwnAbsEntryNested` Transitions -/

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_expandSymRefMutNested_containsLoan (σ σ₀ : SymId) (r : RegionVar)
    (ℓ' : Loan) (p : AbsProj) :
    (p.expandSymRefMutNested σ σ₀ r).any (·.containsLoan ℓ') = p.containsLoan ℓ' := by
  cases p with
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [AbsProj.expandSymRefMutNested]
  | projLoans s t R' =>
    cases t with
    | refMut r' t' =>
      dsimp only [AbsProj.expandSymRefMutNested]
      split
      · split
        · simp [AbsProj.containsLoan]
        · split <;> simp [AbsProj.containsLoan]
      · simp [AbsProj.containsLoan]
    | _ => simp [AbsProj.expandSymRefMutNested, AbsProj.containsLoan]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_expandSymRefMutNested_pending_loans_only (σ σ₀ : SymId) (r : RegionVar) :
    ∀ s t R, ∀ q ∈ AbsProj.expandSymRefMutNested σ σ₀ r (.projLoans s t R),
      q.isPendingProjLoans = Bool.false ∧ q.isPendingProjBorrows = Bool.false := by
  intro s t R q hq
  cases t with
  | refMut r' t' =>
    dsimp only [AbsProj.expandSymRefMutNested] at hq
    split at hq
    · split at hq
      · cases hq
      · split at hq
        · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
        · cases hq
    · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
  | _ =>
    simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hq
    subst hq; exact ⟨rfl, rfl⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_expandSymRefMutNested_self_of_no_projLoans (ps : List AbsProj)
    (σ σ₀ : SymId) (r : RegionVar)
    (hno : ps.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false) :
    ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hno
    rw [List.flatMap_cons, ih hno.2]
    have hp : p.expandSymRefMutNested σ σ₀ r = [p] := by
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rfl
      | projLoans s t R =>
        have hne : s ≠ σ := hno.1.resolve_left (by simp [AbsProj.isProjLoans])
        cases t <;> simp [AbsProj.expandSymRefMutNested, beq_false_of_ne hne]
    rw [hp, List.singleton_append]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_split_last_nested {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ℓ : Loan} {τ : Ty} (hnest : isNestedMutSlot τ = Bool.true) :
    ∀ {xs : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      hvs.length = xs.length + 1 →
      absMutLoanInputsNested (GF := GF) γt L (xs ++ [(ℓ, τ)]) hvs nestedIns ⊢
        ∃ (n₀ : List (LLBC.Val × ShrList)) (v_gb : LLBC.Val) (shr_gb : ShrList) (hv_last : DataVal),
          ⌜nestedIns = n₀ ++ [(v_gb, shr_gb)] ∧
            hvs = hvs.take xs.length ++ [hv_last] ∧
            SymTyMatchesOwn τ v_gb hv_last ∧
            SymShrTokMatch shr_gb (symShrLeaves τ v_gb hv_last)⌝ ∗
          absMutLoanInputsNested γt L xs (hvs.take xs.length) n₀ ∗
          (L ℓ ↦mut[γt] v_gb) ∗
          symRawShrTokBag γt shr_gb := by
  intro xs
  induction xs with
  | nil =>
    intro hvs nestedIns hlen
    cases hvs with
    | nil => simp at hlen
    | cons hv hvs' =>
      cases hvs' with
      | cons _ _ => simp at hlen
      | nil =>
        cases nestedIns with
        | nil =>
          simp only [List.nil_append, absMutLoanInputsNested, hnest, ↓reduceIte]
          exact BI.false_elim
        | cons nr resRest =>
          rcases nr with ⟨v_gb, shr_gb⟩
          cases resRest with
          | cons _ _ =>
            simp only [List.nil_append, absMutLoanInputsNested, hnest, ↓reduceIte]
            iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
          | nil =>
            simp only [List.nil_append, absMutLoanInputsNested, hnest, ↓reduceIte]
            iintro ⟨⟨Hpt, Hraw, %hm, %htok⟩, _⟩
            iexists [], v_gb, shr_gb, hv
            isplitl []; · ipureintro; exact ⟨rfl, rfl, hm, htok⟩
            isplitl []; · dsimp only [List.length_nil, List.take_zero, absMutLoanInputsNested]; ipureintro; trivial
            iframe Hpt Hraw
  | cons p rest ih =>
    intro hvs nestedIns hlen
    cases hvs with
    | nil => simp at hlen
    | cons hv hvs' =>
      rcases p with ⟨ℓ₀, τ₀⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [List.cons_append, absMutLoanInputsNested]
      by_cases h0 : isNestedMutSlot τ₀ = Bool.true
      · simp only [h0, ↓reduceIte]
        cases nestedIns with
        | nil => exact BI.false_elim
        | cons nr₀ resRest =>
          rcases nr₀ with ⟨v₀, shr₀⟩
          iintro ⟨⟨Hpt₀, Hraw₀, %hm₀, %htok₀⟩, Htl⟩
          icases ih hlen $$ Htl with ⟨%n₀, %v_gb, %shr_gb, %hv_last,
            ⟨%hns_eq, %hhvs_eq, %hm_l, %htok_l⟩, Hmut0, Hpt_l, Hraw_l⟩
          iexists ((v₀, shr₀) :: n₀), v_gb, shr_gb, hv_last
          isplitl []; · ipureintro; refine ⟨by rw [hns_eq]; rfl, ?_, hm_l, htok_l⟩
                        conv => lhs; rw [hhvs_eq]
                        simp
          isplitl [Hpt₀ Hraw₀ Hmut0]
          · simp only [List.length_cons, List.take_succ_cons, absMutLoanInputsNested, h0, ↓reduceIte]
            isplitl [Hpt₀ Hraw₀]; · iframe Hpt₀ Hraw₀; ipureintro; exact ⟨hm₀, htok₀⟩
            · iexact Hmut0
          · iframe Hpt_l Hraw_l
      · have hf0 : isNestedMutSlot τ₀ = Bool.false := Bool.eq_false_iff.mpr h0
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hhd, Htl⟩
        icases ih hlen $$ Htl with ⟨%n₀, %v_gb, %shr_gb, %hv_last,
          ⟨%hns_eq, %hhvs_eq, %hm_l, %htok_l⟩, Hmut0, Hpt_l, Hraw_l⟩
        iexists n₀, v_gb, shr_gb, hv_last
        isplitl []; · ipureintro; refine ⟨hns_eq, ?_, hm_l, htok_l⟩
                      conv => lhs; rw [hhvs_eq]
                      simp
        isplitl [Hhd Hmut0]
        · simp only [List.length_cons, List.take_succ_cons, absMutLoanInputsNested, hf0, Bool.false_eq_true, ↓reduceIte]
          iframe Hhd Hmut0
        · iframe Hpt_l Hraw_l

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_append_nested {ctx : NestedResCtx GF}
    {ℓ : Loan} {τ : Ty} {v_gb : LLBC.Val} {shr_gb : ShrList} {hv_last : DataVal}
    (hnest : isNestedMutSlot τ = Bool.true)
    (hemp : ctx.resLoan ℓ v_gb shr_gb hv_last = iprop(emp)) :
    ∀ {xs : List (Loan × Ty)} {hvs : List DataVal} {n₀ : List (LLBC.Val × ShrList)},
      hvs.length = xs.length →
      absNestedLoanResiduals ctx xs hvs n₀ ⊢
        absNestedLoanResiduals ctx (xs ++ [(ℓ, τ)]) (hvs ++ [hv_last]) (n₀ ++ [(v_gb, shr_gb)]) := by
  intro xs
  induction xs with
  | nil =>
    intro hvs n₀ hlen
    cases hvs with
    | cons _ _ => simp at hlen
    | nil =>
      cases n₀ with
      | cons _ _ => dsimp only [absNestedLoanResiduals]; exact BI.false_elim
      | nil =>
        simp only [List.nil_append, absNestedLoanResiduals, hnest, ↓reduceIte]
        rw [hemp]; iintro H; isplitl [H]; · iexact H
        · ipureintro; trivial
  | cons p rest ih =>
    intro hvs n₀ hlen
    cases hvs with
    | nil => simp at hlen
    | cons hv hvs' =>
      rcases p with ⟨ℓ₀, τ₀⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [List.cons_append, absNestedLoanResiduals]
      by_cases h0 : isNestedMutSlot τ₀ = Bool.true
      · simp only [h0, ↓reduceIte]
        cases n₀ with
        | nil => exact BI.false_elim
        | cons nr resRest =>
          rcases nr with ⟨v₀, shr₀⟩
          exact BI.sep_mono .rfl (ih hlen)
      · have hf0 : isNestedMutSlot τ₀ = Bool.false := Bool.eq_false_iff.mpr h0
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
        exact ih hlen

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_extra_eq_base (base : List ((SlotKey × DataTy) × DataVal))
    {k : SlotKey × DataTy} {v₀ : DataVal}
    (hbase : lookupSlotDataVal base k = v₀) :
    ∀ extra : List ((SlotKey × DataTy) × DataVal),
      (∀ x ∈ extra, lookupSlotDataVal base x.1 = x.2) →
      lookupSlotDataVal (extra ++ base) k = v₀
  | [], _ => hbase
  | (k₀, dv₀) :: rest, hex => by
    dsimp only [lookupSlotDataVal, List.cons_append, List.findSome?_cons]
    by_cases he : (k₀ == k) = Bool.true
    · simp only [he, ↓reduceIte]
      have heq : k₀ = k := beq_iff_eq.mp he
      have h1 := hex (k₀, dv₀) (.head _)
      rw [heq, hbase] at h1; exact h1.symm
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
      exact lookupSlotDataVal_extra_eq_base base hbase rest fun x hx => hex x (.tail _ hx)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem map_lookupSlotDataVal_extra_identity
    (slots : List (SlotKey × DataTy)) (tailSlots : List (SlotKey × DataTy))
    (allIns : List DataVal) (extra : List ((SlotKey × DataTy) × DataVal))
    (hnd : (slots ++ tailSlots).Nodup)
    (hlen : allIns.length = (slots ++ tailSlots).length)
    (hex : ∀ x ∈ extra, lookupSlotDataVal ((slots ++ tailSlots).zip allIns) x.1 = x.2) :
    (slots ++ tailSlots).map (lookupSlotDataVal (extra ++ (slots ++ tailSlots).zip allIns)) = allIns := by
  have hzip_len : ((slots ++ tailSlots).zip allIns).length = allIns.length := by
    rw [List.length_zip, hlen, Nat.min_self]
  refine List.ext_getElem (by rw [List.length_map, hlen]) fun i hi1 hi2 => ?_
  rw [List.getElem_map]
  let k := (slots ++ tailSlots)[i]'(by rw [← hlen]; exact hi2)
  have hk_zip : (k, allIns[i]'hi2) ∈ (slots ++ tailSlots).zip allIns := by
    have hz : (k, allIns[i]'hi2) = ((slots ++ tailSlots).zip allIns)[i]'(by rw [hzip_len]; exact hi2) :=
      (List.getElem_zip (l := slots ++ tailSlots) (l' := allIns)).symm
    rw [hz]; exact List.getElem_mem _
  have hlk_base : lookupSlotDataVal ((slots ++ tailSlots).zip allIns) k = allIns[i]'hi2 := by
    refine lookupSlotDataVal_of_mem_nodup ?_ hk_zip
    rw [List.map_fst_zip (Nat.le_of_eq hlen.symm)]; exact hnd
  exact lookupSlotDataVal_extra_eq_base _ hlk_base extra hex

/-! ## Section 3b: `OwnAbsEntryNested` & `ITree` Wrapper Lemmas -/

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dag_preserved_of_map' {ctx : NestedResCtx GF}
    {abs₀ : List RegionAbs} (f : RegionAbs → RegionAbs)
    (hf_id : ∀ B : RegionAbs, (f B).absId = B.absId)
    (hf_waits : ∀ B : RegionAbs, (f B).waitsOn = B.waitsOn)
    (hf_edge : ∀ B : RegionAbs, (f B).edgeOutTys = B.edgeOutTys)
    (hdag : ∀ P ∈ abs₀,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ abs₀, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers) :
    ∀ P ∈ abs₀.map f,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ abs₀.map f, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
  intro P hP
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  obtain ⟨hnd_c, hiff_c, hct_c, hcon_c⟩ := hdag P₀ hP₀
  refine ⟨by rw [hf_id]; exact hnd_c, fun cid => ?_,
    fun cid => by rw [hf_id, hct_c cid]; simp [RegionAbs.edgeOutTysFor, hf_edge],
    by rw [hf_id, hcon_c]; simp [RegionAbs.consumers, hf_edge]⟩
  rw [hf_id, hiff_c cid]
  constructor
  · rintro ⟨C₀, hC₀, rfl, hwait⟩
    exact ⟨f C₀, List.mem_map_of_mem hC₀, hf_id C₀, by rw [hf_waits]; exact hwait⟩
  · rintro ⟨C, hC, rfl, hwait⟩
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    exact ⟨C₀, hC₀, (hf_id C₀).symm, by rw [← hf_waits C₀]; exact hwait⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem wrapBackExpandRefMutNested_congr_edge {E : LeanDev.ITree.Effect}
    {et₀ et₁ : AbsId → AbsId → List DataTy}
    {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar}
    {A A' : RegionAbs} {backA : BackClosure E}
    (hc : A.childOutSlotData et₀ = A.childOutSlotData et₁)
    (hc' : A'.childOutSlotData et₀ = A'.childOutSlotData et₁) :
    wrapBackExpandRefMutNested et₀ ownerId ℓ σ σ₀ r A A' backA =
      wrapBackExpandRefMutNested et₁ ownerId ℓ σ σ₀ r A A' backA := by
  have h1 : A.allInSlotData et₀ = A.allInSlotData et₁ := by
    dsimp only [RegionAbs.allInSlotData]; rw [hc]
  have h2 : A'.allInSlotData et₀ = A'.allInSlotData et₁ := by
    dsimp only [RegionAbs.allInSlotData]; rw [hc']
  funext remVals
  dsimp only [wrapBackExpandRefMutNested]
  rw [h1, h2]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem applyReorgExpandSymRefMutNestedITree_eq {E : LeanDev.ITree.Effect} {R : Type}
    (Ω : State) (h : Hole) (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar)
    (τ₀ : Ty) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
    {dv : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = LeanDev.ITree.ITree.ret dv)
    (hwrap : applyAbsBackWrap? σ (fun A backA =>
        let A_projs := A.expandSymRefMutNested σ σ₀ r
        let A' := if A.absId == ownerId then { A_projs with vals := A_projs.vals ++ [.loanMut ℓ τ₀] } else A_projs
        wrapBackExpandRefMutNested Ω.edgeChildTysOf ownerId ℓ σ σ₀ r A A' backA)
      Ω.abs (ρ.setVar (.sym σ₀) dv) = some ρ₂) :
    applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k ρ = k ρ₂ := by
  dsimp only [applyReorgExpandSymRefMutNestedITree]
  rw [hf]; dsimp only [Option.getD]; rw [hfρ, LeanDev.ITree.bind_ret]
  rw [hwrap]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem wpWithFail_applyReorgExpandSymRefMutNestedITree
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset) (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (Ω : State) (h : Hole) (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar)
    (τ₀ : Ty) (k : ContITree Eff R_eff) (ρ : SemEnv Eff)
    {f_h : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {dv : DataVal} {ρ₂ : SemEnv Eff}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = LeanDev.ITree.ITree.ret dv)
    (hwrap : applyAbsBackWrap? σ (fun A backA =>
        let A_projs := A.expandSymRefMutNested σ σ₀ r
        let A' := if A.absId == ownerId then { A_projs with vals := A_projs.vals ++ [.loanMut ℓ τ₀] } else A_projs
        wrapBackExpandRefMutNested Ω.edgeChildTysOf ownerId ℓ σ σ₀ r A A' backA)
      Ω.abs (ρ.setVar (.sym σ₀) dv) = some ρ₂)
    (Φ : R_eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
        (applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k ρ) Φ =
      LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (k ρ₂) Φ := by
  rw [applyReorgExpandSymRefMutNestedITree_eq Ω h ownerId ℓ σ σ₀ r τ₀ k ρ hf hfρ hwrap]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem inPlusPending_no_childOut' (A : RegionAbs) (hvs : List DataVal)
    (pid cid : AbsId) (i : Nat) :
    ∀ e ∈ (A.inSlotData ++ A.pendingProjLoansData).zip hvs,
      e.1.1 ≠ SlotKey.childOut pid cid i := by
  intro e he heq
  have hm := (List.of_mem_zip he).1
  simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, RegionAbs.pendingProjLoansData,
    List.mem_append, List.mem_map, List.mem_filterMap] at hm
  rcases hm with (⟨p, _, hp⟩ | ⟨p, _, hp⟩) | ⟨p, _, hp⟩
  · rw [← hp] at heq; cases heq
  · have hpj : ∀ p : AbsProj, ∀ x, p.projLoansSlotData? = some x → x.1 ≠ SlotKey.childOut pid cid i := by
      intro q x hx h; cases q <;> simp [AbsProj.projLoansSlotData?] at hx
      obtain ⟨_, _, hx_eq⟩ := hx; rw [← hx_eq] at h; cases h
    exact hpj p e.1 hp heq
  · have hpp : ∀ p : AbsProj, ∀ x, p.pendingProjLoansSlotData? = some x → x.1 ≠ SlotKey.childOut pid cid i := by
      intro q x hx h; cases q <;> simp [AbsProj.pendingProjLoansSlotData?] at hx
      obtain ⟨_, _, hx_eq⟩ := hx; rw [← hx_eq] at h; cases h
    exact hpp p e.1 hp heq

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_childOut_all' {pid cid : AbsId} {i : Nat} {dty : DataTy}
    {applied pfx₀ pfx₁ sfx : List ((SlotKey × DataTy) × DataVal)}
    (hp₀ : ∀ e ∈ pfx₀, e.1.1 ≠ SlotKey.childOut pid cid i)
    (hp₁ : ∀ e ∈ pfx₁, e.1.1 ≠ SlotKey.childOut pid cid i) :
    lookupSlotDataVal (applied ++ (pfx₀ ++ sfx)) (SlotKey.childOut pid cid i, dty) =
      lookupSlotDataVal (applied ++ (pfx₁ ++ sfx)) (SlotKey.childOut pid cid i, dty) := by
  have hnone : ∀ l : List ((SlotKey × DataTy) × DataVal),
      (∀ e ∈ l, e.1.1 ≠ SlotKey.childOut pid cid i) →
      l.findSome? (fun x => if (x.1 == (SlotKey.childOut pid cid i, dty)) = Bool.true then some x.2 else none) = none := by
    intro l hl; rw [List.findSome?_eq_none_iff]; rintro ⟨⟨k', d'⟩, v'⟩ hm
    have hne : k' ≠ SlotKey.childOut pid cid i := hl _ hm
    have hb : ((k', d') == (SlotKey.childOut pid cid i, dty)) = Bool.false :=
      beq_false_of_ne (fun he => hne (congrArg Prod.fst he))
    simp [hb]
  dsimp only [lookupSlotDataVal]
  simp only [List.findSome?_append, hnone pfx₀ hp₀, hnone pfx₁ hp₁, Option.none_or]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMap_expandSymRefMutNested_same_slots (σ σ₀ : SymId) (r : RegionVar)
    (ps : List AbsProj) :
    (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).filterMap AbsProj.pendingProjLoansSlotData? =
      ps.filterMap AbsProj.pendingProjLoansSlotData? ∧
    (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).filterMap AbsProj.pendingProjBorrowsSlotData? =
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? ∧
    (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).filterMap AbsProj.projBorrowsSlotData? =
      ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [List.flatMap_cons, AbsProj.expandSymRefMutNested, List.singleton_append,
        List.filterMap_cons, ih1, ih2, ih3, true_and]
    | projLoans s t R =>
      rw [List.flatMap_cons]
      have hnone : ∀ q ∈ AbsProj.expandSymRefMutNested σ σ₀ r (.projLoans s t R),
          q.pendingProjLoansSlotData? = none ∧
          q.pendingProjBorrowsSlotData? = none ∧
          q.projBorrowsSlotData? = none := by
        intro q hq
        have hp := absProj_expandSymRefMutNested_pending_loans_only σ σ₀ r s t R q hq
        have hnb : q.isProjBorrows = Bool.false := by
          cases t with
          | refMut _ _ =>
            dsimp only [AbsProj.expandSymRefMutNested] at hq
            split at hq
            · split at hq
              · cases hq
              · split at hq
                · simp only [List.mem_singleton] at hq; subst hq; rfl
                · cases hq
            · simp only [List.mem_singleton] at hq; subst hq; rfl
          | _ => simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hq; subst hq; rfl
        cases q with
        | projLoans _ _ _ => exact ⟨rfl, rfl, rfl⟩
        | projBorrows _ _ _ => cases hnb
        | pendingProjLoans _ _ _ => cases hp.1
        | pendingProjBorrows _ _ _ => cases hp.2
      have hf_emp : ∀ {α : Type} (g : AbsProj → Option α),
          (∀ q ∈ AbsProj.expandSymRefMutNested σ σ₀ r (.projLoans s t R), g q = none) →
          (AbsProj.expandSymRefMutNested σ σ₀ r (.projLoans s t R)).filterMap g = [] := by
        intro α g hg; rw [List.filterMap_eq_nil_iff]; exact hg
      simp only [List.filterMap_append, List.filterMap_cons,
        AbsProj.pendingProjLoansSlotData?, AbsProj.pendingProjBorrowsSlotData?, AbsProj.projBorrowsSlotData?]
      exact ⟨by rw [hf_emp _ (fun q hq => (hnone q hq).1), List.nil_append, ih1],
             by rw [hf_emp _ (fun q hq => (hnone q hq).2.1), List.nil_append, ih2],
             by rw [hf_emp _ (fun q hq => (hnone q hq).2.2), List.nil_append, ih3]⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPending_flatMap_expandSymRefMutNested {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)}
    (σ σ₀ : SymId) (r : RegionVar) (ps : List AbsProj) (hvs : List DataVal) :
    absPendingProjShrInputs (GF := GF) γt ctx (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) =
      absPendingProjShrInputs γt ctx ps ∧
    absPendingProjInputs (GF := GF) γt ctx (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs =
      absPendingProjInputs γt ctx ps hvs ∧
    absPendingProjShrOutputs (GF := GF) γt M ctx (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) =
      absPendingProjShrOutputs γt M ctx ps ∧
    absPendingProjOutputs (GF := GF) γt M ctx inTable (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs =
      absPendingProjOutputs γt M ctx inTable ps hvs := by
  induction ps generalizing hvs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    cases p with
    | projBorrows _ _ _ =>
      dsimp only [List.flatMap_cons, AbsProj.expandSymRefMutNested, List.singleton_append,
        absPendingProjShrInputs, absPendingProjInputs, absPendingProjShrOutputs, absPendingProjOutputs]
      exact ih hvs
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, show AbsProj.expandSymRefMutNested σ σ₀ r (.pendingProjLoans ℓ τ R) = [.pendingProjLoans ℓ τ R] from rfl,
        List.singleton_append]
      dsimp only [absPendingProjShrInputs, absPendingProjShrOutputs]
      refine ⟨congrArg _ (ih hvs).1, ?_, (ih hvs).2.2.1, ?_⟩
      · cases hvs with
        | nil =>
          dsimp only [absPendingProjInputs]
          cases giveBackDataTy? R τ
          · dsimp only; rw [(ih []).2.1]
          · rfl
        | cons hv hvs' =>
          dsimp only [absPendingProjInputs]
          cases giveBackDataTy? R τ
          · dsimp only; rw [(ih (hv :: hvs')).2.1]
          · dsimp only; rw [(ih hvs').2.1]
      · dsimp only [absPendingProjOutputs]; exact (ih hvs).2.2.2
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, show AbsProj.expandSymRefMutNested σ σ₀ r (.pendingProjBorrows ℓ τ R) = [.pendingProjBorrows ℓ τ R] from rfl,
        List.singleton_append]
      dsimp only [absPendingProjShrInputs, absPendingProjInputs, absPendingProjShrOutputs]
      refine ⟨(ih hvs).1, (ih hvs).2.1, congrArg _ (ih hvs).2.2.1, ?_⟩
      dsimp only [absPendingProjOutputs]
      cases giveBackDataTy? R τ with
      | none => dsimp only; rw [(ih hvs).2.2.2]
      | some _ =>
        dsimp only
        cases hvs with
        | nil => rfl
        | cons _ _ => dsimp only; rw [(ih _).2.2.2]
    | projLoans s t R =>
      rw [List.flatMap_cons]
      have hstep : ∀ qs : List AbsProj,
          (∀ q ∈ qs, q.isPendingProjLoans = Bool.false ∧ q.isPendingProjBorrows = Bool.false) →
          absPendingProjShrInputs (GF := GF) γt ctx (qs ++ ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) =
            absPendingProjShrInputs γt ctx (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) ∧
          absPendingProjInputs (GF := GF) γt ctx (qs ++ ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs =
            absPendingProjInputs γt ctx (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs ∧
          absPendingProjShrOutputs (GF := GF) γt M ctx (qs ++ ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) =
            absPendingProjShrOutputs γt M ctx (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) ∧
          absPendingProjOutputs (GF := GF) γt M ctx inTable (qs ++ ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs =
            absPendingProjOutputs γt M ctx inTable (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs := by
        intro qs hqs
        induction qs with
        | nil => exact ⟨rfl, rfl, rfl, rfl⟩
        | cons q qs ihq =>
          rcases hqs q (.head _) with ⟨hq1, hq2⟩
          rcases ihq (fun z hz => hqs z (.tail _ hz)) with ⟨i1, i2, i3, i4⟩
          cases q <;> simp [AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hq1 hq2
          all_goals exact ⟨i1, i2, i3, i4⟩
      rcases hstep (AbsProj.expandSymRefMutNested σ σ₀ r (.projLoans s t R))
        (absProj_expandSymRefMutNested_pending_loans_only σ σ₀ r s t R) with ⟨s1, s2, s3, s4⟩
      rcases ih hvs with ⟨i1, i2, i3, i4⟩
      exact ⟨s1.trans i1, s2.trans i2, s3.trans i3, s4.trans i4⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjOut_flatMap_expandSymRefMutNested {γt : LLBC.ThreadId}
    {S_sym S_sym' : SymCtx} {σ σ₀ : SymId} {r : RegionVar}
    (ps : List AbsProj) (hvs : List DataVal)
    (hno_pb : ∀ τ' R', AbsProj.projBorrows σ τ' R' ∈ ps → False)
    (hS_other : ∀ p ∈ ps, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId) :
    absProjShrOutputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) =
      absProjShrOutputs γt S_sym ps ∧
    absProjMutOutputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs =
      absProjMutOutputs γt S_sym ps hvs := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have hno_pb' : ∀ τ' R', AbsProj.projBorrows σ τ' R' ∈ ps → False := fun τ' R' h => hno_pb τ' R' (.tail _ h)
    have hS' : ∀ q ∈ ps, q.isPending = Bool.false → q.symId ≠ σ → S_sym' q.symId = S_sym q.symId :=
      fun q hq => hS_other q (.tail _ hq)
    cases p with
    | projBorrows s t R =>
      have hne : s ≠ σ := fun he => hno_pb t R (he ▸ .head _)
      have hSeq : S_sym' s = S_sym s := hS_other (.projBorrows s t R) (.head _) rfl hne
      rw [List.flatMap_cons, show AbsProj.expandSymRefMutNested σ σ₀ r (.projBorrows s t R) = [.projBorrows s t R] from rfl,
        List.singleton_append]
      dsimp only [absProjShrOutputs, absProjMutOutputs]
      have hat : projShrAtom (GF := GF) γt S_sym' s t R = projShrAtom γt S_sym s t R := by
        dsimp only [projShrAtom]; rw [hSeq]
      rcases ih hvs hno_pb' hS' with ⟨i1, i2⟩
      refine ⟨by rw [hat, i1], ?_⟩
      cases hgb : giveBackDataTy? R t with
      | none => dsimp only; exact i2
      | some _ =>
        dsimp only
        cases hvs with
        | nil => rfl
        | cons hv hvs' =>
          dsimp only
          have hm : projMutAtom (GF := GF) γt S_sym' s t R hv = projMutAtom γt S_sym s t R hv := by
            dsimp only [projMutAtom]; rw [hSeq]
          rw [hm, (ih hvs' hno_pb' hS').2]
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, show AbsProj.expandSymRefMutNested σ σ₀ r (.pendingProjLoans ℓ τ R) = [.pendingProjLoans ℓ τ R] from rfl,
        List.singleton_append]
      dsimp only [absProjShrOutputs, absProjMutOutputs]
      exact ih hvs hno_pb' hS'
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, show AbsProj.expandSymRefMutNested σ σ₀ r (.pendingProjBorrows ℓ τ R) = [.pendingProjBorrows ℓ τ R] from rfl,
        List.singleton_append]
      dsimp only [absProjShrOutputs, absProjMutOutputs]
      exact ih hvs hno_pb' hS'
    | projLoans s t R =>
      rw [List.flatMap_cons]
      have hskip : ∀ qs : List AbsProj,
          (∀ q ∈ qs, q.isProjBorrows = Bool.false) →
          absProjShrOutputs (GF := GF) γt S_sym' (qs ++ ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) =
            absProjShrOutputs γt S_sym' (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) ∧
          absProjMutOutputs (GF := GF) γt S_sym' (qs ++ ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs =
            absProjMutOutputs γt S_sym' (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)) hvs := by
        intro qs hqs
        induction qs with
        | nil => exact ⟨rfl, rfl⟩
        | cons q qs ihq =>
          have hq := hqs q (.head _)
          rcases ihq (fun z hz => hqs z (.tail _ hz)) with ⟨j1, j2⟩
          cases q with
          | projBorrows _ _ _ => cases hq
          | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ⟨j1, j2⟩
      have hnb : ∀ q ∈ AbsProj.expandSymRefMutNested σ σ₀ r (.projLoans s t R), q.isProjBorrows = Bool.false := by
        intro q hq
        cases t with
        | refMut _ _ =>
          dsimp only [AbsProj.expandSymRefMutNested] at hq
          split at hq
          · split at hq
            · cases hq
            · split at hq
              · simp only [List.mem_singleton] at hq; subst hq; rfl
              · cases hq
          · simp only [List.mem_singleton] at hq; subst hq; rfl
        | _ => simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hq; subst hq; rfl
      rcases hskip _ hnb with ⟨s1, s2⟩
      rcases ih hvs hno_pb' hS' with ⟨i1, i2⟩
      exact ⟨s1.trans i1, s2.trans i2⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutInputs_congr_symCtx' {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx} :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      (∀ p ∈ ps, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId) →
      absProjMutInputs (GF := GF) γt S_sym' ps hvs = absProjMutInputs γt S_sym ps hvs := by
  intro ps hvs hps; induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    have hps' : ∀ q ∈ ps, q.isPending = Bool.false → S_sym' q.symId = S_sym q.symId := fun q hq => hps q (.tail _ hq)
    cases p with
    | projLoans s t R =>
      dsimp only [absProjMutInputs]
      have hSeq : S_sym' s = S_sym s := hps (.projLoans s t R) (.head _) rfl
      cases giveBackDataTy? R t with
      | none => dsimp only; exact ih hvs hps'
      | some _ =>
        dsimp only; cases hvs with | nil => rfl | cons hv hvs' =>
          dsimp only; rw [show projMutAtom (GF := GF) γt S_sym' s t R hv = projMutAtom γt S_sym s t R hv from by
            dsimp only [projMutAtom]; rw [hSeq], ih hvs' hps']
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs hps'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem regionAbs_inSlotData_length_eq_numInSlots (X : RegionAbs) :
    X.inSlotData.length = X.numInSlots := by
  rw [RegionAbs.numInSlots_eq]
  dsimp only [RegionAbs.inSlotData]
  rw [List.length_append, List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]
  rfl

private theorem absPending_remove_projLoans {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)}
    (s : SymId) (t : Ty) (R : List RegionVar) (p1 p2 : List AbsProj) (hvs : List DataVal) :
    absPendingProjInputs (GF := GF) γt ctx (p1 ++ [.projLoans s t R] ++ p2) hvs =
      absPendingProjInputs γt ctx (p1 ++ p2) hvs ∧
    absPendingProjOutputs (GF := GF) γt M ctx inTable (p1 ++ [.projLoans s t R] ++ p2) hvs =
      absPendingProjOutputs γt M ctx inTable (p1 ++ p2) hvs ∧
    absPendingProjShrInputs (GF := GF) γt ctx (p1 ++ [.projLoans s t R] ++ p2) =
      absPendingProjShrInputs γt ctx (p1 ++ p2) ∧
    absPendingProjShrOutputs (GF := GF) γt M ctx (p1 ++ [.projLoans s t R] ++ p2) =
      absPendingProjShrOutputs γt M ctx (p1 ++ p2) := by
  induction p1 generalizing hvs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons q p1 ih =>
    cases q with
    | projLoans _ _ _ | projBorrows _ _ _ => exact ih hvs
    | pendingProjLoans ℓ τ Rq =>
      dsimp only [List.cons_append, absPendingProjInputs, absPendingProjOutputs,
        absPendingProjShrInputs, absPendingProjShrOutputs]
      rw [List.append_assoc] at ih ⊢
      refine ⟨?_, (ih hvs).2.1, congrArg _ (ih hvs).2.2.1, (ih hvs).2.2.2⟩
      cases giveBackDataTy? Rq τ with
      | none =>
        cases hvs <;> dsimp only [absPendingProjInputs]
        · rw [(ih []).1]
        · rw [(ih _).1]
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons _ _ => dsimp only [absPendingProjInputs]; rw [(ih _).1]
    | pendingProjBorrows ℓ τ Rq =>
      dsimp only [List.cons_append, absPendingProjInputs, absPendingProjOutputs,
        absPendingProjShrInputs, absPendingProjShrOutputs]
      rw [List.append_assoc] at ih ⊢
      refine ⟨(ih hvs).1, ?_, (ih hvs).2.2.1, congrArg _ (ih hvs).2.2.2⟩
      cases giveBackDataTy? Rq τ with
      | none =>
        cases hvs <;> dsimp only [absPendingProjOutputs]
        · rw [(ih []).2.1]
        · rw [(ih _).2.1]
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons _ _ => dsimp only [absPendingProjOutputs]; rw [(ih _).2.1]

private theorem OwnAbsEntryNested.expandSymRefMutNested_owner {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List AbsProj} {ownerId : AbsId} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {R_reg : List RegionVar} {ℓ : Loan} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {shrOrig : ShrList}
    {r_sym : SymReal} {backA : BackClosure Eff}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hAid : A.absId = ownerId)
    (hprojs : A.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hbor : τ₀.hasBorrows = Bool.true)
    (hshape : τ₀.nestedMutShapeOk = Bool.true)
    (hnoOtherOwner : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
    (hnoOwnerRef : τ₀.hasShrBorrows = Bool.false ∨ τ₀.containsAnyRegion R_reg = Bool.false)
    (hS_old : S_sym σ = some r_sym)
    (hlv : r_sym.lv = .borrowMut ℓ_pl v_in)
    (hshrOrig : r_sym.shrOrig = shrOrig)
    (hno_reg : ∀ R' τ₀', EqUpToRegions τ₀' τ₀ → τ₀'.containsAnyRegion R' = Bool.false →
      (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R' shrOrig τ₀' v_in)
    (hS_other : ∀ p ∈ A.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hno_pb : ∀ τ' R', AbsProj.projBorrows σ τ' R' ∈ A.projs → False)
    (hL_new : L' ℓ = ℓ_pl)
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (hnd_allIn' : (({ A with vals := A.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf }).allInSlotData ctx.edgeChildTys).Nodup)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hemp_res : ∀ v_gb shr_gb hv_last, ctx.resLoan ℓ v_gb shr_gb hv_last = iprop(emp))
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId =
      some (wrapBackExpandRefMutNested ctx.edgeChildTys ownerId ℓ σ σ₀ r A
        { A with vals := A.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } backA)) :
    let A' := { A with vals := A.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf }
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L' S S_sym' ρ' ctx q_req f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro A'
  have hnest : isNestedMutSlot τ₀ = Bool.true := by simp [isNestedMutSlot, hbor, hshape]
  have hmut_tys_A' : regionAbsLoanMutTys A' = regionAbsLoanMutTys A ++ [(ℓ, τ₀)] := by
    simp [A', regionAbsLoanMutTys, List.flatMap_append, activeLoanMutTys]
  have hbor_tys_A' : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    simp [A', regionAbsBorrowMutTys, List.flatMap_append, activeBorrowMutTys]
  have hnlm_A' : A'.numLoansMut = A.numLoansMut + 1 := by
    rw [← regionAbsLoanMutTys_length A', hmut_tys_A', List.length_append, List.length_singleton, regionAbsLoanMutTys_length A]
  have hnbm_A' : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor_tys_A', regionAbsBorrowMutTys_length A]
  have hbshr_A' : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ' := fun ℓ' => by
    simp [A', RegionAbs.containsTopBorrowShrRes, List.any_append, Val.containsTopBorrowShrRes]
  have hgb : giveBackDataTy? R_reg (.refMut r τ₀) = some (eraseTyData τ₀) := by
    simp [giveBackDataTy?, hmemReg]
  have hppj_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    simp only [RegionAbs.pendingProjLoansData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjLoansSlotData?, List.filterMap_nil, List.append_nil]
  have hch_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
  have hpb_A' : A'.projBorrowsData = A.projBorrowsData := by
    simp only [RegionAbs.projBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.projBorrowsSlotData?, List.filterMap_nil, List.append_nil]
  have hpbd_A' : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    simp only [RegionAbs.pendingProjBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjBorrowsSlotData?, List.filterMap_nil, List.append_nil]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hnbm_A']; dsimp only [RegionAbs.projBorrowsData] at hpb_A' ⊢; rw [hpb_A']
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hbm : A'.borrowsMutData = A.borrowsMutData := by
      simp [A', RegionAbs.borrowsMutData, List.flatMap_append, Val.activeBorrowsMutData]
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, hbm, hpb_A', hpbd_A']
  have hS_other_pre : ∀ p ∈ pre ++ suf, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId :=
    fun p hp hnp => hS_other p (by rw [hprojs]; exact List.mem_append.mpr (by
      rcases List.mem_append.mp hp with h1 | h2
      · exact .inl (List.mem_append_left _ h1)
      · exact .inr h2)) hnp (fun he => by
      cases p with
      | projLoans _ _ _ => exact hnoOtherOwner _ hp ⟨rfl, he⟩
      | projBorrows s t R => exact hno_pb t R (by rw [hprojs]; exact List.mem_append.mpr (by
          rcases List.mem_append.mp hp with h1 | h2
          · exact .inl (List.mem_append_left _ (he ▸ h1))
          · exact .inr (he ▸ h2)))
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hnp)
  dsimp only [OwnAbsEntryNested]
  have hisStatic_own : A'.isStatic = A.isStatic := rfl
  rw [hisStatic_own]
  by_cases hs_own : A.isStatic = Bool.true
  · simp only [hs_own, ↓reduceIte]
    iintro ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    rw [hprojs] at hp; simp at hp
  have hns_own : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_own
  simp only [hns_own, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ' hT => by
      have hnt : NestedShrTriple A.vals ℓ_s p ℓ' := by
        rcases hT with ⟨v, hv, htv⟩; simp only [A', List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl; exact ⟨v, hv, htv⟩; simp [valShrTriples] at htv
      exact ⟨ℓ_s, ℓ', hnt, hL_old ℓ_s (NestedShrTriple.regionAbs_containsLoan hnt).1,
        hL_old ℓ' (NestedShrTriple.regionAbs_containsLoan hnt).2, rfl⟩) $$ Hag
  iexists (wrapBackExpandRefMutNested ctx.edgeChildTys ownerId ℓ σ σ₀ r A A' backA),
    rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; refine ⟨hback_new, fun ℓ' hs => ?_, hdisj, hex⟩
    have hq_mem := hq ℓ' hs; dsimp only [RegionAbs.containsLoanShr] at hq_mem
    simp [A', RegionAbs.containsLoanShr, List.any_append, hq_mem]
  iframe Hraw Hpsh Hpmh Hres
  let loansA := A.loansMutData.map (fun (ℓ', τ') => (SlotKey.loan ℓ', τ'))
  let preSlots := pre.filterMap AbsProj.projLoansSlotData?
  let sufSlots := suf.filterMap AbsProj.projLoansSlotData?
  have hlen_loansA : loansA.length = A.numLoansMut := by simp [loansA, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]
  have hin_A : A.inSlotData = loansA ++ preSlots ++ [(SlotKey.symProj σ R_reg, eraseTyData τ₀)] ++ sufSlots := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.projLoansSlotData?, hgb, Option.map_some, List.filterMap_nil, loansA, preSlots, sufSlots, List.append_assoc]
  have hin_A' : A'.inSlotData = loansA ++ [(SlotKey.loan ℓ, eraseTyData τ₀)] ++ (preSlots ++ sufSlots) := by
    simp only [A', RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, List.flatMap_append,
      List.flatMap_cons, Val.activeLoansMutData, List.flatMap_nil,
      List.map_append, List.map_cons, List.map_nil, List.filterMap_append, List.nil_append, loansA, preSlots, sufSlots, List.append_assoc]
  have hlen_in_eq : A'.inSlotData.length = A.inSlotData.length := by
    rw [hin_A', hin_A]; simp only [List.length_append, List.length_singleton]; omega
  have hnin_eq : A'.numInSlots = A.numInSlots := by
    rw [← regionAbs_inSlotData_length_eq_numInSlots A', ← regionAbs_inSlotData_length_eq_numInSlots A, hlen_in_eq]
  have hnot_slot : (SlotKey.symProj σ R_reg, eraseTyData τ₀) ∉ A'.allInSlotData ctx.edgeChildTys := by
    intro hm
    simp only [RegionAbs.allInSlotData, hin_A', hppj_eq, hch_eq, List.mem_append] at hm
    rcases hm with (((hm | hm) | (hm | hm)) | hm) | hm
    · obtain ⟨⟨_, _⟩, _, he⟩ := List.mem_map.mp hm; cases he
    · simp only [List.mem_singleton] at hm; cases hm
    · obtain ⟨p, hp, hsp⟩ := List.mem_filterMap.mp hm
      cases p with
      | projLoans σ₁ _ _ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsp
        obtain ⟨_, _, he⟩ := hsp; exact hnoOtherOwner (.projLoans σ₁ _ _) (List.mem_append_left _ hp) ⟨rfl, (SlotKey.symProj.inj (congrArg Prod.fst he)).1⟩
      | _ => simp [AbsProj.projLoansSlotData?] at hsp
    · obtain ⟨p, hp, hsp⟩ := List.mem_filterMap.mp hm
      cases p with
      | projLoans σ₁ _ _ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsp
        obtain ⟨_, _, he⟩ := hsp; exact hnoOtherOwner (.projLoans σ₁ _ _) (List.mem_append_right _ hp) ⟨rfl, (SlotKey.symProj.inj (congrArg Prod.fst he)).1⟩
      | _ => simp [AbsProj.projLoansSlotData?] at hsp
    · obtain ⟨p, _, hsp⟩ := List.mem_filterMap.mp hm
      cases p with
      | pendingProjLoans _ _ _ =>
        dsimp only [AbsProj.pendingProjLoansSlotData?] at hsp
        obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hsp
        cases (congrArg Prod.fst heq)
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.pendingProjLoansSlotData?] at hsp
    · obtain ⟨pid, _, hm'⟩ := List.mem_flatMap.mp hm
      rw [List.mem_mapIdx] at hm'; obtain ⟨i, _, heq⟩ := hm'; cases heq
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ'; rw [hbshr_A']; exact hfout ℓ'
  have hbag_in : ∀ ls_in, shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in := fun ls_in =>
    shrTokBag_congr_loanMap fun ℓ' _ hs => hL_old ℓ' (RegionAbs.containsLoan_of_containsLoanShr (hq ℓ' hs))
  have hbag_out : ∀ ls_out, shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out := fun ls_out =>
    shrTokBag_congr_loanMap fun ℓ' _ hs =>
      (hL_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes
        (RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes ((hfout ℓ') ▸ hs)))).symm
  have hS_pre_eq : absProjShrInputs (GF := GF) γt S_sym' (pre ++ suf) = absProjShrInputs γt S_sym (pre ++ suf) := by
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId) →
        absProjShrInputs (GF := GF) γt S_sym' ps = absProjShrInputs γt S_sym ps from h (pre ++ suf) hS_other_pre
    intro ps hps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih fun q hq => hps q (.tail _ hq)
      cases p with
      | projLoans s t R =>
        have hSeq : S_sym' s = S_sym s := hps (.projLoans s t R) (.head _) rfl
        dsimp only [absProjShrInputs, projShrAtom]
        rw [hSeq, ih']
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
  have hpsi_ent : absProjShrInputs (GF := GF) γt S_sym' A'.projs ⊢ absProjShrInputs γt S_sym A.projs := by
    dsimp only [A']; rw [hS_pre_eq, hprojs, List.append_assoc]
    iintro Hpsi'
    icases (absProjShrInputs_append pre suf).1 $$ Hpsi' with ⟨Hpre, Hsuf⟩
    iapply (absProjShrInputs_append pre ([.projLoans σ (.refMut r τ₀) R_reg] ++ suf)).2
    isplitl [Hpre]; · iexact Hpre
    · dsimp only [List.singleton_append, absProjShrInputs, projShrAtom]
      rw [hS_old]; dsimp only; rw [hlv, hshrOrig, ProjResShr_refMut]
      isplitl []
      · rcases hnoOwnerRef with hns | hnc
        · simp only [Ty.hasRef_eq_false_of_hasShrBorrows_false hns, Bool.false_eq_true, ↓reduceIte]
          ipureintro; trivial
        · split
          · exact hno_reg R_reg τ₀ (EqUpToRegions.refl τ₀) hnc
          · ipureintro; trivial
      · iexact Hsuf
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs = absProjShrOutputs γt S_sym' A'.projs := by
    have h1 : ∀ p1 p2, (∀ p ∈ p1 ++ p2, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId) →
        absProjShrOutputs (GF := GF) γt S_sym (p1 ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ p2) =
        absProjShrOutputs γt S_sym' (p1 ++ p2) := by
      intro p1 p2 hps; induction p1 with
      | nil =>
        dsimp only [List.nil_append, List.singleton_append, absProjShrOutputs]
        clear hS_pre_eq hpsi_ent hprojs hno_pb hS_other hS_other_pre
        induction p2 with
        | nil => rfl
        | cons q p2 ih2 =>
          have ih2' := ih2 fun z hz => hps z (.tail _ hz)
          cases q with
          | projBorrows s t R =>
            have hSeq : S_sym' s = S_sym s := hps (.projBorrows s t R) (.head _) rfl
            dsimp only [absProjShrOutputs, projShrAtom]; rw [hSeq, ih2']
          | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih2'
      | cons q p1 ih1 =>
        have ih1' := ih1 fun z hz => hps z (by
          rcases List.mem_append.mp hz with h1 | h2
          · exact List.mem_append_left _ (.tail _ h1)
          · exact List.mem_append_right _ h2)
        cases q with
        | projBorrows s t R =>
          have hSeq : S_sym' s = S_sym s := hps (.projBorrows s t R) (List.mem_append_left _ (.head _)) rfl
          dsimp only [List.cons_append, absProjShrOutputs, projShrAtom]
          rw [hSeq, ih1']
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih1'
    dsimp only [A']; rw [hprojs]; exact h1 pre suf hS_other_pre
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := by
    intro hvs
    have h1 : ∀ p1 p2 hvs, (∀ p ∈ p1 ++ p2, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId) →
        absProjMutOutputs (GF := GF) γt S_sym (p1 ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ p2) hvs =
        absProjMutOutputs γt S_sym' (p1 ++ p2) hvs := by
      intro p1 p2 hvs hps; induction p1 generalizing hvs with
      | nil =>
        dsimp only [List.nil_append, List.singleton_append, absProjMutOutputs]
        clear hS_pre_eq hpsi_ent hpso_same hprojs hno_pb hS_other hS_other_pre
        induction p2 generalizing hvs with
        | nil => cases hvs <;> rfl
        | cons q p2 ih2 =>
          have hps2 : ∀ z ∈ p2, z.isPending = Bool.false → S_sym' z.symId = S_sym z.symId :=
            fun z hz => hps z (.tail _ hz)
          cases q with
          | projBorrows s t R =>
            have hSeq : S_sym' s = S_sym s := hps (.projBorrows s t R) (.head _) rfl
            dsimp only [absProjMutOutputs]
            cases giveBackDataTy? R t with
            | none => dsimp only; exact ih2 hvs hps2
            | some _ =>
              dsimp only
              cases hvs with
              | nil => rfl
              | cons hv hvs' =>
                dsimp only; rw [show projMutAtom (GF := GF) γt S_sym s t R hv = projMutAtom γt S_sym' s t R hv from by
                  dsimp only [projMutAtom]; rw [hSeq], ih2 hvs' hps2]
          | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih2 hvs hps2
      | cons q p1 ih1 =>
        have hps1 : ∀ z ∈ p1 ++ p2, z.isPending = Bool.false → S_sym' z.symId = S_sym z.symId :=
          fun z hz => hps z (by rcases List.mem_append.mp hz with h1 | h2; exact List.mem_append_left _ (.tail _ h1); exact List.mem_append_right _ h2)
        cases q with
        | projBorrows s t R =>
          have hSeq : S_sym' s = S_sym s := hps (.projBorrows s t R) (List.mem_append_left _ (.head _)) rfl
          dsimp only [List.cons_append, absProjMutOutputs]
          cases giveBackDataTy? R t with
          | none => dsimp only; exact ih1 hvs hps1
          | some _ =>
            dsimp only
            cases hvs with
            | nil => rfl
            | cons hv hvs' =>
              dsimp only; rw [show projMutAtom (GF := GF) γt S_sym s t R hv = projMutAtom γt S_sym' s t R hv from by
                dsimp only [projMutAtom]; rw [hSeq], ih1 hvs' hps1]
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih1 hvs hps1
    dsimp only [A']; rw [hprojs]; exact h1 pre suf hvs hS_other_pre
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnc Hshr' Hraw0 Hpsh0 Hpsi' Hpend_s Hch_s HexShrIn
    ihave Hshr := hbag_in ls_in $$ Hshr'
    ihave Hpsi := hpsi_ent $$ Hpsi'
    irevert Hpend_s Hch_s
    dsimp only [A']; rw [← (absPending_remove_projLoans (M := M) (inTable := []) σ (.refMut r τ₀) R_reg pre suf []).2.2.1, ← hprojs]
    iintro Hpend_s Hch_s
    imod Hrel $$ %hp %ls_in %hnc Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iapply hbag_out ls_out $$ Hshr_out
    isplitl [Hpso]; · rw [← hpso_same]; iexact Hpso
    isplitl [Hpend_so]; · irevert Hpend_so; rw [hprojs, (absPending_remove_projLoans (inTable := []) σ (.refMut r τ₀) R_reg pre suf []).2.2.2]; iintro Hpend_so; iexact Hpend_so
    · iframe Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩
      Hwp Hmut' Hpmut' Hpend' Hch' HchShr Hpm Hres0 HexIn HexShrIn Hshr' Hraw0 Hpsh0 Hpsi'
    have hlen_in_le : A'.inSlotData.length ≤ allIns.length := by
      rw [hlen_rem]; conv => rhs; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
      exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
    have hlen_loansA_le : A.numLoansMut + 1 ≤ allIns.length := by
      refine Nat.le_trans ?_ hlen_in_le; rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega
    let dv_ℓ := allIns[A.numLoansMut]'(by omega)
    let remTable := (A'.allInSlotData ctx.edgeChildTys).zip allIns
    have hnd_rem : (remTable.map Prod.fst).Nodup := by
      rw [List.map_fst_zip (Nat.le_of_eq hlen_rem.symm)]; exact hnd_allIn'
    have h1_lt : A.numLoansMut < A'.inSlotData.length := by
      rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega
    have hlt_all : A.numLoansMut < (A'.allInSlotData ctx.edgeChildTys).length := by
      dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]; omega
    have hdv_lookup : lookupSlotDataVal remTable (.loan ℓ, eraseTyData τ₀) = dv_ℓ := by
      refine lookupSlotDataVal_of_mem_nodup hnd_rem ?_
      have hidx : (A'.allInSlotData ctx.edgeChildTys)[A.numLoansMut]'hlt_all = (.loan ℓ, eraseTyData τ₀) := by
        have heq1 : (A'.allInSlotData ctx.edgeChildTys)[A.numLoansMut]'hlt_all = A'.inSlotData[A.numLoansMut]'h1_lt := by
          simp only [RegionAbs.allInSlotData,
            List.getElem_append_left (show A.numLoansMut < (A'.inSlotData ++ A'.pendingProjLoansData).length by rw [List.length_append]; omega),
            List.getElem_append_left h1_lt]
        have heq2 : A'.inSlotData[A.numLoansMut]'h1_lt =
            (loansA ++ [(SlotKey.loan ℓ, eraseTyData τ₀)] ++ (preSlots ++ sufSlots))[A.numLoansMut]'(by
              rw [← hin_A']; exact h1_lt) := by
          simp only [hin_A']
        rw [heq1, heq2, List.getElem_append_left (by rw [List.length_append, List.length_singleton, hlen_loansA]; omega),
          List.getElem_append_right (by rw [hlen_loansA]; exact Nat.le_refl _)]
        simp [hlen_loansA]
      have hz : ((A'.allInSlotData ctx.edgeChildTys)[A.numLoansMut]'hlt_all, dv_ℓ) ∈ remTable := by
        have hget : ((A'.allInSlotData ctx.edgeChildTys)[A.numLoansMut]'hlt_all, dv_ℓ) =
            remTable[A.numLoansMut]'(by simp only [remTable, List.length_zip, hlen_rem, Nat.min_self]; omega) :=
          (List.getElem_zip (l := A'.allInSlotData ctx.edgeChildTys) (l' := allIns)).symm
        rw [hget]; exact List.getElem_mem _
      rwa [hidx] at hz
    have hextra_eq : A.projs.flatMap (expandSymRefMutNestedEntry σ σ₀ r ℓ (A.absId == ownerId) remTable) =
        [((SlotKey.symProj σ R_reg, eraseTyData τ₀), dv_ℓ)] := by
      have hbeq : (A.absId == ownerId) = Bool.true := by simp [hAid]
      have hnone_p : ∀ xs : List AbsProj, (∀ p ∈ xs, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ)) →
          xs.flatMap (expandSymRefMutNestedEntry σ σ₀ r ℓ (A.absId == ownerId) remTable) = [] := by
        intro xs hxs; rw [List.flatMap_eq_nil_iff]; intro p hp
        cases p with
        | projLoans s t R =>
          have hne : s ≠ σ := fun he => hxs (.projLoans s t R) hp ⟨rfl, he⟩
          cases t <;> simp [expandSymRefMutNestedEntry, beq_false_of_ne hne]
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
      rw [hprojs, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hnone_p pre (fun p hp => hnoOtherOwner p (List.mem_append_left _ hp)),
        hnone_p suf (fun p hp => hnoOtherOwner p (List.mem_append_right _ hp))]
      simp [expandSymRefMutNestedEntry, hbeq, hmemReg, hdv_lookup]
    let k0 : SlotKey × DataTy := (SlotKey.symProj σ R_reg, eraseTyData τ₀)
    let fullIns := (A.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))
    have hwp' : wrapBackExpandRefMutNested ctx.edgeChildTys ownerId ℓ σ σ₀ r A A' backA allIns = backA fullIns := by
      dsimp only [wrapBackExpandRefMutNested]; rw [hextra_eq, List.drop_eq_nil_of_le (Nat.le_of_eq hlen_rem), List.append_nil]
      simp only [List.singleton_append]; rfl
    irevert Hwp; rw [hwp']; iintro Hwp
    have hrem_lookup_all : (A'.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) = allIns := by
      refine List.ext_getElem (by rw [List.length_map, hlen_rem]) fun i hi1 hi2 => ?_
      rw [List.getElem_map]
      let sk := (A'.allInSlotData ctx.edgeChildTys)[i]'(by rw [← hlen_rem]; exact hi2)
      have hne_k0 : (k0 == sk) = Bool.false := beq_false_of_ne fun he => hnot_slot (by
        dsimp only [k0] at he; rw [he]; exact List.getElem_mem _)
      change lookupSlotDataVal ((k0, dv_ℓ) :: remTable) sk = allIns[i]'hi2
      dsimp only [lookupSlotDataVal]; rw [List.findSome?_cons, hne_k0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : (sk, allIns[i]'hi2) ∈ remTable := by
        have hi_zip : i < remTable.length := by simp [remTable, List.length_zip, ← hlen_rem]; exact hi2
        have hget : (sk, allIns[i]'hi2) = remTable[i]'hi_zip := by
          rw [List.getElem_zip]
        rw [hget]; exact List.getElem_mem _
      exact lookupSlotDataVal_of_mem_nodup hnd_rem hz
    have hmap_slice : ∀ {l₀ l₁ l₂ : List (SlotKey × DataTy)},
        A'.allInSlotData ctx.edgeChildTys = l₀ ++ l₁ ++ l₂ →
        l₁.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) = (allIns.drop l₀.length).take l₁.length := by
      intro l₀ l₁ l₂ heq
      have h1 := congrArg (List.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))) heq
      rw [hrem_lookup_all, List.map_append, List.map_append] at h1
      have hl := congrArg (fun xs => (xs.drop l₀.length).take l₁.length) h1
      have hln0 : (l₀.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))).length = l₀.length := List.length_map _
      have hln1 : (l₁.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))).length = l₁.length := List.length_map _
      rw [List.append_assoc, List.drop_left' hln0, List.take_left' hln1] at hl
      exact hl.symm
    have h_loans_map : loansA.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) = allIns.take A.numLoansMut := by
      have heq : A'.allInSlotData ctx.edgeChildTys = [] ++ loansA ++
          ([(SlotKey.loan ℓ, eraseTyData τ₀)] ++ (preSlots ++ sufSlots) ++ A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys) := by
        dsimp only [RegionAbs.allInSlotData]; rw [hin_A', hppj_eq, hch_eq]; simp [List.append_assoc]
      have hs := hmap_slice heq
      simpa [hlen_loansA] using hs
    have h_pre_map : preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) =
        (allIns.drop (A.numLoansMut + 1)).take preSlots.length := by
      have heq : A'.allInSlotData ctx.edgeChildTys = (loansA ++ [(SlotKey.loan ℓ, eraseTyData τ₀)]) ++ preSlots ++
          (sufSlots ++ A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys) := by
        dsimp only [RegionAbs.allInSlotData]; rw [hin_A', hppj_eq, hch_eq]; simp [List.append_assoc]
      have hs := hmap_slice heq
      simpa [List.length_append, hlen_loansA] using hs
    have h_suf_map : sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) =
        (allIns.drop (A.numLoansMut + 1 + preSlots.length)).take sufSlots.length := by
      have heq : A'.allInSlotData ctx.edgeChildTys = (loansA ++ [(SlotKey.loan ℓ, eraseTyData τ₀)] ++ preSlots) ++ sufSlots ++
          (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys) := by
        dsimp only [RegionAbs.allInSlotData]; rw [hin_A', hppj_eq, hch_eq]; simp [List.append_assoc]
      have hs := hmap_slice heq
      rw [List.length_append, List.length_append, List.length_singleton, hlen_loansA] at hs; exact hs
    have h_pend_map : A.pendingProjLoansData.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) =
        (allIns.drop A'.numInSlots).take A.pendingProjLoansData.length := by
      have heq : A'.allInSlotData ctx.edgeChildTys = A'.inSlotData ++ A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys := by
        dsimp only [RegionAbs.allInSlotData]; rw [hppj_eq, hch_eq]
      have hs := hmap_slice heq
      rwa [regionAbs_inSlotData_length_eq_numInSlots] at hs
    have h_ch_map : (A.childOutSlotData ctx.edgeChildTys).map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) =
        allIns.drop (A'.numInSlots + A.pendingProjLoansData.length) := by
      have heq : A'.allInSlotData ctx.edgeChildTys = (A'.inSlotData ++ A.pendingProjLoansData) ++ A.childOutSlotData ctx.edgeChildTys ++ [] := by
        dsimp only [RegionAbs.allInSlotData]; rw [hppj_eq, hch_eq, List.append_nil]
      have hs := hmap_slice heq
      rw [List.length_append, regionAbs_inSlotData_length_eq_numInSlots,
        List.take_of_length_le (by
          rw [List.length_drop, hlen_rem]; dsimp only [RegionAbs.allInSlotData]
          rw [hppj_eq, hch_eq, List.length_append, List.length_append, regionAbs_inSlotData_length_eq_numInSlots]; omega)] at hs
      exact hs
    have hk0_map : lookupSlotDataVal ((k0, dv_ℓ) :: remTable) (SlotKey.symProj σ R_reg, eraseTyData τ₀) = dv_ℓ := by
      simp [k0, lookupSlotDataVal]
    have hfullIns_eq : fullIns = allIns.take A.numLoansMut ++
        (preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) ++ [dv_ℓ] ++
         sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))) ++
        (allIns.drop A'.numInSlots).take A.pendingProjLoansData.length ++
        allIns.drop (A'.numInSlots + A.pendingProjLoansData.length) := by
      dsimp only [fullIns, RegionAbs.allInSlotData]; rw [hin_A]
      simp only [List.map_append, List.map_singleton, h_loans_map, hk0_map, h_pend_map, h_ch_map, List.append_assoc]
    have hlen_full : fullIns.length = (A.allInSlotData ctx.edgeChildTys).length := by
      simp [fullIns]
    have htake_full : fullIns.take A.numLoansMut = allIns.take A.numLoansMut := by
      have hl_t0 : (allIns.take A.numLoansMut).length = A.numLoansMut := List.length_take_of_le (by omega)
      rw [hfullIns_eq, List.append_assoc, List.append_assoc, List.take_left' hl_t0]
    have htake_all_eq : allIns.take (A.numLoansMut + 1) = allIns.take A.numLoansMut ++ [dv_ℓ] := by
      refine List.ext_getElem (by rw [List.length_append, List.length_singleton, List.length_take_of_le (by omega), List.length_take_of_le (by omega)]) fun j hj1 hj2 => ?_
      rw [List.getElem_take]
      by_cases hlt : j < A.numLoansMut
      · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact hlt), List.getElem_take]
      · have heqj : j = A.numLoansMut := by rw [List.length_take_of_le (by omega)] at hj1; omega
        subst heqj
        rw [List.getElem_append_right (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)]
        simp [dv_ℓ]
    have hlen_take_in : (allIns.take A.numLoansMut).length = (regionAbsLoanMutTys A).length := by
      rw [List.length_take_of_le (by omega), regionAbsLoanMutTys_length]
    irevert Hmut'; rw [hnlm_A', hmut_tys_A', htake_all_eq]; iintro Hmut'
    icases (absMutLoanInputsNested_split_last_nested hnest (by simp [hlen_take_in])) $$ Hmut' with
      ⟨%n₀, %v_gb, %shr_gb, %hv_last, ⟨%hnins_eq, %hlast_eq, %hm_gb, %htok_gb⟩, Hmut0, Hpt_ℓ, Hraw_ℓ⟩
    have hdv_last : hv_last = dv_ℓ := by
      have hl2 : (allIns.take A.numLoansMut).length = A.numLoansMut := List.length_take_of_le (by omega)
      have hl3 : ((allIns.take A.numLoansMut ++ [dv_ℓ]).take (regionAbsLoanMutTys A).length).length = A.numLoansMut := by
        rw [List.length_take_of_le (by rw [List.length_append, hl2, regionAbsLoanMutTys_length]; omega), regionAbsLoanMutTys_length]
      have hget1 := congrArg (fun xs => xs[A.numLoansMut]?) hlast_eq
      rw [List.getElem?_append_right (by rw [hl2]; exact Nat.le_refl _), hl2, Nat.sub_self,
        List.getElem?_append_right (by rw [hl3]; exact Nat.le_refl _), hl3, Nat.sub_self] at hget1
      simp only [List.getElem?_cons_zero] at hget1
      exact (Option.some.inj hget1).symm
    subst hv_last
    have hpm_len' : (allIns.drop (A.numLoansMut + 1)).take A'.projLoansData.length =
        preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) ++
        sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) := by
      have hpj : A'.projLoansData.length = preSlots.length + sufSlots.length := by
        simp only [A', RegionAbs.projLoansData, List.filterMap_append, preSlots, sufSlots, List.length_append]
      rw [hpj, ← List.take_append_drop preSlots.length ((allIns.drop (A.numLoansMut + 1)).take (preSlots.length + sufSlots.length)),
        List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, List.drop_drop,
        Nat.add_sub_cancel_left, h_pre_map, h_suf_map]
    have hlen_pre_p : (preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))).length = (pre.filterMap AbsProj.projLoansSlotData?).length := by simp [preSlots]
    irevert Hpmut'; rw [hpm_len']; iintro Hpmut'
    icases (absProjMutInputs_append hlen_pre_p).mp $$ Hpmut' with ⟨Hpm_pre, Hpm_suf⟩
    ihave Hloan_proj : projMutAtom (GF := GF) γt S_sym σ (.refMut r τ₀) R_reg dv_ℓ $$ [Hpt_ℓ Hraw_ℓ]
    · dsimp only [projMutAtom]; rw [hS_old]; dsimp only; rw [hlv]
      iapply (ProjResMut.expandSymRefMut_nested (List.contains_iff_mem.mpr hmemReg) hbor).mpr
      iexists v_gb, shr_gb; rw [← hL_new]; iframe Hpt_ℓ Hraw_ℓ
      ipureintro; exact ⟨hm_gb, htok_gb⟩
    have hdrop_in_A : fullIns.drop A.numInSlots = allIns.drop A'.numInSlots := by
      have hassoc : ∀ {α : Type} (l₁ l₂ l₃ l₄ l₅ l₆ : List α),
          l₁ ++ (l₂ ++ l₃ ++ l₄) ++ l₅ ++ l₆ = (l₁ ++ (l₂ ++ l₃ ++ l₄)) ++ (l₅ ++ l₆) := fun _ _ _ _ _ _ => by simp [List.append_assoc]
      have hl1 : (allIns.take A.numLoansMut ++ (preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) ++
          [dv_ℓ] ++ sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)))).length = A.numInSlots := by
        rw [List.length_append, List.length_append, List.length_append, List.length_singleton,
          List.length_take_of_le (by omega), List.length_map, List.length_map,
          ← regionAbs_inSlotData_length_eq_numInSlots A, hin_A, List.length_append,
          List.length_append, List.length_append, List.length_singleton, hlen_loansA]
        omega
      have hl_pd : ((allIns.drop A'.numInSlots).take A.pendingProjLoansData.length).length = A.pendingProjLoansData.length :=
        List.length_take_of_le (by
          rw [List.length_drop, hlen_rem]; dsimp only [RegionAbs.allInSlotData]
          rw [hppj_eq, hch_eq, List.length_append, List.length_append, regionAbs_inSlotData_length_eq_numInSlots A']; omega)
      rw [hfullIns_eq, hassoc, List.drop_left' hl1, ← List.take_append_drop A.pendingProjLoansData.length (allIns.drop A'.numInSlots),
        List.take_left' hl_pd, List.drop_drop]
    have hdrop_full : (fullIns.drop A.numLoansMut).take A.projLoansData.length =
        preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) ++ dv_ℓ :: sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) := by
      have hl_t : (allIns.take A.numLoansMut).length = A.numLoansMut := List.length_take_of_le (by omega)
      have hpjA : A.projLoansData.length = preSlots.length + 1 + sufSlots.length := by
        simp only [RegionAbs.projLoansData, hprojs, List.filterMap_append, List.filterMap_cons,
          AbsProj.projLoansSlotData?, hgb, Option.map_some, List.filterMap_nil, preSlots, sufSlots,
          List.length_append, List.length_cons, List.length_nil]
      have hl_p : (preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) ++ dv_ℓ :: sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))).length = A.projLoansData.length := by
        rw [hpjA]; simp [List.length_append]; omega
      have heq_f : fullIns.drop A.numLoansMut =
          (preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) ++ dv_ℓ :: sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable))) ++
          ((allIns.drop A'.numInSlots).take A.pendingProjLoansData.length ++ allIns.drop (A'.numInSlots + A.pendingProjLoansData.length)) := by
        rw [hfullIns_eq, List.append_assoc, List.append_assoc, List.drop_left' hl_t]
        simp only [List.append_assoc, List.singleton_append]
      rw [heq_f, List.take_left' hl_p]
    ihave Hmut0' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (fullIns.take A.numLoansMut) n₀ $$ [Hmut0]
    · have htake_lhs : (allIns.take A.numLoansMut ++ [dv_ℓ]).take (regionAbsLoanMutTys A).length = fullIns.take A.numLoansMut := by
        rw [regionAbsLoanMutTys_length, List.take_left' (List.length_take_of_le (by omega)), htake_full]
      irevert Hmut0; rw [htake_lhs]; iintro Hmut0
      iapply (absMutLoanInputsNested_congr_loanMap fun p hp =>
        (hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm)
      iexact Hmut0
    ihave Hpmut0 : absProjMutInputs (GF := GF) γt S_sym A.projs ((fullIns.drop A.numLoansMut).take A.projLoansData.length) $$
        [Hpm_pre Hloan_proj Hpm_suf]
    · rw [hdrop_full, hprojs, List.append_assoc]
      iapply (absProjMutInputs_append hlen_pre_p).mpr
      isplitl [Hpm_pre]
      · rw [← absProjMutInputs_congr_symCtx' pre _ (fun p hp => hS_other_pre p (List.mem_append_left _ hp))]
        iexact Hpm_pre
      dsimp only [List.singleton_append, absProjMutInputs]; rw [hgb]; dsimp only
      isplitl [Hloan_proj]; · iexact Hloan_proj
      · rw [← absProjMutInputs_congr_symCtx' suf _ (fun p hp => hS_other_pre p (List.mem_append_right _ hp))]
        iexact Hpm_suf
    ihave Hpsi0 := hpsi_ent $$ Hpsi'
    ihave Hpend0 : absPendingProjInputs (GF := GF) γt ctx A.projs ((fullIns.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend']
    · rw [hdrop_in_A, ← hppj_eq, hprojs, (absPending_remove_projLoans (M := M) (inTable := []) σ (.refMut r τ₀) R_reg pre suf _).1]
      dsimp only [A']; iexact Hpend'
    ihave Hch0 : absChildOutInputs ctx A.absId A.waitsOn (fullIns.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch']
    · have hch_d : fullIns.drop (A.numInSlots + A.pendingProjLoansData.length) =
          allIns.drop (A'.numInSlots + A'.pendingProjLoansData.length) := by
        rw [← List.drop_drop, hdrop_in_A, hppj_eq, List.drop_drop]
      rw [hch_d]; dsimp only [A']; iexact Hch'
    have hzip_in_A' : (A'.allInSlotData ctx.edgeChildTys).zip allIns =
        (A'.inSlotData ++ A'.pendingProjLoansData).zip (allIns.take (A'.inSlotData ++ A'.pendingProjLoansData).length) ++
          (A'.childOutSlotData ctx.edgeChildTys).zip (allIns.drop (A'.inSlotData ++ A'.pendingProjLoansData).length) := by
      have hlen1 : (A'.inSlotData ++ A'.pendingProjLoansData).length ≤ allIns.length := by
        rw [hlen_rem]; dsimp only [RegionAbs.allInSlotData]; simp only [List.length_append]; omega
      have hz := List.zip_append (l₁ := A'.inSlotData ++ A'.pendingProjLoansData) (r₁ := A'.childOutSlotData ctx.edgeChildTys)
        (l₂ := allIns.take (A'.inSlotData ++ A'.pendingProjLoansData).length)
        (r₂ := allIns.drop (A'.inSlotData ++ A'.pendingProjLoansData).length) (List.length_take_of_le hlen1).symm
      rw [List.take_append_drop] at hz
      simpa [RegionAbs.allInSlotData, List.append_assoc] using hz
    have hzip_in_A : (A.allInSlotData ctx.edgeChildTys).zip fullIns =
        (A.inSlotData ++ A.pendingProjLoansData).zip (fullIns.take (A.inSlotData ++ A.pendingProjLoansData).length) ++
          (A.childOutSlotData ctx.edgeChildTys).zip (fullIns.drop (A.inSlotData ++ A.pendingProjLoansData).length) := by
      have hlen1 : (A.inSlotData ++ A.pendingProjLoansData).length ≤ fullIns.length := by
        rw [hlen_full]; dsimp only [RegionAbs.allInSlotData]; simp only [List.length_append]; omega
      have hz := List.zip_append (l₁ := A.inSlotData ++ A.pendingProjLoansData) (r₁ := A.childOutSlotData ctx.edgeChildTys)
        (l₂ := fullIns.take (A.inSlotData ++ A.pendingProjLoansData).length)
        (r₂ := fullIns.drop (A.inSlotData ++ A.pendingProjLoansData).length) (List.length_take_of_le hlen1).symm
      rw [List.take_append_drop] at hz
      simpa [RegionAbs.allInSlotData, List.append_assoc] using hz
    have hsfx_eq : (A.childOutSlotData ctx.edgeChildTys).zip (fullIns.drop (A.inSlotData ++ A.pendingProjLoansData).length) =
        (A'.childOutSlotData ctx.edgeChildTys).zip (allIns.drop (A'.inSlotData ++ A'.pendingProjLoansData).length) := by
      have hd : fullIns.drop (A.inSlotData ++ A.pendingProjLoansData).length =
          allIns.drop (A'.inSlotData ++ A'.pendingProjLoansData).length := by
        rw [List.length_append (bs := A.pendingProjLoansData), List.length_append (bs := A'.pendingProjLoansData),
          regionAbs_inSlotData_length_eq_numInSlots A, regionAbs_inSlotData_length_eq_numInSlots A',
          ← List.drop_drop, hdrop_in_A, hppj_eq, List.drop_drop]
      rw [hch_eq, hd]
    have hcongr_in : ∀ pid cid i dty,
        lookupSlotDataVal (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) (SlotKey.childOut pid cid i, dty) =
          lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullIns) (SlotKey.childOut pid cid i, dty) := by
      intro pid cid i dty
      rw [hzip_in_A', hzip_in_A, ← hsfx_eq]
      exact lookupSlotDataVal_append_childOut_all'
        (inPlusPending_no_childOut' A' _ pid cid i) (inPlusPending_no_childOut' A _ pid cid i)
    ihave HexIn0 : extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullIns) $$ [HexIn]
    · have hex_eq : extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullIns) =
          extraInsEval ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) :=
        extraInsEval_congr_table ctx A.absId fun p _ => by
          dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
          rw [List.mem_mapIdx] at hx; obtain ⟨i, _, rfl⟩ := hx
          exact (hcongr_in p.1 A.absId i _).symm
      rw [hex_eq]; iexact HexIn
    ihave Hshr := hbag_in ls_in $$ Hshr'
    imod Hfun $$ %fullIns %n₀ %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0' Hpmut0 Hpend0 Hch0 HchShr Hpm Hres0 HexIn0 HexShrIn Hshr Hraw0 Hpsh0 Hpsi0 with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out
    have hchild_id : (ctx.childTys A'.absId).length = (ctx.childTys A.absId).length := rfl
    isplitl []; · ipureintro; rw [hallOut, hchild_id]; exact hout
    rw [hallOut, hnout, hnbm_A', hbor_tys_A']
    iframe HΨ Hrem HchShrOut Hextra HexShrOut
    isplitl [Hkp]
    · iapply (absMutBorrowOutputsNested_congr_loanMap fun p hp =>
        hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)) $$ Hkp
    isplitl [Hpout]; · rw [← hpout_same]; iexact Hpout
    isplitl [Hpend_out]
    · have hpend_tbl := absPendingProjOutputs_congr_inTable (GF := GF) (γt := γt) (M := M)
        (ctx := ctx) (ps := A.projs) (hvs := (allOuts.take A.allOutSlotData.length).drop A.numOutSlots)
        fun _ _ _ k_s _ hk => by
          obtain ⟨pid, cid, i, rfl⟩ := hloanChild _ _ hk
          exact (hcongr_in pid cid i _).symm
      dsimp only [A']; rw [← (absPending_remove_projLoans (M := M) (inTable := appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) σ (.refMut r τ₀) R_reg pre suf _).2.1,
        ← hprojs, hpend_tbl]
      iexact Hpend_out
    isplitl [HresLoan]
    · rw [← htake_full, hnins_eq]
      iapply (absNestedLoanResiduals_append_nested hnest (hemp_res v_gb shr_gb dv_ℓ) (by rw [htake_full]; exact hlen_take_in))
      iexact HresLoan
    isplitl [Hshr_out]; · iapply hbag_out ls_out $$ Hshr_out
    · rw [hpso_same]; iexact Hpso

private theorem OwnAbsEntryNested.expandSymRefMutNested_nonOwner {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {B : RegionAbs}
    {ownerId : AbsId} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {ℓ : Loan} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {shrOrig : ShrList}
    {r_sym r_sym' : SymReal} {backB : BackClosure Eff}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hBne : B.absId ≠ ownerId)
    (_hne₀ : σ₀ ≠ σ)
    (hnoOtherR : ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId = σ →
      r ∉ p.regions ∧ (∀ r' τ₀', p.ty = .refMut r' τ₀' → r' ∉ p.regions))
    (hproj_ref : ∀ τ' R', AbsProj.projLoans σ τ' R' ∈ B.projs → EqUpToRegions τ' (.refMut r τ₀))
    (hS_old : S_sym σ = some r_sym) (hlv : r_sym.lv = .borrowMut ℓ_pl v_in) (hshrOrig : r_sym.shrOrig = shrOrig)
    (hS_new : S_sym' σ₀ = some r_sym') (hlv' : r_sym'.lv = v_in) (hshrOrig' : r_sym'.shrOrig = shrOrig)
    (hS_other : ∀ p ∈ B.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hno_pb : ∀ τ' R', AbsProj.projBorrows σ τ' R' ∈ B.projs → False)
    (hno_reg : ∀ R' τ₀', EqUpToRegions τ₀' τ₀ → τ₀'.containsAnyRegion R' = Bool.false →
      (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R' shrOrig τ₀' v_in)
    (hnd_allIn' : ((B.expandSymRefMutNested σ σ₀ r).allInSlotData ctx.edgeChildTys).Nodup)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hL_old : ∀ ℓ', B.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (hback_old : ρ.getBack B.absId = some backB)
    (hback_new : ρ'.getBack B.absId =
      some (wrapBackExpandRefMutNested ctx.edgeChildTys ownerId ℓ σ σ₀ r B
        (B.expandSymRefMutNested σ σ₀ r) backB)) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out B extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L' S S_sym' ρ' ctx q_req f_out (B.expandSymRefMutNested σ σ₀ r)
        extraOuts extraIn extraShrOuts extraShrIn := by
  let B' := B.expandSymRefMutNested σ σ₀ r
  let f := AbsProj.expandSymRefMutNested σ σ₀ r
  have hslots := flatMap_expandSymRefMutNested_same_slots σ σ₀ r B.projs
  have hppj_eq : B'.pendingProjLoansData = B.pendingProjLoansData := hslots.1
  have hpbd_eq : B'.pendingProjBorrowsData = B.pendingProjBorrowsData := hslots.2.1
  have hpb_eq : B'.projBorrowsData = B.projBorrowsData := hslots.2.2
  have hch_eq : B'.childOutSlotData ctx.edgeChildTys = B.childOutSlotData ctx.edgeChildTys := rfl
  have hmut_tys : regionAbsLoanMutTys B' = regionAbsLoanMutTys B := rfl
  have hbor_tys : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B := rfl
  have hnlm : B'.numLoansMut = B.numLoansMut := rfl
  have hnbm : B'.numBorrowsMut = B.numBorrowsMut := rfl
  have hnout : B'.numOutSlots = B.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hnbm]; dsimp only [RegionAbs.projBorrowsData] at hpb_eq ⊢; rw [hpb_eq]
  have hallOut : B'.allOutSlotData = B.allOutSlotData := by
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, B', hpb_eq, hpbd_eq]; rfl
  have hlen_pj : B'.projLoansData.length = B.projLoansData.length := by
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p ∈ B.projs) →
        ((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).length = (ps.filterMap AbsProj.projLoansSlotData?).length from
      h B.projs fun _ h => h
    intro ps hps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih fun q hq => hps q (.tail _ hq)
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        dsimp only [List.flatMap_cons, f, AbsProj.expandSymRefMutNested, List.singleton_append, List.filterMap_cons]
        exact ih'
      | projLoans s t R' =>
        rw [List.flatMap_cons, List.filterMap_append, List.length_append, List.filterMap_cons, ih']
        by_cases he : s = σ
        · subst s
          cases hproj_ref t R' (hps _ (.head _)) with | @refMut r' _ τ₀' _ _ =>
          have hnr : r' ∉ R' := (hnoOtherR (.projLoans σ (.refMut r' τ₀') R') (hps _ (.head _)) rfl rfl).2 r' τ₀' rfl
          have hgb : giveBackDataTy? R' (.refMut r' τ₀') = giveBackDataTy? R' τ₀' := by simp [giveBackDataTy?, hnr]
          have hnr_b : R'.contains r' = Bool.false := Bool.eq_false_iff.mpr fun hc => hnr (List.contains_iff_mem.mp hc)
          dsimp only [f, AbsProj.expandSymRefMutNested]; simp only [beq_self_eq_true, ↓reduceIte, hnr_b, Bool.false_eq_true]
          cases hg : giveBackDataTy? R' τ₀' <;> simp [AbsProj.projLoansSlotData?, hgb, hg, Nat.add_comm]
        · have hf_s : f (.projLoans s t R') = [.projLoans s t R'] := by
            cases t <;> simp [f, AbsProj.expandSymRefMutNested, beq_false_of_ne he]
          rw [hf_s, List.filterMap_cons]; cases AbsProj.projLoansSlotData? (.projLoans s t R') <;> simp [Nat.add_comm]
  have hnin : B'.numInSlots = B.numInSlots := by
    simp only [RegionAbs.numInSlots_eq, hnlm]; dsimp only [RegionAbs.projLoansData] at hlen_pj ⊢; rw [hlen_pj]
  have hlen_in_eq : B'.inSlotData.length = B.inSlotData.length := by
    rw [regionAbs_inSlotData_length_eq_numInSlots, regionAbs_inSlotData_length_eq_numInSlots, hnin]
  have hlen_all_eq : (B'.allInSlotData ctx.edgeChildTys).length = (B.allInSlotData ctx.edgeChildTys).length := by
    dsimp only [RegionAbs.allInSlotData]; simp only [List.length_append, hlen_in_eq, hppj_eq, hch_eq]
  dsimp only [OwnAbsEntryNested]
  have hisStatic_oth : (B.expandSymRefMutNested σ σ₀ r).isStatic = B.isStatic := rfl
  rw [hisStatic_oth]
  by_cases hs_oth : B.isStatic = Bool.true
  · simp only [hs_oth, ↓reduceIte]
    iintro ⟨#Hag, %_, %_, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    have hp := ((RegionAbs.staticWFExt_iff B).mp hwf).1
    have hB_eq : B.expandSymRefMutNested σ σ₀ r = B := by
      cases B; dsimp only [RegionAbs.expandSymRefMutNested] at hp ⊢; subst hp; rfl
    isplitl []
    · dsimp only [RegionAbs.expandSymRefMutNested]
      iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ' hT =>
        ⟨ℓ_s, ℓ', hT, hL_old ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1,
          hL_old ℓ' (NestedShrTriple.regionAbs_containsLoan hT).2, rfl⟩) $$ Hag
    iexists (wrapBackExpandRefMutNested ctx.edgeChildTys ownerId ℓ σ σ₀ r B B' backB)
    ipureintro
    exact ⟨hback_new, hq, hf, by rwa [hB_eq], heo, hei, heso, hesi⟩
  have hns_oth : B.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_oth
  simp only [hns_oth, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  have hvb : v_back = backB := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []
  · dsimp only [B', RegionAbs.expandSymRefMutNested]
    iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ' hT =>
      ⟨ℓ_s, ℓ', hT, hL_old ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1,
        hL_old ℓ' (NestedShrTriple.regionAbs_containsLoan hT).2, rfl⟩) $$ Hag
  iexists (wrapBackExpandRefMutNested ctx.edgeChildTys ownerId ℓ σ σ₀ r B B' backB),
    rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq, hdisj, hex⟩
  iframe Hraw Hpsh Hpmh Hres
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  have hbag_in : ∀ ls_in, shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in := fun ls_in =>
    shrTokBag_congr_loanMap fun ℓ' _ hs => hL_old ℓ' (RegionAbs.containsLoan_of_containsLoanShr (hq ℓ' hs))
  have hbag_out : ∀ ls_out, shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out := fun ls_out =>
    shrTokBag_congr_loanMap fun ℓ' _ hs =>
      (hL_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes
        (RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes ((hfout ℓ') ▸ hs)))).symm
  have hpsi_ent : absProjShrInputs (GF := GF) γt S_sym' B'.projs ⊢ absProjShrInputs γt S_sym B.projs := by
    dsimp only [B']; suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p ∈ B.projs) →
        absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap f) ⊢ absProjShrInputs γt S_sym ps from h B.projs fun _ h => h
    intro ps hps; induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih fun q hq => hps q (.tail _ hq)
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
      | projLoans s t R' =>
        rw [List.flatMap_cons]
        by_cases he : s = σ
        · subst s
          cases hproj_ref t R' (hps _ (.head _)) with | @refMut r' _ τ₀' _ heq_r =>
          have hnr := (hnoOtherR (.projLoans σ (.refMut r' τ₀') R') (hps _ (.head _)) rfl rfl).2 r' τ₀' rfl
          have hnr_b : R'.contains r' = Bool.false := Bool.eq_false_iff.mpr fun hc => hnr (List.contains_iff_mem.mp hc)
          dsimp only [f, AbsProj.expandSymRefMutNested]; simp only [beq_self_eq_true, ↓reduceIte, hnr_b, Bool.false_eq_true]
          dsimp only [absProjShrInputs, projShrAtom]; rw [hS_old]; dsimp only; rw [hlv, hshrOrig, ProjResShr_refMut]
          split
          · split
            · dsimp only [List.singleton_append, absProjShrInputs, projShrAtom]; rw [hS_new]; dsimp only; rw [hlv', hshrOrig']
              exact BI.sep_mono (ProjResShrCore_allowAdt_true_imp_false shrOrig τ₀' v_in) ih'
            · dsimp only [List.singleton_append, absProjShrInputs]
              iintro ⟨_, Htl⟩; isplitl []; · ipureintro; trivial
              · iapply ih'; iexact Htl
          · rename_i hno_c
            have hnc : τ₀'.containsAnyRegion R' = Bool.false := by
              cases h1 : τ₀'.containsAnyRegion R' <;> simp_all
            simp only [List.nil_append]
            split
            · refine .trans (BI.emp_sep.mpr) (BI.sep_mono (hno_reg R' τ₀' heq_r hnc) ih')
            · iintro Htl; isplitl []; · ipureintro; trivial
              · iapply ih'; iexact Htl
        · have hf_s : f (.projLoans s t R') = [.projLoans s t R'] := by
            cases t <;> simp [f, AbsProj.expandSymRefMutNested, beq_false_of_ne he]
          have hSeq : S_sym' s = S_sym s := hS_other (.projLoans s t R') (hps _ (.head _)) rfl he
          rw [hf_s, List.singleton_append]; dsimp only [absProjShrInputs, projShrAtom]
          rw [hSeq]
          exact BI.sep_mono .rfl ih'
  have hout_eq : ∀ hvs,
      absProjShrOutputs (GF := GF) γt S_sym B.projs = absProjShrOutputs γt S_sym' B'.projs ∧
      absProjMutOutputs (GF := GF) γt S_sym B.projs hvs = absProjMutOutputs γt S_sym' B'.projs hvs := fun hvs =>
    let p := absProjOut_flatMap_expandSymRefMutNested (σ := σ) (σ₀ := σ₀) (r := r) B.projs hvs hno_pb hS_other
    ⟨p.1.symm, p.2.symm⟩
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnc Hshr' Hraw0 Hpsh0 Hpsi' Hpend_s Hch_s HexShrIn
    ihave Hshr := hbag_in ls_in $$ Hshr'
    ihave Hpsi := hpsi_ent $$ Hpsi'
    have hp_s : absPendingProjShrInputs (GF := GF) γt ctx B'.projs = absPendingProjShrInputs γt ctx B.projs :=
      (absPending_flatMap_expandSymRefMutNested (M := M) (inTable := []) σ σ₀ r B.projs []).1
    irevert Hpend_s; rw [hp_s]; iintro Hpend_s
    have hch_s_eq : absChildOutShrInputs (GF := GF) ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId
        (RegionAbs.expandSymRefMutNested σ σ₀ r B).waitsOn = absChildOutShrInputs ctx B.absId B.waitsOn := rfl
    irevert Hch_s; rw [hch_s_eq]; iintro Hch_s
    imod Hrel $$ %hp %ls_in %hnc Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iapply hbag_out ls_out $$ Hshr_out
    isplitl [Hpso]; · rw [(hout_eq []).1]; iexact Hpso
    isplitl [Hpend_so]
    · have hp_so : absPendingProjShrOutputs (GF := GF) γt M ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).projs =
          absPendingProjShrOutputs γt M ctx B.projs :=
        (absPending_flatMap_expandSymRefMutNested (M := M) (inTable := []) σ σ₀ r B.projs []).2.2.1
      rw [hp_so]; iexact Hpend_so
    · have hco_eq : absChildOutShrOutputs (GF := GF) ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId
          (ctx.consumers (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId) =
          absChildOutShrOutputs ctx B.absId (ctx.consumers B.absId) := rfl
      rw [hco_eq]; iframe Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩
      Hwp Hmut' Hpmut' Hpend' Hch' HchShr Hpm Hres0 HexIn HexShrIn Hshr' Hraw0 Hpsh0 Hpsi'
    let remTable := (B'.allInSlotData ctx.edgeChildTys).zip allIns
    let extraTable := B.projs.flatMap (expandSymRefMutNestedEntry σ σ₀ r ℓ (B.absId == ownerId) remTable)
    let fullIns := (B.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal (extraTable ++ remTable))
    have hnd_rem : (remTable.map Prod.fst).Nodup := by
      rw [List.map_fst_zip (Nat.le_of_eq hlen_rem.symm)]; exact hnd_allIn'
    have hrem_lookup : (B'.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal remTable) = allIns := by
      refine List.ext_getElem (by rw [List.length_map, hlen_rem]) fun i hi1 hi2 => ?_
      rw [List.getElem_map]
      have hz : ((B'.allInSlotData ctx.edgeChildTys)[i]'(by rw [← hlen_rem]; exact hi2), allIns[i]'hi2) ∈ remTable := by
        have hg : ((B'.allInSlotData ctx.edgeChildTys)[i]'(by rw [← hlen_rem]; exact hi2), allIns[i]'hi2) =
            remTable[i]'(by simp [remTable, List.length_zip]; exact Nat.lt_min.mpr ⟨by rw [← hlen_rem]; exact hi2, hi2⟩) :=
          (List.getElem_zip (l := B'.allInSlotData ctx.edgeChildTys) (l' := allIns)).symm
        rw [hg]; exact List.getElem_mem _
      exact lookupSlotDataVal_of_mem_nodup hnd_rem hz
    have hwp' : wrapBackExpandRefMutNested ctx.edgeChildTys ownerId ℓ σ σ₀ r B B' backB allIns = backB fullIns := by
      dsimp only [wrapBackExpandRefMutNested]; rw [List.drop_eq_nil_of_le (Nat.le_of_eq hlen_rem), List.append_nil]
    irevert Hwp; rw [hwp']; iintro Hwp
    have hex_shape : ∀ e ∈ extraTable, ∃ R' dty, e = ((SlotKey.symProj σ R', dty), lookupSlotDataVal remTable (.symProj σ₀ R', dty)) := by
      intro e he
      obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
      have hbf : (B.absId == ownerId) = Bool.false := beq_false_of_ne hBne
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hep
      | projLoans s t R' =>
        cases t with
        | refMut r' τ₀' =>
          by_cases hss : (s == σ) = Bool.true
          · simp only [expandSymRefMutNestedEntry, hbf, hss, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hep
            cases hrc : R'.contains r' with
            | true => simp at hep; exact absurd (List.contains_iff_mem.mp hrc) hep.1
            | false =>
              simp only [hrc, Bool.not_false, ↓reduceIte] at hep
              cases hgb : giveBackDataTy? R' τ₀' with
              | none => simp [hgb] at hep
              | some dty => simp only [hgb, List.mem_singleton] at hep; subst hep; exact ⟨R', dty, rfl⟩
          · simp [expandSymRefMutNestedEntry, hss] at hep
        | _ => cases hep
    have hlookup_non_symσ : ∀ k : SlotKey × DataTy, (∀ R' dty, k ≠ (SlotKey.symProj σ R', dty)) →
        lookupSlotDataVal (extraTable ++ remTable) k = lookupSlotDataVal remTable k := by
      intro k hk
      dsimp only [lookupSlotDataVal]; rw [List.findSome?_append]
      have hnone : extraTable.findSome? (fun x => if (x.1 == k) = Bool.true then some x.2 else none) = none := by
        rw [List.findSome?_eq_none_iff]; intro e he
        obtain ⟨R', dty, rfl⟩ := hex_shape e he
        have hb : ((SlotKey.symProj σ R', dty) == k) = Bool.false :=
          beq_false_of_ne fun heq => hk R' dty heq.symm
        simp [hb]
      rw [hnone, Option.none_or]
    have hlookup_symσ : ∀ R' dty, ((SlotKey.symProj σ R', dty), lookupSlotDataVal remTable (.symProj σ₀ R', dty)) ∈ extraTable →
        lookupSlotDataVal (extraTable ++ remTable) (.symProj σ R', dty) = lookupSlotDataVal remTable (.symProj σ₀ R', dty) := by
      intro R' dty hmem
      dsimp only [lookupSlotDataVal]; rw [List.findSome?_append]
      have hmem_ex : ∀ xs : List ((SlotKey × DataTy) × DataVal),
          (∀ z ∈ xs, ∃ R₁ dty₁, z = ((SlotKey.symProj σ R₁, dty₁), lookupSlotDataVal remTable (.symProj σ₀ R₁, dty₁))) →
          ((SlotKey.symProj σ R', dty), lookupSlotDataVal remTable (.symProj σ₀ R', dty)) ∈ xs →
          ∃ v, xs.findSome? (fun x => if (x.1 == (SlotKey.symProj σ R', dty)) = Bool.true then some x.2 else none) = some v ∧
            v = lookupSlotDataVal remTable (.symProj σ₀ R', dty) := by
        intro xs hxs hm; induction xs with
        | nil => cases hm
        | cons e es ih =>
          dsimp only [List.findSome?_cons]
          have hes := fun z hz => hxs z (.tail _ hz)
          by_cases he : (e.1 == (SlotKey.symProj σ R', dty)) = Bool.true
          · simp only [he, ↓reduceIte]; refine ⟨e.2, rfl, ?_⟩
            obtain ⟨R₁, dty₁, rfl⟩ := hxs e (.head _)
            have heq := beq_iff_eq.mp he; injection heq with hk1 hd1
            rcases SlotKey.symProj.inj hk1 with ⟨_, rfl⟩; subst hd1; rfl
          · simp only [he, Bool.false_eq_true, ↓reduceIte]
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp at he
            · exact ih hes hm'
      obtain ⟨v, hv, rfl⟩ := hmem_ex extraTable hex_shape hmem; rw [hv]; rfl
    have hmap_slice_B' : ∀ {l₀ l₁ l₂ : List (SlotKey × DataTy)},
        B'.allInSlotData ctx.edgeChildTys = l₀ ++ l₁ ++ l₂ →
        l₁.map (lookupSlotDataVal remTable) = (allIns.drop l₀.length).take l₁.length := by
      intro l₀ l₁ l₂ heq
      have h1 := congrArg (List.map (lookupSlotDataVal remTable)) heq
      rw [hrem_lookup, List.map_append, List.map_append] at h1
      have hl := congrArg (fun xs => (xs.drop l₀.length).take l₁.length) h1
      have hln0 : (l₀.map (lookupSlotDataVal remTable)).length = l₀.length := List.length_map _
      have hln1 : (l₁.map (lookupSlotDataVal remTable)).length = l₁.length := List.length_map _
      rw [List.append_assoc, List.drop_left' hln0, List.take_left' hln1] at hl
      exact hl.symm
    have hmap_non_σ : ∀ l : List (SlotKey × DataTy), (∀ k ∈ l, ∀ R' dty, k ≠ (.symProj σ R', dty)) →
        l.map (lookupSlotDataVal (extraTable ++ remTable)) = l.map (lookupSlotDataVal remTable) := fun l hl =>
      List.map_congr_left fun k hk => hlookup_non_symσ k (hl k hk)
    have hloans_map : (B.loansMutData.map (fun (ℓ', τ') => (SlotKey.loan ℓ', τ'))).map (lookupSlotDataVal (extraTable ++ remTable)) =
        allIns.take B.numLoansMut := by
      rw [hmap_non_σ _ (fun k hk R' dty he => by obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hk; cases he)]
      have heq : B'.allInSlotData ctx.edgeChildTys = [] ++ (B'.loansMutData.map (fun (ℓ', τ') => (SlotKey.loan ℓ', τ'))) ++
          (B'.projLoansData ++ B'.pendingProjLoansData ++ B'.childOutSlotData ctx.edgeChildTys) := by
        dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]; simp [List.append_assoc]
      have hs := hmap_slice_B' heq
      have hl₁ : (B'.loansMutData.map (fun (ℓ', τ') => (SlotKey.loan ℓ', τ'))).length = B'.numLoansMut := by
        rw [List.length_map, RegionAbs.loansMutData_length]
      rw [List.length_nil, List.drop_zero, hl₁, hnlm] at hs
      change (B.loansMutData.map (fun (ℓ', τ') => (SlotKey.loan ℓ', τ'))).map (lookupSlotDataVal remTable) =
        allIns.take B.numLoansMut at hs
      exact hs
    have hpend_map : B.pendingProjLoansData.map (lookupSlotDataVal (extraTable ++ remTable)) =
        (allIns.drop B'.numInSlots).take B'.pendingProjLoansData.length := by
      rw [hmap_non_σ _ (fun k hk R' dty he => by
        obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hk; cases p <;> simp [AbsProj.pendingProjLoansSlotData?] at hp
        obtain ⟨_, _, rfl⟩ := hp; cases he)]
      have heq : B'.allInSlotData ctx.edgeChildTys = B'.inSlotData ++ B.pendingProjLoansData ++ B'.childOutSlotData ctx.edgeChildTys := by
        dsimp only [RegionAbs.allInSlotData]; rw [hppj_eq]
      have hs := hmap_slice_B' heq
      rw [hppj_eq]
      rwa [regionAbs_inSlotData_length_eq_numInSlots] at hs
    have hch_map : (B.childOutSlotData ctx.edgeChildTys).map (lookupSlotDataVal (extraTable ++ remTable)) =
        allIns.drop (B'.numInSlots + B'.pendingProjLoansData.length) := by
      rw [hmap_non_σ _ (fun k hk R' dty he => by
        obtain ⟨pid, _, hm⟩ := List.mem_flatMap.mp hk; rw [List.mem_mapIdx] at hm
        obtain ⟨i, _, heq⟩ := hm; rw [← heq] at he; cases he)]
      have heq : B'.allInSlotData ctx.edgeChildTys = (B'.inSlotData ++ B'.pendingProjLoansData) ++ B.childOutSlotData ctx.edgeChildTys ++ [] := by
        dsimp only [RegionAbs.allInSlotData]; rw [hch_eq, List.append_nil]
      have hs := hmap_slice_B' heq
      have ha := regionAbs_inSlotData_length_eq_numInSlots B'
      have hlen_rem' : allIns.length = (B'.allInSlotData ctx.edgeChildTys).length := hlen_rem
      rw [List.length_append, ha,
        List.take_of_length_le (by
          rw [List.length_drop, hlen_rem']; dsimp only [RegionAbs.allInSlotData]
          rw [hch_eq, List.length_append, List.length_append, ha]; omega)] at hs
      exact hs
    have hproj_step : ∀ ps : List AbsProj, (∀ p ∈ ps, p ∈ B.projs) →
        (ps.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) =
          ((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable) ∧
        (absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f)
            (((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) ⊢
          absProjMutInputs γt S_sym ps ((ps.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)))) := by
      intro ps hps; induction ps with
      | nil => exact ⟨rfl, .rfl⟩
      | cons p ps ih =>
        rcases ih (fun q hq => hps q (.tail _ hq)) with ⟨ih_m, ih_e⟩
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          dsimp only [List.flatMap_cons, f, AbsProj.expandSymRefMutNested, List.singleton_append,
            List.filterMap_cons, AbsProj.projLoansSlotData?, absProjMutInputs]
          exact ⟨ih_m, ih_e⟩
        | projLoans s t R' =>
          rw [List.flatMap_cons]
          by_cases he : s = σ
          · subst s
            cases hproj_ref t R' (hps _ (.head _)) with | @refMut r' _ τ₀' _ _ =>
            have hnr : r' ∉ R' := (hnoOtherR (.projLoans σ (.refMut r' τ₀') R') (hps _ (.head _)) rfl rfl).2 r' τ₀' rfl
            have hgb : giveBackDataTy? R' (.refMut r' τ₀') = giveBackDataTy? R' τ₀' := by simp [giveBackDataTy?, hnr]
            have hnr_b : R'.contains r' = Bool.false := Bool.eq_false_iff.mpr fun hc => hnr (List.contains_iff_mem.mp hc)
            dsimp only [f, AbsProj.expandSymRefMutNested]; simp only [beq_self_eq_true, ↓reduceIte, hnr_b, Bool.false_eq_true]
            cases hg : giveBackDataTy? R' τ₀' with
            | none =>
              by_cases hct : τ₀'.containsAnyRegion R' = Bool.true
              · simp [hct, hgb, hg, AbsProj.projLoansSlotData?, absProjMutInputs]; exact ⟨ih_m, ih_e⟩
              · simp [hct, hgb, hg, AbsProj.projLoansSlotData?, absProjMutInputs]; exact ⟨ih_m, ih_e⟩
            | some dty =>
              have hsome : (giveBackDataTy? R' τ₀').isSome = Bool.true := by simp [hg]
              simp only [Option.isSome_some, Bool.or_true, ↓reduceIte, List.singleton_append,
                List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, hg, Option.map_some, List.map_cons]
              have hmem_ex : ((SlotKey.symProj σ R', dty), lookupSlotDataVal remTable (.symProj σ₀ R', dty)) ∈ extraTable := by
                refine List.mem_flatMap.mpr ⟨.projLoans σ (.refMut r' τ₀') R', hps _ (.head _), ?_⟩
                simp [expandSymRefMutNestedEntry, beq_false_of_ne hBne, hnr, hg]
              have hlk_eq := hlookup_symσ R' dty hmem_ex
              refine ⟨by rw [hlk_eq, ih_m], ?_⟩
              rw [hlk_eq]
              dsimp only [absProjMutInputs]; rw [hgb, hg]; dsimp only
              dsimp only [projMutAtom]; rw [hS_old, hS_new]; dsimp only; rw [hlv, hlv']
              rw [ProjResMut.expandSymRefMut_skip hnr_b hsome]
              exact BI.sep_mono .rfl ih_e
          · have hf_s : f (.projLoans s t R') = [.projLoans s t R'] := by
              cases t <;> simp [f, AbsProj.expandSymRefMutNested, beq_false_of_ne he]
            rw [hf_s, List.singleton_append]
            have hSeq : S_sym' s = S_sym s := hS_other (.projLoans s t R') (hps _ (.head _)) rfl he
            cases hg : giveBackDataTy? R' t with
            | none =>
              simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_none, absProjMutInputs]
              exact ⟨ih_m, ih_e⟩
            | some dty =>
              simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_some, List.map_cons, absProjMutInputs]
              have hlk_ne := hlookup_non_symσ (.symProj s R', dty) (fun _ _ h => he (SlotKey.symProj.inj (congrArg Prod.fst h)).1)
              refine ⟨by rw [hlk_ne, ih_m], ?_⟩
              rw [hlk_ne]
              dsimp only [projMutAtom]; rw [hSeq]; exact BI.sep_mono .rfl ih_e
    obtain ⟨hpj_map, hpmut_ent⟩ := hproj_step B.projs fun _ h => h
    have hpj_rem : B'.projLoansData.map (lookupSlotDataVal remTable) = (allIns.drop B'.numLoansMut).take B'.projLoansData.length := by
      have heq : B'.allInSlotData ctx.edgeChildTys = (B'.loansMutData.map (fun (ℓ', τ') => (SlotKey.loan ℓ', τ'))) ++ B'.projLoansData ++
          (B'.pendingProjLoansData ++ B'.childOutSlotData ctx.edgeChildTys) := by
        dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]; simp [List.append_assoc]
      have hs := hmap_slice_B' heq
      simpa [RegionAbs.loansMutData_length, RegionAbs.numLoansMut] using hs
    have hfullIns_eq : fullIns = allIns.take B.numLoansMut ++
        (allIns.drop B'.numLoansMut).take B'.projLoansData.length ++
        (allIns.drop B'.numInSlots).take B'.pendingProjLoansData.length ++
        allIns.drop (B'.numInSlots + B'.pendingProjLoansData.length) := by
      have hpj_b'' : (B.projs.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) =
          (allIns.drop B'.numLoansMut).take B'.projLoansData.length := hpj_map.trans hpj_rem
      dsimp only [fullIns, RegionAbs.allInSlotData, RegionAbs.inSlotData]
      rw [show B.projLoansData = B.projs.filterMap AbsProj.projLoansSlotData? from rfl]
      simp only [List.map_append, hloans_map, hpj_b'', hpend_map, hch_map, List.append_assoc]
    have hlen_full : fullIns.length = (B.allInSlotData ctx.edgeChildTys).length := by simp [fullIns]
    have hl_t : (allIns.take B.numLoansMut).length = B.numLoansMut := List.length_take_of_le (by
      rw [hlen_rem, hlen_all_eq]; dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
      simp only [List.length_append, List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]; omega)
    have hlen_rem' : allIns.length = (B'.allInSlotData ctx.edgeChildTys).length := hlen_rem
    have hnlm' : B'.numLoansMutI = B.numLoansMutI := hnlm
    have hl_p : ((allIns.drop B'.numLoansMut).take B'.projLoansData.length).length = B.projLoansData.length := by
      rw [List.length_take_of_le (by
        rw [List.length_drop, hlen_rem']; dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
        simp only [List.length_append, List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut, hnlm']; omega), hlen_pj]
    have htake_full : fullIns.take B.numLoansMut = allIns.take B'.numLoansMut := by
      rw [hfullIns_eq, List.append_assoc, List.append_assoc, List.take_left' hl_t, hnlm]
    have hdrop_full : (fullIns.drop B.numLoansMut).take B.projLoansData.length =
        (B.projs.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) := by
      have hl_p' : ((allIns.drop B'.numLoansMut).take B'.projLoansData.length).length = B'.projLoansData.length := by
        rw [hl_p, hlen_pj]
      rw [hfullIns_eq, List.append_assoc, List.append_assoc, List.drop_left' hl_t, ← hlen_pj, List.take_left' hl_p',
        ← hpj_rem]; exact hpj_map.symm
    have hdrop_in_B : fullIns.drop B.numInSlots = allIns.drop B'.numInSlots := by
      have hassoc : ∀ {α : Type} (l₁ l₂ l₃ l₄ : List α), l₁ ++ l₂ ++ l₃ ++ l₄ = (l₁ ++ l₂) ++ (l₃ ++ l₄) :=
        fun _ _ _ _ => by simp [List.append_assoc]
      have hl_in : (allIns.take B.numLoansMut ++ (allIns.drop B'.numLoansMut).take B'.projLoansData.length).length = B.numInSlots := by
        rw [List.length_append, hl_t, hl_p, RegionAbs.numInSlots_eq]; rfl
      have hl_pd : ((allIns.drop B'.numInSlots).take B'.pendingProjLoansData.length).length = B'.pendingProjLoansData.length :=
        List.length_take_of_le (by
          rw [List.length_drop, hlen_rem']; dsimp only [RegionAbs.allInSlotData]
          rw [List.length_append, List.length_append, regionAbs_inSlotData_length_eq_numInSlots B']; omega)
      rw [hfullIns_eq, hassoc, List.drop_left' hl_in,
        ← List.take_append_drop B'.pendingProjLoansData.length (allIns.drop B'.numInSlots),
        List.take_left' hl_pd, List.drop_drop]
    ihave Hmut0 : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys B) (fullIns.take B.numLoansMut) nestedIns $$ [Hmut']
    · have hm_eq' : absMutLoanInputsNested (GF := GF) γt L' (regionAbsLoanMutTys (RegionAbs.expandSymRefMutNested σ σ₀ r B))
          (allIns.take (RegionAbs.expandSymRefMutNested σ σ₀ r B).numLoansMut) nestedIns =
          absMutLoanInputsNested γt L' (regionAbsLoanMutTys B) (fullIns.take B.numLoansMut) nestedIns := by
        change absMutLoanInputsNested γt L' (regionAbsLoanMutTys B') (allIns.take B'.numLoansMut) nestedIns = _
        rw [htake_full, hmut_tys]
      irevert Hmut'; rw [hm_eq']; iintro Hmut'
      iapply (absMutLoanInputsNested_congr_loanMap fun p hp => (hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm)
      iexact Hmut'
    ihave Hpmut0 : absProjMutInputs (GF := GF) γt S_sym B.projs ((fullIns.drop B.numLoansMut).take B.projLoansData.length) $$ [Hpmut']
    · have hp_eq : absProjMutInputs (GF := GF) γt S_sym' (RegionAbs.expandSymRefMutNested σ σ₀ r B).projs
          ((allIns.drop (RegionAbs.expandSymRefMutNested σ σ₀ r B).numLoansMut).take (RegionAbs.expandSymRefMutNested σ σ₀ r B).projLoansData.length) =
          absProjMutInputs γt S_sym' (B.projs.flatMap f)
            (((B.projs.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) := by
        change absProjMutInputs γt S_sym' (B.projs.flatMap f) ((allIns.drop B'.numLoansMut).take B'.projLoansData.length) = _
        rw [← hpj_rem]; rfl
      rw [hdrop_full]; irevert Hpmut'; rw [hp_eq]; iintro Hpmut'; iapply hpmut_ent; iexact Hpmut'
    ihave Hpend0 : absPendingProjInputs (GF := GF) γt ctx B.projs ((fullIns.drop B.numInSlots).take B.pendingProjLoansData.length) $$ [Hpend']
    · rw [hdrop_in_B, ← hppj_eq, ← (absPending_flatMap_expandSymRefMutNested (M := M) (inTable := []) σ σ₀ r B.projs _).2.1]
      dsimp only [B', RegionAbs.expandSymRefMutNested]; iexact Hpend'
    ihave Hch0 : absChildOutInputs ctx B.absId B.waitsOn (fullIns.drop (B.numInSlots + B.pendingProjLoansData.length)) $$ [Hch']
    · have hd : fullIns.drop (B.numInSlots + B.pendingProjLoansData.length) =
          allIns.drop (B'.numInSlots + B'.pendingProjLoansData.length) := by
        rw [← List.drop_drop, hdrop_in_B, hppj_eq, List.drop_drop]
      rw [hd]; dsimp only [B', RegionAbs.expandSymRefMutNested]; iexact Hch'
    ihave Hpsi0 := hpsi_ent $$ Hpsi'
    have hzip_in_B' : (B'.allInSlotData ctx.edgeChildTys).zip allIns =
        (B'.inSlotData ++ B'.pendingProjLoansData).zip (allIns.take (B'.inSlotData ++ B'.pendingProjLoansData).length) ++
          (B'.childOutSlotData ctx.edgeChildTys).zip (allIns.drop (B'.inSlotData ++ B'.pendingProjLoansData).length) := by
      have hlen1 : (B'.inSlotData ++ B'.pendingProjLoansData).length ≤ allIns.length := by
        rw [hlen_rem]; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append (bs := B'.childOutSlotData ctx.edgeChildTys)]
        exact Nat.le_add_right _ _
      have hz := List.zip_append (l₁ := B'.inSlotData ++ B'.pendingProjLoansData) (r₁ := B'.childOutSlotData ctx.edgeChildTys)
        (l₂ := allIns.take (B'.inSlotData ++ B'.pendingProjLoansData).length)
        (r₂ := allIns.drop (B'.inSlotData ++ B'.pendingProjLoansData).length) (List.length_take_of_le hlen1).symm
      rw [List.take_append_drop] at hz
      simpa [RegionAbs.allInSlotData, List.append_assoc] using hz
    have hzip_in_B : (B.allInSlotData ctx.edgeChildTys).zip fullIns =
        (B.inSlotData ++ B.pendingProjLoansData).zip (fullIns.take (B.inSlotData ++ B.pendingProjLoansData).length) ++
          (B.childOutSlotData ctx.edgeChildTys).zip (fullIns.drop (B.inSlotData ++ B.pendingProjLoansData).length) := by
      have hlen1 : (B.inSlotData ++ B.pendingProjLoansData).length ≤ fullIns.length := by
        rw [hlen_full]; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append (bs := B.childOutSlotData ctx.edgeChildTys)]
        exact Nat.le_add_right _ _
      have hz := List.zip_append (l₁ := B.inSlotData ++ B.pendingProjLoansData) (r₁ := B.childOutSlotData ctx.edgeChildTys)
        (l₂ := fullIns.take (B.inSlotData ++ B.pendingProjLoansData).length)
        (r₂ := fullIns.drop (B.inSlotData ++ B.pendingProjLoansData).length) (List.length_take_of_le hlen1).symm
      rw [List.take_append_drop] at hz
      simpa [RegionAbs.allInSlotData, List.append_assoc] using hz
    have hsfx_eq : (B.childOutSlotData ctx.edgeChildTys).zip (fullIns.drop (B.inSlotData ++ B.pendingProjLoansData).length) =
        (B'.childOutSlotData ctx.edgeChildTys).zip (allIns.drop (B'.inSlotData ++ B'.pendingProjLoansData).length) := by
      have hd : fullIns.drop (B.inSlotData ++ B.pendingProjLoansData).length =
          allIns.drop (B'.inSlotData ++ B'.pendingProjLoansData).length := by
        rw [List.length_append (bs := B.pendingProjLoansData), List.length_append (bs := B'.pendingProjLoansData),
          regionAbs_inSlotData_length_eq_numInSlots B, regionAbs_inSlotData_length_eq_numInSlots B',
          ← List.drop_drop, hdrop_in_B, hppj_eq, List.drop_drop]
      rw [hch_eq, hd]
    have hcongr_in : ∀ pid cid i dty,
        lookupSlotDataVal (appliedTable ++ (B'.allInSlotData ctx.edgeChildTys).zip allIns) (SlotKey.childOut pid cid i, dty) =
          lookupSlotDataVal (appliedTable ++ (B.allInSlotData ctx.edgeChildTys).zip fullIns) (SlotKey.childOut pid cid i, dty) := by
      intro pid cid i dty
      rw [hzip_in_B', hzip_in_B, ← hsfx_eq]
      exact lookupSlotDataVal_append_childOut_all'
        (inPlusPending_no_childOut' B' _ pid cid i) (inPlusPending_no_childOut' B _ pid cid i)
    ihave HexIn0 : extraInsEval ctx B.absId extraIn (appliedTable ++ (B.allInSlotData ctx.edgeChildTys).zip fullIns) $$ [HexIn]
    · have hex_eq : extraInsEval ctx B.absId extraIn (appliedTable ++ (B.allInSlotData ctx.edgeChildTys).zip fullIns) =
          extraInsEval ctx B.absId extraIn (appliedTable ++ (B'.allInSlotData ctx.edgeChildTys).zip allIns) :=
        extraInsEval_congr_table ctx B.absId fun p _ => by
          dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
          rw [List.mem_mapIdx] at hx; obtain ⟨i, _, rfl⟩ := hx
          exact (hcongr_in p.1 B.absId i _).symm
      have hex_eq2 : extraInsEval (GF := GF) ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId extraIn
          (appliedTable ++ (RegionAbs.allInSlotData ctx.edgeChildTys (RegionAbs.expandSymRefMutNested σ σ₀ r B)).zip allIns) =
          extraInsEval ctx B.absId extraIn (appliedTable ++ (B'.allInSlotData ctx.edgeChildTys).zip allIns) := rfl
      irevert HexIn; rw [hex_eq2]; iintro HexIn
      rw [hex_eq]; iexact HexIn
    ihave Hshr := hbag_in ls_in $$ Hshr'
    have hch_eq_w : absChildOutShrInputs (GF := GF) ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId
        (RegionAbs.expandSymRefMutNested σ σ₀ r B).waitsOn = absChildOutShrInputs ctx B.absId B.waitsOn := rfl
    irevert HchShr; rw [hch_eq_w]; iintro HchShr
    imod Hfun $$ %fullIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpend0 Hch0 HchShr Hpm Hres0 HexIn0 HexShrIn Hshr Hraw0 Hpsh0 Hpsi0 with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out
    have hchild_id : (ctx.childTys B'.absId).length = (ctx.childTys B.absId).length := rfl
    isplitl []; · ipureintro; rw [hallOut, hchild_id]; exact hout
    have hrem_eq : absChildOutOutputs (GF := GF) ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId
        (ctx.consumers (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId)
        (allOuts.drop B.allOutSlotData.length) =
        absChildOutOutputs ctx B.absId (ctx.consumers B.absId) (allOuts.drop B.allOutSlotData.length) := rfl
    have hch_shr_out_eq : absChildOutShrOutputs (GF := GF) ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId
        (ctx.consumers (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId) =
        absChildOutShrOutputs ctx B.absId (ctx.consumers B.absId) := rfl
    have hex_out_eq : extraOutsEval (GF := GF) ctx (RegionAbs.expandSymRefMutNested σ σ₀ r B).absId extraOuts
        (allOuts.drop B.allOutSlotData.length) =
        extraOutsEval ctx B.absId extraOuts (allOuts.drop B.allOutSlotData.length) := rfl
    have hbm_eq : absMutBorrowOutputsNested (GF := GF) γt L' ctx
        (regionAbsBorrowMutTys (RegionAbs.expandSymRefMutNested σ σ₀ r B))
        ((allOuts.take B.allOutSlotData.length).take B.numBorrowsMut) =
        absMutBorrowOutputsNested γt L' ctx (regionAbsBorrowMutTys B)
          ((allOuts.take B.allOutSlotData.length).take B.numBorrowsMut) := by
      change absMutBorrowOutputsNested γt L' ctx (regionAbsBorrowMutTys B') _ = _
      rw [hbor_tys]
    have hres_eq : absNestedLoanResiduals (GF := GF) ctx (regionAbsLoanMutTys B)
        (allIns.take (RegionAbs.expandSymRefMutNested σ σ₀ r B).numLoansMut) nestedIns =
        absNestedLoanResiduals ctx (regionAbsLoanMutTys B) (fullIns.take B.numLoansMut) nestedIns := by
      rw [htake_full]
    rw [hallOut, hnout, hnbm, hmut_tys, htake_full, hrem_eq, hch_shr_out_eq, hex_out_eq, hbm_eq]
    iframe HΨ Hrem HchShrOut Hextra HexShrOut
    isplitl [Hkp]
    · iapply (absMutBorrowOutputsNested_congr_loanMap fun p hp =>
        hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)) $$ Hkp
    isplitl [Hpout]; · rw [(hout_eq _).2]; iexact Hpout
    isplitl [Hpend_out]
    · have hp_out_eq : absPendingProjOutputs (GF := GF) γt M ctx
          (appliedTable ++ (RegionAbs.allInSlotData ctx.edgeChildTys (RegionAbs.expandSymRefMutNested σ σ₀ r B)).zip allIns)
          (RegionAbs.expandSymRefMutNested σ σ₀ r B).projs
          ((allOuts.take B.allOutSlotData.length).drop B.numOutSlots) =
          absPendingProjOutputs γt M ctx (appliedTable ++ (B'.allInSlotData ctx.edgeChildTys).zip allIns)
            (B.projs.flatMap f) ((allOuts.take B.allOutSlotData.length).drop B.numOutSlots) := rfl
      have hpend_tbl := absPendingProjOutputs_congr_inTable (GF := GF) (γt := γt) (M := M)
        (ctx := ctx) (ps := B.projs) (hvs := (allOuts.take B.allOutSlotData.length).drop B.numOutSlots)
        fun _ _ _ k_s _ hk => by
          obtain ⟨pid, cid, i, rfl⟩ := hloanChild _ _ hk
          exact (hcongr_in pid cid i _).symm
      rw [hp_out_eq, (absPending_flatMap_expandSymRefMutNested (M := M)
        (inTable := appliedTable ++ (B'.allInSlotData ctx.edgeChildTys).zip allIns)
        σ σ₀ r B.projs ((allOuts.take B.allOutSlotData.length).drop B.numOutSlots)).2.2.2, hpend_tbl]
      iexact Hpend_out
    isplitl [HresLoan]; · rw [← hmut_tys, ← htake_full]; iexact HresLoan
    isplitl [Hshr_out]; · iapply hbag_out ls_out $$ Hshr_out
    · rw [(hout_eq []).1]; iexact Hpso

/-! ## Section 4: `reorg_expandSymRefMutNested_sound` -/

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem allInSlotData_nodup' {A : RegionAbs} (edgeChildTys : AbsId → AbsId → List DataTy)
    (h1 : A.inSlotData.Nodup) (h2 : A.pendingProjLoansData.Nodup) (h3 : A.waitsOn.Nodup) :
    (A.allInSlotData edgeChildTys).Nodup := by
  have hchild_nd : (A.childOutSlotData edgeChildTys).Nodup := by
    suffices h : ∀ ws : List AbsId, ws.Nodup →
        (ws.flatMap (fun pid => (edgeChildTys pid A.absId).mapIdx fun idx dty => (SlotKey.childOut pid A.absId idx, dty))).Nodup from
      h A.waitsOn h3
    intro ws hws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.nodup_cons] at hws
      rw [List.flatMap_cons, List.nodup_append]
      have hw_nd : ((edgeChildTys w A.absId).mapIdx (fun idx dty => (SlotKey.childOut w A.absId idx, dty))).Nodup := by
        rw [List.Nodup, List.pairwise_iff_getElem]
        intro i j hi hj hij hpair
        simp only [List.getElem_mapIdx] at hpair
        have hki := (SlotKey.childOut.inj (congrArg Prod.fst hpair)).2.2
        exact absurd hki (Nat.ne_of_lt hij)
      refine ⟨hw_nd, ih hws.2, fun a ha b hb he => ?_⟩
      subst he
      rw [List.mem_mapIdx] at ha; obtain ⟨i₁, _, he1⟩ := ha
      rw [List.mem_flatMap] at hb; obtain ⟨w', hw', hb'⟩ := hb
      rw [List.mem_mapIdx] at hb'; obtain ⟨i₂, _, he2⟩ := hb'
      rw [← he1] at he2
      have hweq := (SlotKey.childOut.inj (congrArg Prod.fst he2)).1
      exact hws.1 (hweq ▸ hw')
  dsimp only [RegionAbs.allInSlotData]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, h2, fun ⟨sk, dty⟩ ha b hb he => ?_⟩, hchild_nd, fun ⟨sk, dty⟩ ha b hb he => ?_⟩
  · subst he
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hb
    cases p <;> simp [AbsProj.pendingProjLoansSlotData?] at hp
    rcases hp with ⟨_, _, rfl, rfl⟩
    rcases List.mem_append.mp ha with hm | hm
    · obtain ⟨⟨_, _⟩, _, hm'⟩ := List.mem_map.mp hm; cases hm'
    · obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hm
      cases q <;> simp [AbsProj.projLoansSlotData?] at hq
  · subst he
    obtain ⟨pid, _, hm⟩ := List.mem_flatMap.mp hb
    rw [List.mem_mapIdx] at hm; obtain ⟨idx, _, heq⟩ := hm
    rw [← heq] at ha
    rcases List.mem_append.mp ha with ha' | ha'
    · rcases List.mem_append.mp ha' with hm | hm
      · obtain ⟨⟨_, _⟩, _, hm'⟩ := List.mem_map.mp hm; cases hm'
      · obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hm
        cases q <;> simp [AbsProj.projLoansSlotData?] at hq
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp ha'
      cases p <;> simp [AbsProj.pendingProjLoansSlotData?] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem State.findSharedLoanVal?_expandSymRefMutNestedProjs
    (Ω : State) (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (ℓ' : Loan) :
    (Ω.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).findSharedLoanVal? ℓ' =
      Ω.findSharedLoanVal? ℓ' := by
  dsimp only [State.expandSymRefMutNestedProjs, State.findSharedLoanVal?]
  congr 1
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.findSome?_cons]
    have hnone : (Val.loanMut ℓ τ₀).findSharedLoan? ℓ' = none := rfl
    have hval_eq : (if B.absId == ownerId then
          { B with
            vals := B.vals ++ [Val.loanMut ℓ τ₀]
            projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
        else
          { B with
            projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }).vals.findSome?
        (fun (v : Val) => v.findSharedLoan? ℓ') =
      B.vals.findSome? (fun (v : Val) => v.findSharedLoan? ℓ') := by
      split
      · simp only [List.findSome?_append, List.findSome?_cons, List.findSome?_nil]
        rw [hnone]
        cases B.vals.findSome? (fun (v : Val) => v.findSharedLoan? ℓ') <;> rfl
      · rfl
    rw [hval_eq]
    cases B.vals.findSome? (fun (v : Val) => v.findSharedLoan? ℓ') with
    | none => exact ih
    | some _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem stateValSymBs_expandSymRefMutNestedProjs
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {id₀ : Ident} {v_r v_r' : Val}
    (hget : Ω.env.get? id₀ = some v_r)
    (hvl : v_r.lookup (holeToValHole h) = some (.symB σ (.refMut r τ₀)))
    (hvu : v_r.update (holeToValHole h) (.borrowMut ℓ (.symB σ₀ τ₀)) = some v_r')
    (hΩ₁ : Ω₁ = Ω.set id₀ v_r')
    (hσ_mem : σ ∈ stateValSymBs Ω) :
    (stateValSymBs (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀)).Perm
      (σ₀ :: (stateValSymBs Ω).erase σ) := by
  have habs_sym : ((Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs.flatMap
      fun A => A.vals.flatMap valAllSymBs) =
      Ω₁.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
    dsimp only [State.expandSymRefMutNestedProjs]
    clear hget hvl hvu hΩ₁ hσ_mem
    induction Ω₁.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]
      congr 1
      split <;> simp [List.flatMap_append, valAllSymBs]
  have h_s := stateValSymBs_set_perm_diff hget hvl hvu
  have h_w : valAllSymBs (Val.borrowMut ℓ (.symB σ₀ τ₀)) = [σ₀] := rfl
  have h_o : valAllSymBs (.symB σ (.refMut r τ₀)) = [σ] := rfl
  rw [h_w, h_o] at h_s
  have h3 := List.perm_cons_erase hσ_mem
  have hperm1 : (stateValSymBs (Ω.set id₀ v_r')).Perm (σ₀ :: (stateValSymBs Ω).erase σ) := by
    have h4 : (σ₀ :: (stateValSymBs Ω).erase σ).Perm ([σ₀] ++ (stateValSymBs Ω).erase σ) := .refl _
    rw [List.perm_iff_count] at h_s h3 ⊢
    intro s; have hc1 := h_s s; have hc3 := h3 s
    rw [List.count_cons]
    simp only [List.count_append, List.count_cons, List.count_nil] at hc1 hc3
    omega
  have henv_eq : (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).env = (Ω.set id₀ v_r').env := by
    dsimp only [State.expandSymRefMutNestedProjs]; rw [hΩ₁]
  have h_st : stateValSymBs (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) = stateValSymBs (Ω.set id₀ v_r') := by
    dsimp only [stateValSymBs]; rw [henv_eq, habs_sym, hΩ₁]
  rwa [h_st]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownIdEntry_expandSymRefMutNested_other
    {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ ρ₂ : SemEnv Eff} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {Ω : State} {id' : Ident} {w' : Val} {ℓ : Loan} {ℓ_pl : LLBC.Loan}
    {σ₀ : SymId} {hv : DataVal} {r_sym_new : SymReal}
    (hfresh₀ : Ω.FreshSym σ₀)
    (hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false)
    (hg' : Ω id' = some w')
    (hρ₂_vars : ρ₂.vars = (ρ.setVar (.sym σ₀) hv).vars)
    (hL' : L' = fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') :
    OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
      OwnIdEntry γt L' S (S_sym.put σ₀ r_sym_new) ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w' := by
  subst hL'
  refine (OwnIdEntry.congr_env (ρ₀ := ρ.vars) (ρ₁ := ρ₂.vars)
    (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
    (fun σ' hc => by
      have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', by subst he; exact hc⟩)
      exact (by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀] :
        ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')).symm)).trans ?_
  refine (OwnIdEntry.congr_loanMap (L := L) (L' := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') fun ℓ' hc => by
    have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
    rw [beq_false_of_ne hne_ℓ]; rfl).trans ?_
  exact OwnIdEntry.congr_symCtx (S_sym := S_sym) (S_sym' := S_sym.put σ₀ r_sym_new) fun σ' hc =>
    (SymCtx.put_ne _ (fun he => hfresh₀ (Or.inl ⟨id', w', hg', by subst he; exact hc⟩)) _).symm

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem expandSymRefMutNested_prep
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId}
    {r : RegionVar} {τ₀ : Ty} {id₀ : Ident} {v_r v_r' : Val} {ρ : SemEnv Eff}
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hbor : τ₀.hasBorrows = Bool.true)
    (hfresh₀ : Ω.FreshSym σ₀)
    (hget : Ω.get? id₀ = some v_r)
    (hvl : v_r.lookup (holeToValHole h) = some (.symB σ (.refMut r τ₀)))
    (hvu : v_r.update (holeToValHole h) (.borrowMut ℓ (.symB σ₀ τ₀)) = some v_r')
    (hΩ₁ : Ω₁ = Ω.set id₀ v_r')
    (hσ_mem : σ ∈ stateValSymBs Ω)
    (hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false)
    (hsb_perm' : (stateValSymBs (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀)).Perm (σ₀ :: (stateValSymBs Ω).erase σ))
    (hsb_nd : (stateValSymBs Ω).Nodup)
    (hval : ∀ ℓ_shr w₀, Ω.findSharedLoanVal? ℓ_shr = some w₀ →
      ∃ v_llbc hv_w, S ℓ_shr = some (v_llbc, hv_w) ∧ v_llbc.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ.vars w₀ v_llbc hv_w S_sym)
    (hwf : NestedReorgBaseWF Ω ρ) :
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) -∗
    symRawShrBagOf γt S_sym (stateValSymBs Ω) -∗
    ∃ (ℓ_pl : LLBC.Loan) (v_in : LLBC.Val) (hv : DataVal) (shrOrig : ShrList) (r_sym : SymReal) (isOwn : Bool),
      ⌜DataValHasTy hv (eraseTyData τ₀) ∧
       ρ.vars.lookup? (.sym σ) = some hv ∧ S_sym σ = some r_sym ∧
       r_sym.lv = .borrowMut ℓ_pl v_in ∧ r_sym.shrOrig = shrOrig ∧
       (∀ R' τ₀', EqUpToRegions τ₀' τ₀ → τ₀'.containsAnyRegion R' = Bool.false →
         (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R' shrOrig τ₀' v_in) ∧
       (τ₀.hasShrBorrows = Bool.false → ShrSpineOK τ₀ v_in = Bool.true) ∧
       (h.insideSharedValue = Bool.false → isOwn = Bool.true ∧ r_sym = .owned (.borrowMut ℓ_pl v_in) shrOrig) ∧
       (h.insideSharedValue = Bool.true →
         isOwn = Bool.false ∧ SymTyMatchesShr τ₀ v_in hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ₀ v_in hv))⌝ ∗
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S_sym' : SymCtx := S_sym.put σ₀ (if isOwn then .owned v_in shrOrig else .shared v_in shrOrig)
      let ρ₁ := ρ.setVar (.sym σ₀) hv
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω₁.env, OwnIdEntry γt L' S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        symRawShrBagOf γt S_sym' (stateValSymBs (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀))) := by
  let w_new := Val.borrowMut ℓ (.symB σ₀ τ₀)
  have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
  iintro Henv Hsb
  cases h_inShr : h.insideSharedValue with
  | false =>
    have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
      rw [holeToValHole_insideSharedValue]; exact h_inShr
    icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
      ⟨Hid, Hrest⟩
    icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
    icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
    ihave ⟨%hρ_σ, Hsub⟩ : ⌜ρ.vars.lookup? (.sym σ) = some hu⌝ ∗
        OwnValLoanFrac (GF := GF) γt L S ρ.vars fb_u fl_u (.symB σ (.refMut r τ₀)) u_llbc hu S_sym $$ [Hsub]
    · dsimp only [OwnValLoanFrac]
      icases Hsub with ⟨%shr', %hp⟩
      isplitl []; · ipureintro; exact hp.1
      · iexists shr'; ipureintro; exact hp
    icases (OwnValLoanFrac.expandSymRefMutNested (σ₀ := σ₀) (ℓ := ℓ) hbor) $$ Hsub with
      ⟨%ℓ_pl, %v_in, %shrOrig, ⟨%hu_eq, %hS_σ, %hm₀, %htok₀, %hfb_u, %hfl_u⟩, Hmut_vf⟩
    subst hu_eq
    have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ
    icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
    ihave Htok₀ : symRawShrTokBag γt shrOrig $$ [Htok_σ]
    · dsimp only [SymReal.shrOrig]; exact .rfl
    have hno_reg : ∀ R' τ₀', EqUpToRegions τ₀' τ₀ → τ₀'.containsAnyRegion R' = Bool.false →
        (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R' shrOrig τ₀' v_in :=
      fun R' τ₀' heq hnc => ProjResShrCore_of_not_containsAnyRegion_own Bool.false hm₀ heq hnc shrOrig htok₀
    iexists ℓ_pl, v_in, hu, shrOrig, (.owned (.borrowMut ℓ_pl v_in) shrOrig), Bool.true
    isplitl []
    · ipureintro; exact ⟨hm₀.valHasType, hρ_σ, hS_σ, rfl, rfl, hno_reg,
        fun hno => ShrSpineOK_of_SymTyMatchesOwn hm₀ hno, fun _ => ⟨rfl, rfl⟩, fun he => by cases he⟩
    iintro %ρ₂ %hρ₂_vars
    let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
    let S_sym' : SymCtx := S_sym.put σ₀ (.owned v_in shrOrig)
    have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf =>
      SymCtx.put_ne _ (fun he => hnf (by subst he; exact hfresh₀)) _
    have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
        ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
      have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, by subst he; exact hc⟩)
      rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
    have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc =>
      SymCtx.put_ne _ (fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, by subst he; exact hc⟩)) _
    have hρ_var_eq : ρ₂.vars = ρ.vars.set (.sym σ₀) hu := by rw [hρ₂_vars]; rfl
    have hmut_eq : OwnValLoanFrac (GF := GF) γt L' S (ρ.vars.set (.sym σ₀) hu) FracMap.empty FracMap.empty
        w_new (.borrowMut ℓ_pl v_in) hu S_sym' =
        OwnValLoanFrac γt L' S ρ₂.vars FracMap.empty FracMap.empty w_new (.borrowMut ℓ_pl v_in) hu S_sym' := by
      rw [← hρ_var_eq]
    irevert Hmut_vf; rw [hmut_eq]; iintro Hmut_vf
    icases Hclose_vf $$ %L' %S %ρ₂.vars %S_sym' %w_new %(.borrowMut ℓ_pl v_in) %hu %FracMap.empty %FracMap.empty %v_r'
        %⟨hvu, (fun ℓ' hc => by
            have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
            dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl),
          (fun _ _ => rfl), hρ_id_vars, hS_id_sym⟩ Hmut_vf with
      ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
    have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
    subst hv'
    rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
    have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, hfb_u, FracMap.empty_add]
    have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
    ihave Hvf'' : OwnValLoanFrac γt L' S ρ₂.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r S_sym' $$ [Hvf']
    · rw [← hfb_id, ← hfl_id]; iexact Hvf'
    ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
    · iapply (OwnIdEntry_equiv id₀ v_r').mpr
      iexists v_llbc, hv_r
      isplitl []
      · ipureintro
        refine ⟨hloc ▸ hvar, fun hn => False.elim (by
          have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
          simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_r (val_isBot_false_of_lookup_ne_bot' hvl rfl)]
      · isplitl [Hpt]; · rw [hloc]; iexact Hpt
        · iexact Hvf''
    ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
        OwnIdEntry (GF := GF) γt L' S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
        by_cases hne_id : id' = id₀
        · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
        · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          have hg' : Ω id' = some w' := by show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
          exact ownIdEntry_expandSymRefMutNested_other hfresh₀ hno_ℓ_env hg' hρ₂_vars rfl) $$ Hrest
    have hsb__t : S_sym.put σ₀ (if Bool.true = Bool.true then SymReal.owned v_in shrOrig else SymReal.shared v_in shrOrig) = S_sym' := by
      simp [S_sym']
    rw [hsb__t]
    isplitl [Hid' Hrest']
    · rw [hΩ₁]; dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
      isplitl [Hid']; · iexact Hid'
      · iexact Hrest'
    · iapply (symRawShrBagOf_perm hsb_perm'.symm)
      rw [← List.singleton_append]
      iapply (symRawShrBagOf_append _ _).mpr
      isplitl [Htok₀]
      · dsimp only [symRawShrBagOf, S_sym', SymCtx.put]; simp only [beq_self_eq_true, ↓reduceIte, SymReal.shrOrig]
        iframe Htok₀
      · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs =>
          hS_old_all s (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hs))))
        iexact Hsb_rem
  | true =>
    obtain ⟨ℓ_shr, w₀, vh_w, hfind_w, hlk_w⟩ :=
      State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
    obtain ⟨_, _, _, _, hvm⟩ := hval ℓ_shr w₀ hfind_w
    obtain ⟨_, hu, hvm_u⟩ := valMatchesLLBCShr_lookup' hlk_w hvm
    dsimp only [ValMatchesLLBCShr] at hvm_u
    rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_u, htok_u, _⟩
    cases hm_u with | @refMut _ _ ℓ_pl v_in _ _ _ _ hsz _ _ fbor =>
    have hm₀ := fbor hbor
    have htok₀ : SymShrTokMatch shrOrig (symShrLeaves τ₀ v_in hu) := by
      dsimp only [symShrLeaves] at htok_u
      cases hhs : τ₀.hasRef
      · simp only [hhs, Bool.false_eq_true, ↓reduceIte] at htok_u
        rwa [symShrLeaves_nil_of_hasRef_false' hhs]
      · simpa [hhs] using htok_u
    have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
      obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.refMut r τ₀)
        (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
      have heq_hv : hv_wt = hu := by
        have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt
        rw [hρ_σ] at this; cases this; rfl
      subst heq_hv; simpa [eraseTyData] using hty_wt
    have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ
    icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
    ihave Htok₀ : symRawShrTokBag γt shrOrig $$ [Htok_σ]
    · dsimp only [SymReal.shrOrig]; exact .rfl
    have hno_reg : ∀ R' τ₀', EqUpToRegions τ₀' τ₀ → τ₀'.containsAnyRegion R' = Bool.false →
        (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R' shrOrig τ₀' v_in :=
      fun R' τ₀' heq hnc => ProjResShrCore_of_not_containsAnyRegion_shr Bool.false hm₀ heq hnc shrOrig htok₀
    iexists ℓ_pl, v_in, hu, shrOrig, (.shared (.borrowMut ℓ_pl v_in) shrOrig), Bool.false
    isplitl []
    · ipureintro; exact ⟨hwt_hv, hρ_σ, hS_σ, rfl, rfl, hno_reg,
        fun hno => ShrSpineOK_of_SymTyMatchesShr hm₀ hno, (fun he => by cases he), fun _ => ⟨rfl, hm₀, htok₀⟩⟩
    iintro %ρ₂ %hρ₂_vars
    let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
    let S_sym' : SymCtx := S_sym.put σ₀ (.shared v_in shrOrig)
    have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf =>
      SymCtx.put_ne _ (fun he => hnf (by subst he; exact hfresh₀)) _
    have hvh_s : (holeToValHole h).insideSharedValue = Bool.true := by
      rw [holeToValHole_insideSharedValue]; exact h_inShr
    have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
      have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
    have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
        ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
      have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, by subst he; exact hc⟩)
      rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
    have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc =>
      SymCtx.put_ne _ (fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, by subst he; exact hc⟩)) _
    have hρ_top : v_r.isBot = Bool.false → ρ₂.vars.lookup? (identKey id₀) = ρ.vars.lookup? (identKey id₀) := fun _ => by
      rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
    have hρ₀ : ρ₂.vars.lookup? (.sym σ₀) = some hu := by
      rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
    have hS_new : S_sym' σ₀ = some (.shared v_in shrOrig) := SymCtx.put_self _ _ _
    have hid_eq : fracsEnv id₀ = (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) := by
      simp [FracMap.empty_add]
    icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
      ⟨Hid, Hrest⟩
    ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid]
    · iapply (OwnIdEntry.congr_frac
        (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id')
        hid_eq rfl)
      iapply (OwnIdEntry.update_at_shared_hole (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
        (huw := fun {q_amb a f_b f_l u_llbc hu_p} => by
          iintro ⟨Hsh, _⟩
          have Hsh_rho : OwnShrPayload (GF := GF) γt L S ρ.vars q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu_p S_sym ⊢
              ⌜hu_p = hu⌝ ∗ OwnShrPayload γt L S ρ.vars q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu S_sym := by
            dsimp only [OwnShrPayload]
            iintro ⟨%shr', ⟨%hρ_p, %hp2⟩, Hcells⟩
            have heq_p : hu_p = hu := by rw [hρ_σ] at hρ_p; cases hρ_p; rfl
            subst heq_p
            isplitl []; · ipureintro; rfl
            · iexists shr'; isplitl []; · ipureintro; exact ⟨hρ_p, hp2⟩
              · iexact Hcells
          icases Hsh_rho $$ Hsh with ⟨%heq_p, Hsh⟩
          subst heq_p
          iapply (OwnShrPayload.expandSymRefMutNested (L' := L') (S_sym' := S_sym') (ρ' := ρ₂.vars)
            hbor hS_σ (by simp [L']) hρ₀ hS_new)
          iexact Hsh)
        hvl hvu hvh_s ((val_isBot_false_of_update_ne_bot' hvu rfl).trans (val_isBot_false_of_lookup_ne_bot' hvl rfl).symm)
        (fun hn => False.elim (by
          have hnv := valHasNoBorrowMutAndLoans_of_lookup hn hvl
          simp [valHasNoBorrowMutAndLoans] at hnv))
        hρ_top hL'_old_id (fun _ _ => rfl) hρ_id_vars hS_id_sym)
      · isplitl [Hid]; · iexact Hid
        · ipureintro; trivial
    ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
        OwnIdEntry (GF := GF) γt L' S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
        by_cases hne_id : id' = id₀
        · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
        · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          have hg' : Ω id' = some w' := by show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
          exact ownIdEntry_expandSymRefMutNested_other hfresh₀ hno_ℓ_env hg' hρ₂_vars rfl) $$ Hrest
    have hsb__f : S_sym.put σ₀ (if Bool.false = Bool.true then SymReal.owned v_in shrOrig else SymReal.shared v_in shrOrig) = S_sym' := by
      simp [S_sym']
    rw [hsb__f]
    isplitl [Hid' Hrest']
    · rw [hΩ₁]; dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
      isplitl [Hid']; · iexact Hid'
      · iexact Hrest'
    · iapply (symRawShrBagOf_perm hsb_perm'.symm)
      rw [← List.singleton_append]
      iapply (symRawShrBagOf_append _ _).mpr
      isplitl [Htok₀]
      · dsimp only [symRawShrBagOf, S_sym', SymCtx.put]; simp only [beq_self_eq_true, ↓reduceIte, SymReal.shrOrig]
        iframe Htok₀
      · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs =>
          hS_old_all s (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hs))))
        iexact Hsb_rem

/-- Soundness of `ReorgITreeM.expandSymRefMutNested` (`applyReorgExpandSymRefMutNestedITree`)
    directly over `OwnStateNestedBaseFrameAt`, `NestedReorgBaseWF`, and `UniversalNestedCtxWF`. -/
theorem reorg_expandSymRefMutNested_sound
    {R : Type} {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ M)
    {m : SymMode} {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
    {pre suf : List AbsProj} {k : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hbor : τ₀.hasBorrows = Bool.true)
    (hshape : τ₀.nestedMutShapeOk = Bool.true)
    (hnoSelf : τ₀.containsRegion r = Bool.false)
    (hnoRefInRef : τ₀.noRefInRef = Bool.true)
    (hnoOwnerRef : τ₀.hasShrBorrows = Bool.false ∨ τ₀.containsAnyRegion R_reg = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ)
    (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoOtherOwner : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
    (hnoOtherR : ∀ B ∈ Ω₁.abs, B.absId ≠ ownerId → ∀ p ∈ B.projs,
      p.isProjLoans = Bool.true → p.symId = σ →
      r ∉ p.regions ∧ (∀ r' τ₀', p.ty = .refMut r' τ₀' → r' ∉ p.regions))
    (hnotAbs : h.insideAbs = Bool.false)
    (hwf : NestedReorgBaseWF Ω ρ)
    (hctx : UniversalNestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) ρ' ∧
         UniversalNestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx'
          (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  let w_new := Val.borrowMut ℓ (.symB σ₀ τ₀)
  let Ω' := Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀
  let ctx' := resCtxDropLoan ctx ℓ
  have hctx' : UniversalNestedCtxWF ctx' := hctx.resCtxDropLoan ℓ
  obtain ⟨id₀, v_r, v_r', hr, hget, hvl, hvu, hΩ₁⟩ :=
    id_lookup_update_of_insideAbs_false hnotAbs hlook hupd
  have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
  have hσ_mem : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs' hσ_mem)
  have hsymB_τ : StateSymBType Ω σ (.refMut r τ₀) :=
    stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])
  have howner_orig : Ω.findAbs? ownerId = some A_owner := by
    simpa [State.findAbs?, hΩ₁, State.set] using howner
  have hA_mem : A_owner ∈ Ω.abs := List.mem_of_find?_eq_some howner_orig
  have hAid : A_owner.absId = ownerId := by
    simpa [State.findAbs?] using List.find?_some howner_orig
  have hw_nls : ∀ ℓ', w_new.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    simp [w_new, Val.containsLoanShr]
  have hw_nbr : ∀ ℓ', w_new.containsBorrowShrRes ℓ' = Bool.false := fun ℓ' => by
    simp [w_new, Val.containsBorrowShrRes]
  have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun ℓ' =>
    Val.countLoanShr_eq_zero_of_containsLoanShr_false (hw_nls ℓ')
  have hv_r'_eqs :
      (∀ ℓ', v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ') ∧
      (∀ ℓ', v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ') ∧
      (∀ ℓ', v_r'.containsLoanMut ℓ' = v_r.containsLoanMut ℓ') ∧
      (∀ ℓ', ℓ' ≠ ℓ → v_r'.containsLoan ℓ' = v_r.containsLoan ℓ') := by
    obtain ⟨h1, h2, h3, h4⟩ := val_contains_or_of_lookup_update hvl hvu
    refine ⟨fun ℓ' => ?_, fun ℓ' => ?_, fun ℓ' => ?_, fun ℓ' hne => ?_⟩
    · simpa [Val.containsBorrowShrRes, hw_nbr ℓ'] using h1 ℓ' rfl
    · simpa [Val.containsLoanShr, hw_nls ℓ'] using h2 ℓ' rfl
    · simpa [w_new, Val.containsLoanMut] using h3 ℓ' rfl
    · have hwl : w_new.containsLoan ℓ' = Bool.false := by
        simp [w_new, Val.containsLoan, hne]
      rw [h4 ℓ' rfl, hwl, Bool.or_false]
  have hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false := fun id' u' hg =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id', u', hg, hc⟩)
  have hno_ℓ_abs : ∀ B ∈ Ω.abs, B.containsLoan ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩)
  have hsb_perm' : (stateValSymBs Ω').Perm (σ₀ :: (stateValSymBs Ω).erase σ) :=
    stateValSymBs_expandSymRefMutNestedProjs hget hvl hvu hΩ₁ hσ_mem
  have hno_pb_all : ∀ B ∈ Ω.abs, ∀ τ' R', AbsProj.projBorrows σ τ' R' ∈ B.projs → False :=
    fun B hB τ' R' hp => hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R' hp hσ_mem
  have hA_own_projs' : A_owner.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) = pre ++ suf := by
    have hnone_p : ∀ xs : List AbsProj, (∀ p ∈ xs, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ)) →
        xs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) = xs := fun xs hxs =>
      absProj_expandSymRefMutNested_self_of_no_projLoans xs σ σ₀ r (by
        rw [List.any_eq_false]; intro p hp
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact hxs p hp)
    rw [hprojs, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hnone_p pre (fun p hp => hnoOtherOwner p (List.mem_append_left _ hp)),
      hnone_p suf (fun p hp => hnoOtherOwner p (List.mem_append_right _ hp))]
    simp [AbsProj.expandSymRefMutNested, hmemReg]
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges, %hExt,
      ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
        %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsListNested.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  have hsb_erase : (stateValSymBs Ω).Perm (σ :: (stateValSymBs Ω).erase σ) := List.perm_cons_erase hσ_mem
  ihave Hprep := expandSymRefMutNested_prep (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
    (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
    (ownerId := ownerId) hlook hbor hfresh₀ hget hvl hvu hΩ₁ hσ_mem hno_ℓ_env hsb_perm' hsb_nd hval hwf $$ Henv Hsb
  icases Hprep with ⟨%ℓ_pl, %v_in, %hv, %shrOrig, %r_sym, %isOwn,
    ⟨%hwt_hv, %hρ_σ, %hS_σ, %hlv_eq, %hshr_eq, %hno_reg, %hsp₀, %hsh_f, %hsh_t⟩, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some hv := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.refMut r τ₀)) := by
      simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  let wrapA : RegionAbs → BackClosure Eff → BackClosure Eff := fun A backA =>
    let A_projs := A.expandSymRefMutNested σ σ₀ r
    let A' := if A.absId == ownerId then { A_projs with vals := A_projs.vals ++ [.loanMut ℓ τ₀] } else A_projs
    wrapBackExpandRefMutNested Ω.edgeChildTysOf ownerId ℓ σ σ₀ r A A' backA
  let ρ₁ := ρ.setVar (.sym σ₀) hv
  obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_backs σ wrapA Ω.abs ρ₁
    (fun B hB _ => hbacks B hB)
  have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    change ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne₀]
  have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
    hρ_old_sym σ' (fun hfr => hfr hc)
  have hρ₀_get : ρ₂.getVar (.sym σ₀) = some hv := by
    change ρ₂.vars.lookup? (.sym σ₀) = some hv
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := expandSymRefMutNested_preserves_nestedReorgBaseWF hwf hm hlook hbor hshape hnoSelf hnoRefInRef
    hnoOwnerRef hfreshLoan hfresh₀ hupd huniq howner huniqOwner hprojs hmemReg hnoOtherOwner hnoOtherR
    hnotAbs hρ_old_cs ⟨hv, hρ₀_get, hwt_hv⟩
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]
  rw [wpWithFail_applyReorgExpandSymRefMutNestedITree _ M Φ_fail Ω h ownerId ℓ σ σ₀ r τ₀ k ρ
    hf_h hfρ hwrap]
  iintro Hwp
  icases Hcont $$ %ρ₂ %hρ₂_vars with ⟨Henv', Hsb'⟩
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  let S_sym' : SymCtx := S_sym.put σ₀ (if isOwn then .owned v_in shrOrig else .shared v_in shrOrig)
  have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf =>
    SymCtx.put_ne _ (fun he => hnf (by subst he; exact hfresh₀)) _
  have hS_other_abs : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isPending = Bool.false → p.symId ≠ σ →
      S_sym' p.symId = S_sym p.symId := fun B hB p hp hnp _ =>
    hS_old_all p.symId (fun hfr => hfr (.inr ⟨B, hB, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨p, hp, by
        cases p with
        | projLoans _ _ _ => simp [AbsProj.containsSym, AbsProj.symId]
        | projBorrows _ _ _ => simp [AbsProj.containsSym, AbsProj.symId]
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hnp⟩⟩))
  have hS_new : S_sym' σ₀ = some (if isOwn then .owned v_in shrOrig else .shared v_in shrOrig) :=
    SymCtx.put_self _ _ _
  have hS_new_lv : (if isOwn then SymReal.owned v_in shrOrig else SymReal.shared v_in shrOrig).lv = v_in := by
    cases isOwn <;> rfl
  have hS_new_shr : (if isOwn then SymReal.owned v_in shrOrig else SymReal.shared v_in shrOrig).shrOrig = shrOrig := by
    cases isOwn <;> rfl
  have hL_old_abs : ∀ B ∈ Ω.abs, ∀ ℓ', B.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun B hB ℓ' hc => by
    have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
    dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
  let f_abs : RegionAbs → RegionAbs := fun B =>
    let B_projs := B.expandSymRefMutNested σ σ₀ r
    if B.absId == ownerId then { B_projs with vals := B_projs.vals ++ [.loanMut ℓ τ₀] } else B_projs
  have hf_abs_id : ∀ B : RegionAbs, (f_abs B).absId = B.absId := fun B => by
    dsimp only [f_abs]; split <;> rfl
  have hf_abs_waits : ∀ B : RegionAbs, (f_abs B).waitsOn = B.waitsOn := fun B => by
    dsimp only [f_abs]; split <;> rfl
  have hf_abs_edge : ∀ B : RegionAbs, (f_abs B).edgeOutTys = B.edgeOutTys := fun B => by
    dsimp only [f_abs]; split <;> rfl
  have habs_eq : Ω'.abs = Ω.abs.map f_abs := by
    dsimp only [Ω', State.expandSymRefMutNestedProjs]; rw [hΩ₁]; rfl
  have hchild_eq_of_mem : ∀ B ∈ Ω.abs, B.childOutSlotData Ω.edgeChildTysOf = B.childOutSlotData ctx.edgeChildTys := by
    intro B hB
    dsimp only [RegionAbs.childOutSlotData]
    have hfm : ∀ {α β : Type} {l : List α} {f g : α → List β}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
      intro α β l f g h; induction l with | nil => rfl | cons x xs ih => simp [h x (.head _), ih fun y hy => h y (.tail _ hy)]
    refine hfm fun pid hpid => ?_
    obtain ⟨P, hP_mem, hP_id⟩ := hwf.waitsOnWF.targets_exist B hB pid hpid
    have hfind_p : Ω.findAbs? pid = some P := by
      cases hf : Ω.findAbs? pid with
      | none => exfalso; exact (List.find?_eq_none.mp hf P hP_mem) (beq_iff_eq.mpr hP_id)
      | some Q =>
        dsimp only [State.findAbs?] at hf
        have hQ_mem := List.mem_of_find?_eq_some hf
        have hQ_id : Q.absId = pid := beq_iff_eq.mp (List.find?_some (p := fun A : RegionAbs => A.absId == pid) hf)
        exact congrArg some (abs_eq_of_nodup_absId habs_nodup hQ_mem hP_mem (hQ_id.trans hP_id.symm))
    dsimp only [State.edgeChildTysOf]; rw [hfind_p]; dsimp only; congr 1
    exact ((hdag P hP_mem).2.2.1 B.absId).symm.trans (congrArg (fun p => ctx.edgeChildTys p B.absId) hP_id)
  ihave Habs' : OwnAbsListNested (GF := GF) γt M L' S S_sym' ρ₂ ctx' fracsReq fracsOut Ω'.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · rw [habs_eq]; dsimp only [OwnAbsListNested]; rw [BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono
      (Φ := fun _ B => OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId)
        B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId)
        (edgesExtraShrOuts edges B.absId) (edgesExtraShrIns edges B.absId))
      (fun {idx B} hgetB => by
        have hB := List.mem_of_getElem? hgetB
        rw [hf_abs_id B]
        have hB_nd_all : ((f_abs B).allInSlotData ctx'.edgeChildTys).Nodup := by
          have hmem' : f_abs B ∈ Ω'.abs := by rw [habs_eq]; exact List.mem_map_of_mem hB
          exact allInSlotData_nodup' ctx'.edgeChildTys (hwf'.projWF.inSlotNodup _ hmem')
            (hwf'.pendingProjSlotWF.inSlotNodup _ hmem') (hwf'.waitsOnWF.nodup _ hmem')
        have hdrop_B : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId)
            B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId)
            (edgesExtraShrOuts edges B.absId) (edgesExtraShrIns edges B.absId) ⊢
            OwnAbsEntryNested γt M L S S_sym ρ ctx' (fracsReq B.absId) (fracsOut B.absId)
              B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId)
              (edgesExtraShrOuts edges B.absId) (edgesExtraShrIns edges B.absId) :=
          OwnAbsEntryNested.congr_resCtxDropLoan (hno_ℓ_abs B hB)
        refine hdrop_B.trans ?_
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          have hfeq : f_abs A_owner = { A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } := by
            dsimp only [f_abs, RegionAbs.expandSymRefMutNested]; simp [hAid, hA_own_projs']
          rw [hfeq] at hB_nd_all ⊢
          obtain ⟨backA, hbackA⟩ := Option.isSome_iff_exists.mp (hbacks A_owner hA_mem)
          have hany_true : A_owner.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := by
            rw [List.any_eq_true]; refine ⟨.projLoans σ (.refMut r τ₀) R_reg, ?_, by simp [AbsProj.isProjLoans, AbsProj.symId]⟩
            rw [hprojs]; simp
          have hback_new : ρ₂.getBack A_owner.absId = some (wrapBackExpandRefMutNested ctx'.edgeChildTys ownerId ℓ σ σ₀ r A_owner
              { A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } backA) := by
            have hb2 := getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hA_mem hany_true hbackA
            have hA_projs_eq : { A_owner.expandSymRefMutNested σ σ₀ r with
                vals := (A_owner.expandSymRefMutNested σ σ₀ r).vals ++ [Val.loanMut ℓ τ₀] } =
                { A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } := by
              dsimp only [RegionAbs.expandSymRefMutNested]; rw [hA_own_projs']
            have hce := hchild_eq_of_mem A_owner hA_mem
            have hce' : ({ A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf }.childOutSlotData Ω.edgeChildTysOf) =
                ({ A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf }.childOutSlotData ctx'.edgeChildTys) := hce
            dsimp only [wrapA] at hb2
            simp only [hAid, beq_self_eq_true, ↓reduceIte, hA_projs_eq] at hb2
            rw [hAid] at hce' ⊢
            rwa [wrapBackExpandRefMutNested_congr_edge hce hce'] at hb2
          exact OwnAbsEntryNested.expandSymRefMutNested_owner hAid hprojs hmemReg hbor hshape
            hnoOtherOwner hnoOwnerRef hS_σ hlv_eq hshr_eq hno_reg (hS_other_abs A_owner hA_mem)
            (hno_pb_all A_owner hA_mem) (by simp [L']) (hL_old_abs A_owner hA_mem) hB_nd_all
            hctx'.loanChildSlot_isChildOut (fun _ _ _ => by simp [ctx', resCtxDropLoan]) hbackA hback_new
        · have hfeq : f_abs B = B.expandSymRefMutNested σ σ₀ r := by
            dsimp only [f_abs]; simp [beq_false_of_ne hoid]
          rw [hfeq] at hB_nd_all ⊢
          by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
          · obtain ⟨backB, hbackB⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
            have hback_new : ρ₂.getBack B.absId = some (wrapBackExpandRefMutNested ctx'.edgeChildTys ownerId ℓ σ σ₀ r B
                (B.expandSymRefMutNested σ σ₀ r) backB) := by
              have hb2 := getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbackB
              have hce := hchild_eq_of_mem B hB
              have hce' : (B.expandSymRefMutNested σ σ₀ r).childOutSlotData Ω.edgeChildTysOf =
                  (B.expandSymRefMutNested σ σ₀ r).childOutSlotData ctx'.edgeChildTys := hce
              dsimp only [wrapA] at hb2
              simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hb2
              rwa [wrapBackExpandRefMutNested_congr_edge hce hce'] at hb2
            have hB₁ : B ∈ Ω₁.abs := by rw [hΩ₁]; exact hB
            have hnoR_B : ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId = σ →
                r ∉ p.regions ∧ (∀ r' τ₀', p.ty = .refMut r' τ₀' → r' ∉ p.regions) :=
              hnoOtherR B hB₁ hoid
            have href_B : ∀ τ' R', AbsProj.projLoans σ τ' R' ∈ B.projs → EqUpToRegions τ' (.refMut r τ₀) :=
              fun τ' R' hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.refMut r τ₀) hsymB_τ τ' R' hp
            exact OwnAbsEntryNested.expandSymRefMutNested_nonOwner hoid hne₀_σ hnoR_B href_B
              hS_σ hlv_eq hshr_eq hS_new hS_new_lv hS_new_shr (hS_other_abs B hB) (hno_pb_all B hB)
              hno_reg hB_nd_all hctx'.loanChildSlot_isChildOut (hL_old_abs B hB) hbackB hback_new
          · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
              Bool.eq_false_iff.mpr hany
            have hself : B.expandSymRefMutNested σ σ₀ r = B := by
              dsimp only [RegionAbs.expandSymRefMutNested]
              rw [absProj_expandSymRefMutNested_self_of_no_projLoans B.projs σ σ₀ r hany_f]
            rw [hself]
            have hback_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
              have hb := getBack_applyAbsBackWrap?_of_no_projLoans hwrap (fun C hC hCid => by
                have hCB : C = B := abs_eq_of_nodup_absId habs_nodup hC hB hCid
                subst C; exact hany_f)
              exact hb.trans (SemEnv.getBack_setVar _ _ _ _)
            refine (OwnAbsEntryNested.congr_env hback_eq).trans ?_
            refine (OwnAbsEntryNested.congr_loanMap (hL_old_abs B hB)).trans ?_
            refine OwnAbsEntryNested.congr_symCtx fun σ' hc => ?_
            simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
            obtain ⟨p, hp, hps⟩ := hc
            have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
            subst hps_id
            have hnp : p.isPending = Bool.false := by
              cases p with
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
              | _ => rfl
            have hne_σ : p.symId ≠ σ := fun he => by
              cases p with
              | projLoans s t r' =>
                simp only [AbsProj.symId] at he
                have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
              | projBorrows s t r' => exact hno_pb_all B hB t r' (he ▸ hp)
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
            exact hS_other_abs B hB p hp hnp hne_σ)) $$ Habs
  have hls_eq_states :
      (∀ ℓ', Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ') ∧
      (∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ') ∧
      (∀ ℓ', Ω'.containsLoanMut ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoanMut ℓ') ∧
      (∀ ℓ', Ω'.containsLoan ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoan ℓ') ∧
      (∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true)) ∧
      (∀ ℓ', (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true)) := by
    have henv_eq : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
      dsimp only [Ω', State.expandSymRefMutNestedProjs, State.get?]; rw [hΩ₁]
    have h_env_pred (p_v : Val → Bool) (hp_eq : ∀ _ : Unit, p_v v_r' = p_v v_r) :
        (∃ id' u', Ω'.get? id' = some u' ∧ p_v u' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ p_v u' = Bool.true) := by
      constructor
      · rintro ⟨id', u', hg', hc'⟩; rw [henv_eq] at hg'
        by_cases he : id' = id₀
        · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, by rwa [← hp_eq ()]⟩
        · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hc'⟩
      · rintro ⟨id', u', hg, hc⟩
        by_cases he : id' = id₀
        · subst he; rw [hget] at hg; cases hg
          exact ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hp_eq ()]⟩
        · exact ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
    have h_abs_same (p_a : RegionAbs → Bool)
        (hp_owner : p_a (f_abs A_owner) = p_a A_owner)
        (hp_other : ∀ B ∈ Ω.abs, B.absId ≠ ownerId → p_a (f_abs B) = p_a B) :
        (∃ B' ∈ Ω'.abs, p_a B' = Bool.true) ↔ (∃ B ∈ Ω.abs, p_a B = Bool.true) := by
      rw [habs_eq]; simp only [List.mem_map]; constructor
      · rintro ⟨B', ⟨B, hB, rfl⟩, hc'⟩
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B; rw [hp_owner] at hc'; exact ⟨A_owner, hA_mem, hc'⟩
        · rw [hp_other B hB hoid] at hc'; exact ⟨B, hB, hc'⟩
      · rintro ⟨B, hB, hc⟩
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B; exact ⟨f_abs A_owner, ⟨A_owner, hA_mem, rfl⟩, by rwa [hp_owner]⟩
        · exact ⟨f_abs B, ⟨B, hB, rfl⟩, by rwa [hp_other B hB hoid]⟩
    have h_env_ls : ∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
      h_env_pred (·.containsLoanShr ℓ') (fun _ => hv_r'_eqs.2.1 ℓ')
    have h_abs_ls : ∀ ℓ', (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
      h_abs_same (·.containsLoanShr ℓ') (by
        dsimp only [f_abs, RegionAbs.expandSymRefMutNested]; simp [hAid, RegionAbs.containsLoanShr, List.any_append, Val.containsLoanShr])
        (fun B _ hne => by dsimp only [f_abs, RegionAbs.expandSymRefMutNested]; simp [beq_false_of_ne hne, RegionAbs.containsLoanShr])
    have h_ls : ∀ ℓ', Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ' := fun ℓ' => by
      simp only [State.containsLoanShr, h_env_ls ℓ', h_abs_ls ℓ']
    have h_br : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp only [State.containsBorrowShrRes, h_env_pred (·.containsBorrowShrRes ℓ') (fun _ => hv_r'_eqs.1 ℓ'),
        h_abs_same (·.containsBorrowShrRes ℓ')
          (by dsimp only [f_abs, RegionAbs.expandSymRefMutNested]; simp [hAid, RegionAbs.containsBorrowShrRes, List.any_append, Val.containsBorrowShrRes])
          (fun B _ hne => by dsimp only [f_abs, RegionAbs.expandSymRefMutNested]; simp [beq_false_of_ne hne, RegionAbs.containsBorrowShrRes])]
    have h_lm : ∀ ℓ', Ω'.containsLoanMut ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoanMut ℓ' := fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he; simp only [_root_.true_or]
        refine iff_of_true (.inr ⟨f_abs A_owner, ?_, ?_⟩) trivial
        · rw [habs_eq]; exact List.mem_map_of_mem hA_mem
        · dsimp only [f_abs]; simp [hAid, RegionAbs.containsLoanMut, List.any_append, Val.containsLoanMut]
      · rw [iff_false_intro he, _root_.false_or]
        have he_env := h_env_pred (·.containsLoanMut ℓ') (fun _ => hv_r'_eqs.2.2.1 ℓ')
        have h_abs_lm := h_abs_same (·.containsLoanMut ℓ') (by
          have hmv : (Val.loanMut ℓ τ₀).containsLoanMut ℓ' = Bool.false := by simp [Val.containsLoanMut]; exact he
          dsimp only [f_abs, RegionAbs.expandSymRefMutNested]; simp [hAid, RegionAbs.containsLoanMut, List.any_append, hmv])
          (fun B _ hne => by dsimp only [f_abs, RegionAbs.expandSymRefMutNested]; simp [beq_false_of_ne hne, RegionAbs.containsLoanMut])
        simp only [State.containsLoanMut, he_env, h_abs_lm]
    have h_ln : ∀ ℓ', Ω'.containsLoan ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoan ℓ' := fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he; simp only [_root_.true_or]
        refine iff_of_true (.inr ⟨f_abs A_owner, ?_, ?_⟩) trivial
        · rw [habs_eq]; exact List.mem_map_of_mem hA_mem
        · dsimp only [f_abs]; simp [hAid, RegionAbs.containsLoan, RegionAbs.containsValsLoan, List.any_append, Val.containsLoan]
      · rw [iff_false_intro he, _root_.false_or]
        have he_env := h_env_pred (·.containsLoan ℓ') (fun _ => hv_r'_eqs.2.2.2 ℓ' he)
        have hp_congr : ∀ B : RegionAbs,
            (B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).any (·.containsLoan ℓ') = B.projs.any (·.containsLoan ℓ') := by
          intro B; induction B.projs with
          | nil => rfl
          | cons p ps ih => simp only [List.flatMap_cons, List.any_append, List.any_cons, ih, absProj_expandSymRefMutNested_containsLoan]
        have h_abs_ln := h_abs_same (·.containsLoan ℓ') (by
          have hlnv : (Val.loanMut ℓ τ₀).containsLoan ℓ' = Bool.false := by simp [Val.containsLoan]; exact he
          dsimp only [f_abs, RegionAbs.expandSymRefMutNested]
          simp only [hAid, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoan,
            RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, List.any_append, List.any_cons, List.any_nil,
            hlnv, Bool.or_false, hp_congr A_owner])
          (fun B _ hne => by
            dsimp only [f_abs]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
              RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
              RegionAbs.expandSymRefMutNested, hp_congr B])
        simp only [State.containsLoan, he_env, h_abs_ln]
    exact ⟨h_ls, h_br, h_lm, h_ln, h_env_ls, h_abs_ls⟩
  have huniq₁ : Ω₁.UniqueLoanShr := fun ℓ' => by
    have h := hwf'.uniqueLoanShr ℓ'
    have habs : absSumCnt (Val.countLoanShr ℓ') Ω'.abs = absSumCnt (Val.countLoanShr ℓ') Ω₁.abs := by
      dsimp only [Ω', State.expandSymRefMutNestedProjs, absSumCnt]
      have hm_eq : (Ω₁.abs.map fun A => listSumCnt (Val.countLoanShr ℓ')
          (if A.absId == ownerId then { A with vals := A.vals ++ [Val.loanMut ℓ τ₀], projs := A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
           else { A with projs := A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }).vals) =
          Ω₁.abs.map fun A => listSumCnt (Val.countLoanShr ℓ') A.vals := by
        refine List.map_congr_left fun B _ => ?_
        split
        · simp [listSumCnt, Val.countLoanShr]
        · rfl
      simpa [List.map_map, Function.comp_def] using congrArg List.sum hm_eq
    rcases h with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [← habs]; exact h3, by rw [← habs]; exact h4⟩
  have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.refMut r τ₀)) ∧ w₀.update vh_w w_new = some w₁) := by
    intro ℓ' w₀ hfw
    dsimp only [Ω']
    rw [State.findSharedLoanVal?_expandSymRefMutNestedProjs]
    exact State.findSharedLoanVal?_update_of_countZero'
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
  have hval' : ∀ ℓ' v_shr, Ω'.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L' S ρ₂.vars v_shr u_pl hv_s S_sym' := by
    intro ℓ' v_shr hf'
    have hf₁ : Ω₁.findSharedLoanVal? ℓ' = some v_shr := by
      rwa [← State.findSharedLoanVal?_expandSymRefMutNestedProjs Ω₁ ownerId ℓ σ σ₀ r τ₀ ℓ']
    have hc_Ω : Ω.containsLoanShr ℓ' := (hls_eq_states.1 ℓ').mp
      (State.containsLoanShr_of_findSharedLoanVal?_self' hwf'.uniqueLoanShr hf')
    obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') hc_Ω
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero'
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
    rw [hf₁] at hfw'; cases hfw'
    obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
    have hL'_w : ∀ ℓ'', w.containsLoan ℓ'' = Bool.true → L ℓ'' = L' ℓ'' := fun ℓ'' hc => by
      have hne_ℓ : ℓ'' ≠ ℓ := fun he => by
        subst he; exact hfreshLoan (containsLoan_of_findSharedLoanVal? hfw (.inr hc))
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
    have hS_w : ∀ σ', w.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc =>
      hS_old_all σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)
    have hvm' : ValMatchesLLBCShr L' S ρ₂.vars w u_pl hv_s S_sym' :=
      ValMatchesLLBCShr.congr_symCtx (fun σ' hc => (hS_w σ' (valContainsSym_of_valContainsSymB hc)).symm)
        (ValMatchesLLBCShr.congr_loanMap hL'_w
        (ValMatchesLLBCShr.congr_env
          (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm)
          hvm))
    rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
    · exact ⟨u_pl, hv_s, hSℓ, hnls_w, hvm'⟩
    · refine ⟨u_pl, hv_s, hSℓ, hnls_w, ?_⟩
      have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some hv :=
        (hρ_old_sym σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem))).trans hρ_σ
      have hS_σ_sh : S_sym σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig) := by
        obtain ⟨_, _, hvm_u⟩ := valMatchesLLBCShr_lookup' hlk_w hvm
        dsimp only [ValMatchesLLBCShr] at hvm_u
        rcases hvm_u with ⟨shr', _, hS', _, _, _⟩
        rw [hS_σ] at hS'; cases hS'; dsimp only [SymReal.lv, SymReal.shrOrig] at hlv_eq hshr_eq
        subst hlv_eq; subst hshr_eq; exact hS_σ
      exact ValMatchesLLBCShr.update_at_hole (fun {u_llbc_u hu_u} hvm_u => by
        have h_hu : hu_u = hv := by
          obtain ⟨_, hρ_u, _, _, _, _⟩ := hvm_u
          rw [hρ_σ'] at hρ_u; cases hρ_u; rfl
        subst h_hu
        have h_inShr : h.insideSharedValue = Bool.true := by
          cases h_inShr : h.insideSharedValue with
          | false =>
            exact False.elim (by
              have hown_eq := hsh_f h_inShr
              rw [hown_eq.2] at hS_σ
              rw [hS_σ] at hS_σ_sh
              cases hS_σ_sh)
          | true => rfl
        have hown_f : isOwn = Bool.false := (hsh_t h_inShr).1
        have hS_sh : S_sym' σ₀ = some (.shared v_in shrOrig) := by simpa [hown_f] using hS_new
        have hS_σ_sh' : S_sym' σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig) :=
          (hS_old_all σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem))).trans hS_σ_sh
        exact ValMatchesLLBCShr.expandSymRefMutNested (L' := L') (S_sym' := S_sym') hbor hS_σ_sh' (by simp [L'])
          (by simpa [SemEnv.getVar] using hρ₀_get) hS_sh hvm_u) hlk_w hup_w hvm'
  have hw_eval : EvalValData Ω' ρ₂.vars w_new (some hv) :=
    .borrowMut ℓ (by
      have hlk : ρ₂.vars.lookup? (.sym σ₀) = some hv := by simpa [SemEnv.getVar] using hρ₀_get
      rw [← hlk]; exact .symB σ₀ τ₀)
  have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
    ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ
      (fun σ' hnf => hρ_old_sym σ' hnf) hw_eval hfind_rel
  have hpool_eq : shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      shrTokBag γt L' S f_pool ls_pool :=
    shrTokBag_congr_loanMap fun ℓ' _ hs => by
      have hne_ℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        obtain ⟨q_p, hfp⟩ := Option.isSome_iff_exists.mp hs
        have hSℓ' := hS ℓ' (by
          cases hx : ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsOut) ℓ') with
          | none => dsimp only [FracMap.add] at hx ⊢; rw [hfp, hx]; rfl
          | some _ => dsimp only [FracMap.add] at hx ⊢; rw [hfp, hx]; rfl)
        obtain ⟨⟨u_pl, hv_s⟩, hS_eq⟩ := Option.isSome_iff_exists.mp hSℓ'
        by_cases hqt_ℓ : qTargets ℓ' = none
        · obtain ⟨w, hfw, _⟩ := hagree ℓ' u_pl hv_s hqt_ℓ hS_eq
          exact hfreshLoan (State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal?_self' hwf.uniqueLoanShr hfw))
        · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hqt_ℓ)
          exact hfreshLoan ((State.containsLoan_iff_five Ω ℓ').mpr (.inr (.inl (hqt ℓ' q' hq').1)))
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
  ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool ls_pool $$ [Hpool]
  · iapply hpool_eq $$ Hpool
  iapply LLBC.Iris.LUpd_intro
  iexists ρ₂, ctx'
  isplitl []; · ipureintro; exact ⟨hwf', hctx'⟩
  isplitl [Henv' Habs' Hpool' Hsb']
  · dsimp only [OwnStateNestedBaseFrameAt, OwnStateNested]
    iexists L', S, S_sym', uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      exact ExtSymCtxPin.of_expandSymRefMutNested hExt hfresh₀ hupd hS_old_all
    iexists edges
    isplitl []
    · ipureintro
      have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
        rw [habs_eq, List.map_map]
        exact List.map_congr_left fun B _ => hf_abs_id B
      have hfold_abs : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
        foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl
      have hfold_env : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv ∧
          foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
        have henv_eq : Ω'.env = (Ω.set id₀ v_r').env := by
          dsimp only [Ω', State.expandSymRefMutNestedProjs]; rw [hΩ₁]
        rw [henv_eq]
        have hfe : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        constructor
        · dsimp only [State.set]
          have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
          rw [hfe] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
        · dsimp only [State.set]
          have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
          rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
      have habs_nodup' : (Ω'.abs.map RegionAbs.absId).Nodup := by rw [hmap_ids]; exact habs_nodup
      have hsb_nd' : (stateValSymBs Ω').Nodup := by
        refine hsb_perm'.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, hsb_nd.erase σ⟩)
        intro hm; exact hfresh₀ (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hm))
      have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true := fun σ' hm' => by
        have hm1 := hsb_perm'.mem_iff.mp hm'
        rcases List.mem_cons.mp hm1 with rfl | hm_er
        · simp [hS_new]
        · have hm_Ω := List.mem_of_mem_erase hm_er
          rw [hS_old_all σ' (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hm_Ω))]
          exact hsb_dom σ' hm_Ω
      have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, p.isPending = Bool.false →
          ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
        intro B' hB' p hp hnp
        rw [habs_eq, List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
        have hp_exp : p ∈ B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
          dsimp only [f_abs] at hp; split at hp <;> exact hp
        obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp_exp
        cases q with
        | projBorrows s' t' R' =>
          simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hpq; subst hpq
          obtain ⟨sr, hsr, hsp⟩ := hproj_dom B hB (.projBorrows s' t' R') hq hnp
          have hne_σ₀ : s' ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B, hB, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨.projBorrows s' t' R', hq, by simp [AbsProj.containsSym, he]⟩⟩)
          dsimp only [S_sym', AbsProj.symId] at hsr ⊢
          exact ⟨sr, by rw [SymCtx.put_ne _ hne_σ₀ _, hsr], hsp⟩
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hpq; subst hpq
          cases hnp
        | projLoans s t R' =>
          cases t with
          | refMut r' τ₀' =>
            dsimp only [AbsProj.expandSymRefMutNested] at hpq
            split at hpq
            · rename_i he_s; have he_s' : s = σ := beq_iff_eq.mp he_s; rw [he_s'] at hq
              split at hpq
              · cases hpq
              · split at hpq
                · simp only [List.mem_singleton] at hpq; subst hpq
                  refine ⟨_, hS_new, fun hns => ?_⟩
                  rw [hS_new_lv]
                  have heq_t := hwf.projWF.projLoansEqUpToRegions B hB σ (.refMut r τ₀) hsymB_τ (.refMut r' τ₀') R' hq
                  cases heq_t with | @refMut _ _ _ _ heq₀ =>
                  have hns₀ : τ₀.hasShrBorrows = Bool.false := by
                    rw [← hasShrBorrows_eq_of_eqUpToRegions heq₀]; exact hns
                  dsimp only [AbsProj.ty]
                  rw [shrSpineOK_eq_of_eqUpToRegions heq₀ v_in]
                  exact hsp₀ hns₀
                · cases hpq
            · simp only [List.mem_singleton] at hpq; subst hpq
              obtain ⟨sr, hsr, hsp⟩ := hproj_dom B hB (.projLoans s (.refMut r' τ₀') R') hq hnp
              have hne_σ₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B, hB, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨.projLoans s (.refMut r' τ₀') R', hq, by simp [AbsProj.containsSym, he]⟩⟩)
              dsimp only [S_sym', AbsProj.symId] at hsr ⊢
              exact ⟨sr, by rw [SymCtx.put_ne _ hne_σ₀ _, hsr], hsp⟩
          | _ =>
            simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hpq; subst hpq
            obtain ⟨sr, hsr, hsp⟩ := hproj_dom B hB (.projLoans s _ R') hq hnp
            have hne_σ₀ : s ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B, hB, by
              simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨.projLoans s _ R', hq, by simp [AbsProj.containsSym, he]⟩⟩)
            dsimp only [S_sym', AbsProj.symId] at hsr ⊢
            exact ⟨sr, by rw [SymCtx.put_ne _ hne_σ₀ _, hsr], hsp⟩
      have hedges' : HandoffEdgesWF Ω' edges := hedges.of_map fun B hB => by
        rw [habs_eq]; exact ⟨f_abs B, List.mem_map_of_mem hB, hf_abs_id B, hf_abs_waits B⟩
      have hdag' : ∀ P ∈ Ω'.abs,
          (ctx'.consumers P.absId).Nodup ∧
          (∀ cid, cid ∈ ctx'.consumers P.absId ↔ ∃ C ∈ Ω'.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
          (∀ cid, ctx'.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
          ctx'.consumers P.absId = P.consumers := by
        rw [habs_eq]
        exact dag_preserved_of_map' f_abs hf_abs_id hf_abs_waits hf_abs_edge hdag
      exact ⟨⟨habs_nodup', hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
        fun ℓ' hc' => hpool_res ℓ' ((hls_eq_states.1 ℓ').mp hc'),
        fun ℓ' h_ex => by
          rw [hfold_env.1, hfold_env.2, hfold_abs]
          exact hshr_env ℓ' ((hls_eq_states.2.2.2.2.1 ℓ').mp h_ex),
        fun ℓ' B' hB' hcl' => by
          rw [hfold_env.1, hfold_abs]
          rw [habs_eq, List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
          have hcl_B : B.containsLoanShr ℓ' = Bool.true := by
            dsimp only [f_abs, RegionAbs.containsLoanShr, RegionAbs.expandSymRefMutNested] at hcl' ⊢
            split at hcl'
            · simpa [List.any_append, Val.containsLoanShr] using hcl'
            · exact hcl'
          rw [hf_abs_id B]; exact hshr_abs ℓ' B hB hcl_B,
        fun ℓ' q' hqf =>
          ⟨(hls_eq_states.2.1 ℓ').mpr (hqt ℓ' q' hqf).1,
           fun hc => (hqt ℓ' q' hqf).2.1 ((hls_eq_states.1 ℓ').mp hc),
           by rw [hfold_env.1, hfold_abs]; exact (hqt ℓ' q' hqf).2.2⟩,
        fun ℓ' hs => by rw [hfold_env.1, hfold_abs] at hs; exact hS ℓ' hs,
        hval', hagree',
        fun ℓ' ℓ_pl' hLe => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ (hL_ext ℓ' ℓ_pl' hLe).1)
          refine ⟨(hls_eq_states.2.2.2.1 ℓ').mpr (.inr (hL_ext ℓ' ℓ_pl' hLe).1),
            fun hc => (hL_ext ℓ' ℓ_pl' hLe).2.1 ((hls_eq_states.1 ℓ').mp hc),
            fun hc => (hls_eq_states.2.2.1 ℓ').mp hc |>.elim
              (fun he => hne_ℓ he) (hL_ext ℓ' ℓ_pl' hLe).2.2.1,
            by dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; exact (hL_ext ℓ' ℓ_pl' hLe).2.2.2⟩,
        hS_ext, hdag'⟩, hedges'⟩
    · dsimp only [Ω', State.expandSymRefMutNestedProjs]
      iframe Henv' Habs' Hpool' Hsb'
  · iexact Hwp

end ExpandSymRefMutNestedSound
end LeanDev.LLBCSharp.IrisWP
