import LeanDev.LLBCSharp.IrisWP.StmtSoundNested
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagContract
import LeanDev.LLBCSharp.StateWF.DagWF
import LeanDev.LLBCSharp.IrisWP.OwnStateNestedShrSpine
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedPairInner

/-!
# Stage 2b General-DAG Call-Site Extraction (`StmtSoundDag`)

Standalone, depth-unbounded companion module to `StmtSoundDagContract` and `StmtSoundNested`
for general DAG call argument extraction (`InstSigDag` / `SymEvalStmtITree.callSymbolicDag`):

1. **`ownValFrac_wellTypedArgDag_extract` & `projInputDag_inner_mutProj_match_gen`**: extracts
   `WellTypedArgLLBCFacts`, `TyMatchesLLBCDag`, `llbcShrLeavesDag`, `OwnValFrac`, and arbitrary-depth
   inner mutable-borrow `ProjInputDag` (`allowAny = Bool.true`) slots via `TyFlattenTargetMatchDagList`.
2. **`projInputDag_mutProj_match`, `projInputDag_borrowsOut_match`, & `projInputDag_pendingLoans_match`**:
   matches `ProjInputDag Ω r Bool.false` against `llbcDagParamMutSlotsAt` (split into
   `llbcDagParamMutSlotsConcrete` for `ps_nest` and `llbcMutProjSlotsAt ++ llbcDagParamMutSlotsSym`
   for `projs_in`), `llbcBorrowsOutAtNested`, and `llbcDagPendingLoansAt`.
3. **`callArgsDag_extract`**: lifts argument extraction across parameter lists `WellTypedArgsDag`,
   producing `TyMatchesLLBCDag`, `ShrTokMatch`, `shrTokBag` accounting, `llbcBorrowsOutListAtNested`,
   `llbcDagPendingLoansListAt`, `absMutBorrowOutputsNested`, `absProjMutOutputs`, and
   `absProjShrOutputs`. (`RetOutBundleDag`, `projOutputDag_install`, and the edge-matching bridge
   live in `StmtSoundDagOut.lean`.)
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `WellTypedArgDag`, `ProjInputDag`, & `callArgsDag_extract` -/

section DagCallArgs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Level-indexed helper unifying `Ty.noDeepAdtShr` (`0`), `Ty.noDeepAdtShrInRefMut` (`1`),
    and `Ty.noAdtShrRegion` (`≥ 2`). -/
def noDeepAdtShrAt : Nat → Ty → Bool
  | 0, τ => τ.noDeepAdtShr
  | 1, τ => τ.noDeepAdtShrInRefMut
  | _ + 2, τ => τ.noAdtShrRegion

private theorem noDeepAdtShrAt_refMut (lvl : Nat) (ρ : RegionVar) (τ : Ty) :
    noDeepAdtShrAt lvl (.refMut ρ τ) = noDeepAdtShrAt (lvl + 1) τ := by
  cases lvl with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ _ => rfl

private theorem noDeepAdtShrAt_pair (lvl : Nat) (τ₀ τ₁ : Ty) :
    noDeepAdtShrAt lvl (.pair τ₀ τ₁) = (noDeepAdtShrAt lvl τ₀ && noDeepAdtShrAt lvl τ₁) := by
  cases lvl with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ _ => rfl

private theorem noDeepAdtShrAt_sum (lvl : Nat) (τ₀ τ₁ : Ty) :
    noDeepAdtShrAt lvl (.sum τ₀ τ₁) = (noDeepAdtShrAt lvl τ₀ && noDeepAdtShrAt lvl τ₁) := by
  cases lvl with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ _ => rfl

private theorem adtShrBackIdxs_eq_nil_of_all_isSome (R : List RegionVar) {s : LLBC.AdtSpec}
    (hall : s.regionBackModels.all Option.isSome = Bool.true) :
    adtShrBackIdxs R s = [] := by
  rw [adtShrBackIdxs, List.filter_eq_nil_iff]
  intro idx _
  simp only [List.all_eq_true] at hall
  cases h1 : s.regionArgs[idx]? <;> cases h2 : s.regionBackModels[idx]?
  · simp
  · simp
  · simp
  · rename_i ρ om
    cases om with
    | some _ => simp
    | none =>
      have hm : none ∈ s.regionBackModels := List.mem_of_getElem? h2
      exact absurd (hall none hm) (by decide)

private theorem concreteProjShr_adt_emp_of_noAdtShr {γt : LLBC.ThreadId} {r : RegionVar}
    {s : LLBC.AdtSpec} {v_llbc : LLBC.Val} {hv : DataVal}
    (hall : s.regionBackModels.all Option.isSome = Bool.true)
    (htm : TyMatchesLLBCDag (.adt s) v_llbc hv) :
    (emp : IProp GF) ⊢ concreteProjShr (GF := GF) γt r (adtShrSlotsAt r (.adt s) v_llbc) := by
  dsimp only [adtShrSlotsAt]
  split
  · cases htm with
    | plain _ hp =>
      cases hp with
      | adt _ _ =>
        dsimp only [concreteProjShr]
        rw [ProjResShr, ProjResShrCore, adtShrBackIdxs_eq_nil_of_all_isSome [r] hall]
        simp only [Bool.not_true, Bool.false_or, List.isEmpty_nil, ↓reduceIte]
        iintro H; isplitl [H]; · iexact H
        · ipureintro; trivial
    | adt _ _ _ _ =>
      dsimp only [concreteProjShr]
      rw [ProjResShr, ProjResShrCore, adtShrBackIdxs_eq_nil_of_all_isSome [r] hall]
      simp only [Bool.not_true, Bool.false_or, List.isEmpty_nil, ↓reduceIte]
      iintro H; isplitl [H]; · iexact H
      · ipureintro; trivial
  · dsimp only [concreteProjShr]; iintro _; ipureintro; trivial

private theorem projResShr_of_noAdtShrRegion {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      TyMatchesLLBCDag τ v_llbc hv → τ.nestedMutShapeOk = Bool.true →
      Ty.noAdtShrRegion τ = Bool.true →
      ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv) →
      rawShrTokBag (GF := GF) γt (shrTokAt r xs) ⊢
        ProjResShr (GF := GF) γt [r] (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) τ v_llbc := by
  intro τ v_llbc hv xs htm hshape hnoAdt hsm
  have hiff := projResShr_iff_rawShrTokBag_concreteProjShr_of_nestedMutShapeOk
    (GF := GF) (γt := γt) (r := r) htm hshape hsm
  have hcp : (emp : IProp GF) ⊢ concreteProjShr (GF := GF) γt r (adtShrSlotsAt r τ v_llbc) := by
    clear hiff hsm
    induction htm with
    | plain hnb hp =>
      have heq : ∀ {τ₀ : Ty} {v₀ : LLBC.Val} {hv₀ : DataVal},
          τ₀.hasBorrows = Bool.false → OwnPlainValTy τ₀ v₀ hv₀ → Ty.noAdtShrRegion τ₀ = Bool.true →
          (emp : IProp GF) ⊢ concreteProjShr (GF := GF) γt r (adtShrSlotsAt r τ₀ v₀) := by
        intro τ₀ v₀ hv₀ hnb' hp' hno'
        induction hp' with
        | bool | int | unit | rawPtr | unsafeCell =>
          dsimp only [adtShrSlotsAt, concreteProjShr]; iintro _; ipureintro; trivial
        | @adt s₀ mv₀ ownAux₀ vs₀ hmv₀ hlen₀ =>
          exact concreteProjShr_adt_emp_of_noAdtShr hno' (.plain hnb' (.adt hmv₀ hlen₀))
        | pair _ _ ih₀ ih₁ =>
          simp only [Ty.hasBorrows, Ty.noAdtShrRegion, Bool.or_eq_false_iff, Bool.and_eq_true] at hnb' hno'
          dsimp only [adtShrSlotsAt]
          exact BI.emp_sep.mpr.trans (BI.sep_mono (ih₀ hnb'.1 hno'.1) (ih₁ hnb'.2 hno'.2)) |>.trans
            (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr
        | left _ _ ih =>
          simp only [Ty.hasBorrows, Ty.noAdtShrRegion, Bool.or_eq_false_iff, Bool.and_eq_true] at hnb' hno'
          exact ih hnb'.1 hno'.1
        | right _ _ ih =>
          simp only [Ty.hasBorrows, Ty.noAdtShrRegion, Bool.or_eq_false_iff, Bool.and_eq_true] at hnb' hno'
          exact ih hnb'.2 hno'.2
      exact heq hnb hp hnoAdt
    | pair _ _ ih₀ ih₁ =>
      simp only [Ty.nestedMutShapeOk, Ty.noAdtShrRegion, Bool.and_eq_true] at hshape hnoAdt
      dsimp only [adtShrSlotsAt]
      exact BI.emp_sep.mpr.trans (BI.sep_mono (ih₀ hshape.1 hnoAdt.1) (ih₁ hshape.2 hnoAdt.2)) |>.trans
        (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr
    | left _ _ ih =>
      simp only [Ty.nestedMutShapeOk, Ty.noAdtShrRegion, Bool.and_eq_true] at hshape hnoAdt
      exact ih hshape.1 hnoAdt.1
    | right _ _ ih =>
      simp only [Ty.nestedMutShapeOk, Ty.noAdtShrRegion, Bool.and_eq_true] at hshape hnoAdt
      exact ih hshape.2 hnoAdt.2
    | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
      exact concreteProjShr_adt_emp_of_noAdtShr hnoAdt (.adt hbor heq hmv hlen)
    | «mut» | mutProj | shr | shrProj =>
      dsimp only [adtShrSlotsAt, concreteProjShr]; iintro _; ipureintro; trivial
  iintro Hraw
  iapply hiff.mpr
  isplitl [Hraw]; · iexact Hraw
  · iapply hcp; ipureintro; trivial

/-- Depth-unbounded `valHasShrAtDag` for `WellTypedArgDag` / `ProjInputDag`. -/
def valHasShrAtDag (Ω : State) (r : RegionVar) (ℓ : Loan) : Val → Ty → Bool
  | v, .pair τ₀ τ₁ =>
    match v with
    | .pair v₀ v₁ => valHasShrAtDag Ω r ℓ v₀ τ₀ || valHasShrAtDag Ω r ℓ v₁ τ₁
    | _ => Bool.false
  | v, .sum τ₀ τ₁ =>
    match v with
    | .left v₀ _ => valHasShrAtDag Ω r ℓ v₀ τ₀
    | .right v₁ _ => valHasShrAtDag Ω r ℓ v₁ τ₁
    | _ => Bool.false
  | v, .ref ρ' τ_in =>
    match v with
    | .borrowShr ℓ' _ =>
      ((r == ρ') && (ℓ == ℓ')) ||
      (if τ_in.hasBorrows && τ_in.canUnfoldShared then
        match Ω.findSharedLoanVal? ℓ' with
        | some v_shr => valHasShrAtDag Ω r ℓ v_shr τ_in
        | none => Bool.false
      else Bool.false)
    | _ => Bool.false
  | v, .refMut ρ' τ_in =>
    match v with
    | .borrowMut _ v_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk then
        valHasShrAtDag Ω r ℓ v_in τ_in
      else Bool.false
    | _ => Bool.false
  | _, _ => Bool.false

private theorem valHasShrAtDag_eq_false_of_containsRegion_false {Ω : State} {r : RegionVar} {ℓ : Loan} :
    ∀ {v : Val} {τ : Ty}, τ.containsRegion r = Bool.false → valHasShrAtDag Ω r ℓ v τ = Bool.false := by
  intro v τ hno
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    cases v with | pair v₀ v₁ => simp [valHasShrAtDag, ih₀ hno.1, ih₁ hno.2] | _ => rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    cases v with
    | left v₀ _ => simp [valHasShrAtDag, ih₀ hno.1]
    | right v₁ _ => simp [valHasShrAtDag, ih₁ hno.2]
    | _ => rfl
  | ref ρ' τ_in ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    have hne : (r == ρ') = Bool.false := beq_false_of_ne (fun h => by subst h; simp at hno)
    cases v with
    | borrowShr ℓ' _ =>
      dsimp only [valHasShrAtDag]; rw [hne]; simp only [Bool.false_and, Bool.false_or]
      split
      · cases Ω.findSharedLoanVal? ℓ' <;> simp [ih hno.2]
      · rfl
    | _ => rfl
  | refMut ρ' τ_in ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    cases v with
    | borrowMut _ v_in => dsimp only [valHasShrAtDag]; split <;> simp [ih hno.2]
    | _ => rfl
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => cases v <;> rfl

private theorem valHasShrAtDag_eq_false_of_hasBorrows_false {Ω : State} {r : RegionVar} {ℓ : Loan} :
    ∀ {v : Val} {τ : Ty}, τ.hasBorrows = Bool.false → valHasShrAtDag Ω r ℓ v τ = Bool.false := by
  intro v τ hnb
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v with | pair v₀ v₁ => simp [valHasShrAtDag, ih₀ hnb.1, ih₁ hnb.2] | _ => rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v with
    | left v₀ _ => simp [valHasShrAtDag, ih₀ hnb.1]
    | right v₁ _ => simp [valHasShrAtDag, ih₁ hnb.2]
    | _ => rfl
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => cases v <;> rfl

private theorem valHasShrAtDag_eq_of_flatMut {Ω : State} {r : RegionVar} {ℓ : Loan} :
    ∀ {v : Val} {τ : Ty}, τ.flatMut = Bool.true →
      valHasShrAtDag Ω r ℓ v τ = valHasShrAt Ω r ℓ v τ := by
  intro v τ hf
  induction τ generalizing v with
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    cases v with
    | pair v₀ v₁ => simp [valHasShrAtDag, valHasShrAt, ih₀ hf.1, ih₁ hf.2]
    | _ => rfl
  | sum _ _ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    cases v with
    | left v₀ _ => simp [valHasShrAtDag, valHasShrAt, ih₀ hf.1]
    | right v₁ _ => simp [valHasShrAtDag, valHasShrAt, ih₁ hf.2]
    | _ => rfl
  | ref _ τ_in ih =>
    dsimp only [Ty.flatMut] at hf
    cases v with
    | borrowShr ℓ' _ =>
      dsimp only [valHasShrAtDag, valHasShrAt]
      split
      · cases Ω.findSharedLoanVal? ℓ' <;> simp [ih hf]
      · rfl
    | _ => rfl
  | refMut _ τ_in =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    cases v with
    | borrowMut _ _ => simp [valHasShrAtDag, valHasShrAt, hf]
    | _ => rfl
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => cases v <;> rfl

private theorem projInputDag_any_containsBorrowShrRes_eq_valHasShrAtDag {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      ∀ ℓ, (dir ++ nest).any (Val.containsBorrowShrRes ℓ) = valHasShrAtDag Ω r ℓ v τ := by
  intro allowAny v τ dir nest projs pipe hpi ℓ
  induction hpi with
  | ignore hno => simp [valHasShrAtDag_eq_false_of_containsRegion_false hno]
  | @pair _ v₀ v₁ τ₀ τ₁ d₀ d₁ n₀ n₁ _ _ _ _ _ _ ih₀ ih₁ =>
    have happ : ((d₀ ++ d₁) ++ (n₀ ++ n₁)).any (Val.containsBorrowShrRes ℓ) =
        ((d₀ ++ n₀).any (Val.containsBorrowShrRes ℓ) || (d₁ ++ n₁).any (Val.containsBorrowShrRes ℓ)) := by
      simp only [List.any_append, Bool.or_assoc]
      congr 1; rw [← Bool.or_assoc, Bool.or_comm (d₁.any _), Bool.or_assoc]
    rw [happ, ih₀, ih₁]; rfl
  | sumLeft _ _ _ ih => exact ih
  | sumRight _ _ _ ih => exact ih
  | shared hnb => simp [valHasShrAtDag, hnb, Val.containsBorrowShrRes]
  | @sharedOpaque _ _ ρ_b _ τ_in _ _ hbor _ hnoTop =>
    dsimp only [valHasShrAtDag]
    have hcu : τ_in.canUnfoldShared = Bool.false := by
      cases h : τ_in.canUnfoldShared
      · rfl
      · rw [Ty.canUnfoldShared_hasBorrows_eq_hasTopRef h, hnoTop] at hbor; cases hbor
    simp only [hbor, hcu, Bool.false_eq_true, Bool.and_false, ↓reduceIte, Bool.or_false]
    by_cases hr : r == ρ_b
    · simp [hr, Val.containsBorrowShrRes]
    · simp [hr]
  | @sharedNested _ ℓ' ρ_b τ_b τ_in v_shr dir_in nest_in _ _ hbor hunf _ hfind _ ih =>
    dsimp only [valHasShrAtDag]; simp only [hbor, hunf, Bool.and_self, ↓reduceIte, hfind]
    rw [List.append_assoc, List.any_append, ih]
    by_cases hr : r == ρ_b
    · simp [hr, Val.containsBorrowShrRes]
    · simp [hr]
  | @«mut» allowAny' _ _ _ _ =>
    by_cases ha : allowAny' = Bool.true <;> simp [ha, valHasShrAtDag, Val.containsBorrowShrRes]
  | @mutNested allowAny' _ v_in ρ' τ_in _ _ _ _ hbor hshape _ _ ih =>
    dsimp only [valHasShrAtDag]
    by_cases hr : r == ρ'
    · have hne : (ρ' != r) = Bool.false := by
        have : ρ' = r := (beq_iff_eq.mp hr).symm; subst this; simp
      by_cases ha : allowAny' = Bool.true <;> simp [hr, ha, hne, Val.containsBorrowShrRes]
    · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => hr (beq_iff_eq.mpr h.symm)
      simp only [hr, hne, hbor, hshape, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
      exact ih
  | @symProj _ _ _ τ_s _ _ _ _ _ =>
    simp only [List.append_nil, List.any_nil]; cases τ_s <;> rfl
  | @symProjInner _ _ τ_s _ _ _ _ =>
    simp only [List.append_nil, List.any_nil]; cases τ_s <;> rfl

private theorem noNestedMutInSumDag_of_hasMutBorrows_false :
    ∀ {τ : Ty}, τ.hasMutBorrows = Bool.false → τ.hasNestedMutDag = Bool.false →
      τ.noNestedMutInSumDag = Bool.true := by
  intro τ hm hn
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | unsafeCell _ => simp [Ty.noNestedMutInSumDag]; exact hn
  | ref _ _ => simp [Ty.noNestedMutInSumDag]; exact hn
  | refMut _ _ => simp [Ty.hasMutBorrows] at hm
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hn
    simp [Ty.noNestedMutInSumDag, ih₀ hm.1 hn.1, ih₁ hm.2 hn.2]
  | sum _ _ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hn
    simp [Ty.noNestedMutInSumDag, hm.1, hm.2, hn.1, hn.2]

private theorem hasNestedMutDag_false_of_hasBorrows_false :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.hasNestedMutDag = Bool.false := by
  intro τ hnb
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | unsafeCell _ =>
    dsimp only [Ty.hasBorrows] at hnb
    dsimp only [Ty.hasNestedMutDag]
    exact ‹Ty.hasBorrows _ = Bool.false → _› hnb
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [Ty.hasNestedMutDag, ih₀ hnb.1, ih₁ hnb.2]

private theorem hasMutBorrows_false_of_canUnfoldShared_dag :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasMutBorrows = Bool.false := by
  intro τ hc
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    simp [Ty.hasMutBorrows, ih₀ hc.1, ih₁ hc.2]
  | ref _ _ ih => exact ih hc
  | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ =>
    simp [Ty.canUnfoldShared] at hc

private theorem hasNestedMutDag_false_of_canUnfoldShared_dag :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasNestedMutDag = Bool.false := by
  intro τ hc
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    simp [Ty.hasNestedMutDag, ih₀ hc.1, ih₁ hc.2]
  | ref _ _ ih => exact ih hc
  | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ =>
    simp [Ty.canUnfoldShared] at hc

private theorem llbcDagAdtShrSlotsAt_eq_nil_of_noNestedMutDag {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasNestedMutDag = Bool.false →
      llbcDagAdtShrSlotsAt r τ v = [] := by
  intro τ v hn
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hn
    cases v with
    | pair v₀ v₁ => simp [llbcDagAdtShrSlotsAt, ih₀ hn.1, ih₁ hn.2]
    | _ => rfl
  | refMut _ τ_in =>
    simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    cases v with
    | borrowMut _ _ => rcases hn.1 with h1 | h1 <;> simp [llbcDagAdtShrSlotsAt, h1]
    | _ => rfl
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ => rfl

private theorem projInputDag_projs_eq_nil_of_containsRegion_false {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.containsRegion r = Bool.false →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      projs = [] ∧ dir = [] ∧ nest = [] ∧ pipe = [] := by
  intro allowAny v τ dir nest projs pipe hno hpi
  induction hpi with
  | ignore _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    obtain ⟨p0, d0, n0, pi0⟩ := ih₀ hno.1
    obtain ⟨p1, d1, n1, pi1⟩ := ih₁ hno.2
    simp [p0, p1, d0, d1, n0, n1, pi0, pi1]
  | sumLeft _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih hno.1
  | sumRight _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih hno.2
  | shared _ => simp [Ty.containsRegion] at hno
  | sharedOpaque hmem _ _ _ _ =>
    rcases hmem with rfl | hcr <;> simp [Ty.containsRegion, *] at hno
  | @sharedNested _ _ ρ_b _ τ_in _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    have hne : (r == ρ_b) = Bool.false := beq_false_of_ne (fun h => by subst h; simp at hno)
    obtain ⟨hp, hd, hn, hpi'⟩ := ih hno.2
    simp [hne, hp, hd, hn, hpi']
  | «mut» _ => simp [Ty.containsRegion] at hno
  | @mutNested _ _ _ ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    have hne : (r == ρ') = Bool.false := beq_false_of_ne (fun h => by subst h; simp at hno)
    have hne' : (ρ' != r) = Bool.true := bne_iff_ne.mpr (fun h => by subst h; simp at hno)
    obtain ⟨hp, hd, hn, _⟩ := ih hno.2
    simp [hne, hno.2, hp, hd, hn]
  | symProj hreg _ _ _ _ => rw [hreg] at hno; cases hno
  | symProjInner hreg _ _ _ => rw [hreg] at hno; cases hno

private theorem projInputDag_projs_eq_nil_of_canUnfoldShared {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      allowAny = Bool.false →
      τ.canUnfoldShared = Bool.true →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      projs = [] := by
  intro allowAny v τ dir nest projs pipe ha hc hpi
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    simp [ih₀ ha hc.1, ih₁ ha hc.2]
  | sumLeft _ _ _ | sumRight _ _ _ | mutNested _ _ _ _ =>
    simp [Ty.canUnfoldShared] at hc
  | sharedNested _ hunf _ _ _ ih => exact ih rfl hunf
  | @symProj _ _ _ τ_s _ _ _ hhead _ =>
    cases τ_s <;> simp [Ty.isSymProjHeadDag, Ty.canUnfoldShared] at hhead hc
  | symProjInner _ _ _ _ => cases ha

private theorem symShrLeaves_to_shrTokMatch_of_eqUpToRegions_dag
    {τ₀ τ₁ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList}
    (heq : EqUpToRegions τ₀ τ₁) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hshape : τ₁.nestedMutShapeOk = Bool.true) (hm : SymTyMatchesOwn τ₀ v_llbc hv)
    (hsm : SymShrTokMatch shr (symShrLeaves τ₀ v_llbc hv)) :
    ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
      ShrTokMatch xs (llbcShrLeaves τ₁ v_llbc hv) ∧
      (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr ∧
      ∀ x ∈ xs, τ₁.containsRegion x.1 = Bool.true := by
  induction hm generalizing τ₁ shr with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ =>
    dsimp only [symShrLeaves] at hsm
    rw [SymShrTokMatch.nil_iff] at hsm; subst hsm
    cases heq <;> exact ⟨[], ShrTokMatch.nil, rfl, fun _ h => by cases h⟩
  | @ref ρ τ ℓ hv ht =>
    cases heq with | @ref _ ρ₁ _ τ₁' h₀ =>
    dsimp only [Ty.nestedMutShapeOk] at hshape
    exact symShrLeaves_to_shrTokMatch_of_eqUpToRegions (.ref ρ ρ₁ h₀) hnr hshape (.ref ht) hsm
  | @refMut ρ τ ℓ v_in hv _ _ _ _ _ _ fshr ih_shr =>
    cases heq with | @refMut _ ρ₁ _ τ₁' h₀ =>
    dsimp only [Ty.nestedMutShapeOk] at hshape
    have hhr_eq : τ.hasRef = τ₁'.hasRef := Ty.hasRef_eq_of_eqUpToRegions h₀
    cases hhr : τ.hasRef
    · have hhr₁ : τ₁'.hasRef = Bool.false := hhr_eq.symm.trans hhr
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      simp only [hhr, hhr₁, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at hsm ⊢
      subst hsm; exact ⟨[], ShrTokMatch.nil, rfl, fun _ h => by cases h⟩
    · have hhr₁ : τ₁'.hasRef = Bool.true := hhr_eq.symm.trans hhr
      have hbor : τ.hasBorrows = Bool.true := by
        cases hb : τ.hasBorrows
        · rw [Ty.hasRef_eq_false_of_hasBorrows_false hb] at hhr; cases hhr
        · rfl
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      simp only [hhr, hhr₁, ↓reduceIte] at hsm ⊢
      obtain ⟨xs, hxs, hmap, hreg⟩ := ih_shr hbor h₀ hnr hshape hsm
      exact ⟨xs, hxs, hmap, fun x hx => by simp [Ty.containsRegion, hreg x hx]⟩
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Ty.nestedMutShapeOk, Bool.and_eq_true] at hnr hshape
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := symShrTokMatch_append_iff.mp hsm
    obtain ⟨xs₀, hxs₀, hm₀, hreg₀⟩ := ih₀ h₀ hnr.1 hshape.1 hs₀
    obtain ⟨xs₁, hxs₁, hm₁, hreg₁⟩ := ih₁ h₁ hnr.2 hshape.2 hs₁
    refine ⟨xs₀ ++ xs₁, hxs₀.append hxs₁, by simp [hm₀, hm₁], fun x hx => ?_⟩
    simp only [Ty.containsRegion, Bool.or_eq_true]
    exact (List.mem_append.mp hx).elim (fun h => .inl (hreg₀ x h)) (fun h => .inr (hreg₁ x h))
  | left _ _ ih =>
    cases heq with | sum h₀ _ =>
    simp only [Ty.noRawPtrRegions, Ty.nestedMutShapeOk, Bool.and_eq_true] at hnr hshape
    obtain ⟨xs, hxs, hm', hreg⟩ := ih h₀ hnr.1 hshape.1 hsm
    exact ⟨xs, hxs, hm', fun x hx => by simp [Ty.containsRegion, hreg x hx]⟩
  | right _ _ ih =>
    cases heq with | sum _ h₁ =>
    simp only [Ty.noRawPtrRegions, Ty.nestedMutShapeOk, Bool.and_eq_true] at hnr hshape
    obtain ⟨xs, hxs, hm', hreg⟩ := ih h₁ hnr.2 hshape.2 hsm
    exact ⟨xs, hxs, hm', fun x hx => by simp [Ty.containsRegion, hreg x hx]⟩

private theorem concreteProjShr_adtShrSlots_emp_of_noAdtShrRegion {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      TyMatchesLLBCDag τ v_llbc hv → Ty.noAdtShrRegion τ = Bool.true →
      (emp : IProp GF) ⊢ concreteProjShr (GF := GF) γt r (adtShrSlotsAt r τ v_llbc) := by
  intro τ v_llbc hv htm hnoAdt
  induction htm with
  | plain hnb hp =>
    have heq : ∀ {τ₀ : Ty} {v₀ : LLBC.Val} {hv₀ : DataVal},
        τ₀.hasBorrows = Bool.false → OwnPlainValTy τ₀ v₀ hv₀ → Ty.noAdtShrRegion τ₀ = Bool.true →
        (emp : IProp GF) ⊢ concreteProjShr (GF := GF) γt r (adtShrSlotsAt r τ₀ v₀) := by
      intro τ₀ v₀ hv₀ hnb' hp' hno'
      induction hp' with
      | bool | int | unit | rawPtr | unsafeCell =>
        dsimp only [adtShrSlotsAt, concreteProjShr]; iintro _; ipureintro; trivial
      | @adt s₀ mv₀ ownAux₀ vs₀ hmv₀ hlen₀ =>
        exact concreteProjShr_adt_emp_of_noAdtShr hno' (.plain hnb' (.adt hmv₀ hlen₀))
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Ty.noAdtShrRegion, Bool.or_eq_false_iff, Bool.and_eq_true] at hnb' hno'
        dsimp only [adtShrSlotsAt]
        exact BI.emp_sep.mpr.trans (BI.sep_mono (ih₀ hnb'.1 hno'.1) (ih₁ hnb'.2 hno'.2)) |>.trans
          (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr
      | left _ _ ih =>
        simp only [Ty.hasBorrows, Ty.noAdtShrRegion, Bool.or_eq_false_iff, Bool.and_eq_true] at hnb' hno'
        exact ih hnb'.1 hno'.1
      | right _ _ ih =>
        simp only [Ty.hasBorrows, Ty.noAdtShrRegion, Bool.or_eq_false_iff, Bool.and_eq_true] at hnb' hno'
        exact ih hnb'.2 hno'.2
    exact heq hnb hp hnoAdt
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.noAdtShrRegion, Bool.and_eq_true] at hnoAdt
    dsimp only [adtShrSlotsAt]
    exact BI.emp_sep.mpr.trans (BI.sep_mono (ih₀ hnoAdt.1) (ih₁ hnoAdt.2)) |>.trans
      (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr
  | left _ _ ih =>
    simp only [Ty.noAdtShrRegion, Bool.and_eq_true] at hnoAdt; exact ih hnoAdt.1
  | right _ _ ih =>
    simp only [Ty.noAdtShrRegion, Bool.and_eq_true] at hnoAdt; exact ih hnoAdt.2
  | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
    exact concreteProjShr_adt_emp_of_noAdtShr hnoAdt (.adt hbor heq hmv hlen)
  | «mut» | mutProj | shr | shrProj =>
    dsimp only [adtShrSlotsAt, concreteProjShr]; iintro _; ipureintro; trivial

private theorem concreteProjShr_dagAdtShrSlots_emp_of_noDeep {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      TyMatchesLLBCDag τ v_llbc hv → Ty.noDeepAdtShrInRefMut τ = Bool.true →
      (emp : IProp GF) ⊢ concreteProjShr (GF := GF) γt r (llbcDagAdtShrSlotsAt r τ v_llbc) := by
  intro τ v_llbc hv htm hnoDeep
  induction htm with
  | plain hnb _ =>
    rw [llbcDagAdtShrSlotsAt_eq_nil_of_noNestedMutDag (hasNestedMutDag_false_of_hasBorrows_false hnb)]
    dsimp only [concreteProjShr]; iintro _; ipureintro; trivial
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.noDeepAdtShrInRefMut, Bool.and_eq_true] at hnoDeep
    dsimp only [llbcDagAdtShrSlotsAt]
    exact BI.emp_sep.mpr.trans (BI.sep_mono (ih₀ hnoDeep.1) (ih₁ hnoDeep.2)) |>.trans
      (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr
  | left _ _ _ | right _ _ _ | adt _ _ _ _ | shr _ | shrProj _ _ _ =>
    dsimp only [llbcDagAdtShrSlotsAt, concreteProjShr]; iintro _; ipureintro; trivial
  | «mut» hnb _ =>
    simp [llbcDagAdtShrSlotsAt, hnb]; dsimp only [concreteProjShr]; iintro _; ipureintro; trivial
  | @mutProj ρ' τ_in _ v_in_llbc hv_in hbor hshape hsym =>
    dsimp only [Ty.noDeepAdtShrInRefMut] at hnoDeep
    dsimp only [llbcDagAdtShrSlotsAt]
    split
    · exact concreteProjShr_adtShrSlots_emp_of_noAdtShrRegion
        (TyMatchesLLBCDag.of_symTyMatchesOwn hsym hshape) hnoDeep
    · dsimp only [concreteProjShr]; iintro _; ipureintro; trivial

private theorem noAdtShrRegion_imp_noDeepInRefMut :
    ∀ {τ : Ty}, Ty.noAdtShrRegion τ = Bool.true → Ty.noDeepAdtShrInRefMut τ = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.noAdtShrRegion, Bool.and_eq_true] at h
    simp [Ty.noDeepAdtShrInRefMut, noAdtShrRegion_imp_noDeepInRefMut h.1,
      noAdtShrRegion_imp_noDeepInRefMut h.2]
  | .refMut _ _, h => h

private theorem noDeepAdtShrAt_succ_imp_noDeepInRefMut {lvl : Nat} {τ : Ty}
    (h1 : 1 ≤ lvl) (h : noDeepAdtShrAt lvl τ = Bool.true) :
    Ty.noDeepAdtShrInRefMut τ = Bool.true := by
  cases lvl with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact h
    | succ _ => exact noAdtShrRegion_imp_noDeepInRefMut h

private theorem flatMut_of_hasBorrows_false_ns :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, flatMut_of_hasBorrows_false_ns h.1, flatMut_of_hasBorrows_false_ns h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell τ, h => by simp only [Ty.hasBorrows] at h; simp [Ty.flatMut, h]
  | .adt s, h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

private theorem projInputDag_isPlainVal_eq_nil {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.hasBorrows = Bool.false → v.isPlainVal = Bool.true →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      dir = [] ∧ nest = [] ∧ projs = [] ∧ pipe = [] := by
  intro allowAny v τ dir nest projs pipe hnb hp hpi
  induction hpi with
  | ignore _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨d0, n0, p0, pi0⟩ := ih₀ hnb.1 hp.1
    obtain ⟨d1, n1, p1, pi1⟩ := ih₁ hnb.2 hp.2
    simp [d0, d1, n0, n1, p0, p1, pi0, pi1]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb; exact ih hnb.1 hp
  | sumRight _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb; exact ih hnb.2 hp
  | shared _ | sharedOpaque _ _ _ _ _ | sharedNested _ _ _ _ _ | «mut» _ | mutNested _ _ _ _ =>
    simp [Ty.hasBorrows] at hnb
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ => simp [Val.isPlainVal] at hp

private theorem llbcShrLeavesDag_eq_nil_of_hasRef_false :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → llbcShrLeavesDag τ v hv = [] := by
  intro τ v hv hnr
  induction τ generalizing v hv with
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at hnr
    cases v <;> cases hv <;> simp [llbcShrLeavesDag, ih₀ hnr.1, ih₁ hnr.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at hnr
    cases v <;> cases hv <;> simp [llbcShrLeavesDag, ih₀ hnr.1, ih₁ hnr.2]
  | ref _ _ => simp [Ty.hasRef] at hnr
  | refMut _ _ =>
    cases v with
    | borrowMut _ _ =>
      dsimp only [Ty.hasRef] at hnr
      dsimp only [llbcShrLeavesDag]; simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl

private theorem shrPlainValTy_to_ownPlainValTy_of_canUnfoldShared_dag :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.false →
      ShrPlainValTy τ v_llbc hv → OwnPlainValTy τ v_llbc hv := by
  intro τ v_llbc hv hunf hnb hsp
  induction hsp with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hunf.1 hnb.1) (ih₁ hunf.2 hnb.2)
  | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ | left _ _ | right _ _ =>
    simp [Ty.canUnfoldShared] at hunf

private theorem hasRef_of_canUnfoldShared_of_hasBorrows_dag :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.true → τ.hasRef = Bool.true := by
  intro τ hu hb
  induction τ with
  | bool | int | unit => simp [Ty.hasBorrows] at hb
  | rawPtr _ | unsafeCell _ | refMut _ _ | sum _ _ | adt _ => simp [Ty.canUnfoldShared] at hu
  | ref _ _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    simp only [Ty.hasBorrows, Bool.or_eq_true] at hb
    rcases hb with hb₀ | hb₁
    · simp [Ty.hasRef, ih₀ hu.1 hb₀]
    · simp [Ty.hasRef, ih₁ hu.2 hb₁]

private theorem symTyMatchesShr_dag_of_canUnfoldShared :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      τ.canUnfoldShared = Bool.true →
      TyMatchesLLBCDag τ v_llbc hv →
      ShrTokMatch xs (llbcShrLeavesDag τ v_llbc hv) →
      SymTyMatchesShr τ v_llbc hv := by
  intro τ v_llbc hv xs hunf hm htok
  rw [llbcShrLeavesDag_eq_llbcShrLeaves] at htok
  induction hm generalizing xs with
  | @plain τ' v_llbc' hv' hnb hown =>
    have hshr : ShrPlainValTy τ' v_llbc' hv' := by
      clear htok
      induction hown with
      | bool b => exact .bool b
      | int n => exact .int n
      | unit => exact .unit
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        exact .pair (ih₀ hnb.1 hunf.1) (ih₁ hnb.2 hunf.2)
      | rawPtr _ _ _ | unsafeCell _ | adt _ _ | left _ _ | right _ _ =>
        simp [Ty.canUnfoldShared] at hunf
    exact SymTyMatchesShr.of_shrPlainValTy hshr
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    dsimp only [llbcShrLeaves] at htok
    obtain ⟨xs₀, xs₁, _, htok₀, htok₁⟩ := htok.split_append
    exact .pair (ih₀ hunf.1 htok₀) (ih₁ hunf.2 htok₁)
  | @shr _ _ _ _ hnoBor =>
    cases xs with
    | nil => simp [llbcShrLeaves] at htok
    | cons _ _ =>
      rw [llbcShrLeaves, ShrTokMatch_cons_cons] at htok
      simp only [hnoBor, Bool.false_eq_true, ↓reduceIte] at htok
      exact .ref htok.2.2.1.valHasType
  | shrProj _ _ hdt => exact .ref hdt
  | «mut» _ _ | mutProj _ _ _ | left _ _ | right _ _ | adt _ _ _ _ =>
    simp [Ty.canUnfoldShared] at hunf

private theorem perm_assoc_comm_2_dag {α : Type _} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc b c d, ← List.append_assoc c b d]
  exact List.Perm.append_right d List.perm_append_comm

private theorem perm_pair_dag_extract {α : Type _} (e₀ e₁ p₀ p₁ s₀ s₁ : List α) :
    (((e₀ ++ p₀) ++ s₀) ++ ((e₁ ++ p₁) ++ s₁)).Perm (((e₀ ++ e₁) ++ (p₀ ++ p₁)) ++ (s₀ ++ s₁)) := by
  refine (perm_assoc_comm_2_dag (e₀ ++ p₀) s₀ (e₁ ++ p₁) s₁).trans ?_
  exact List.Perm.append_right (s₀ ++ s₁) (perm_assoc_comm_2_dag e₀ p₀ e₁ p₁)

private theorem containsLoanShr_of_insideStaticAbs_of_lookup_dag {Ω : LLBCSharp.State}
    {ℓ : Loan} :
    ∀ {h : Hole} {u : Val},
      h.insideStaticAbs Ω = Bool.true →
      Ω.lookup h = some u →
      u.containsLoanShr ℓ = Bool.true →
      ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr ℓ = Bool.true
  | .id _, _, hin, _, _ => by simp [Hole.insideStaticAbs, Hole.absId?] at hin
  | .abs absId idx, u, hin, hlook, hu => by
    simp only [Hole.insideStaticAbs, Hole.absId?, Option.bind_some, LLBCSharp.State.lookup] at hin hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hin
    | some A =>
      simp only [hfind] at hin hlook
      exact ⟨A, List.mem_of_find?_eq_some hfind, hin,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hu⟩⟩
  | .step h₀ δ, u, hin, hlook, hu => by
    have hin₀ : h₀.insideStaticAbs Ω = Bool.true := hin
    cases δ <;> simp only [LLBCSharp.State.lookup] at hlook <;>
      split at hlook <;> try contradiction
    all_goals
      injection hlook with heq; subst heq
      exact containsLoanShr_of_insideStaticAbs_of_lookup_dag hin₀ ‹_›
        (by simp [Val.containsLoanShr, hu])

private theorem wellTypedArgDag_canUnfoldShared_pool_extract {γt : LLBC.ThreadId}
    {Ω : LLBCSharp.State} {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup)
    {allowAny : Bool} {v : Val} {τ : Ty} (hwt : WellTypedArgDag Ω regions allowAny v τ) :
    allowAny = Bool.false →
    τ.canUnfoldShared = Bool.true →
    ∀ {f_work : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      (∀ ℓ, (f_work ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_work ℓ)) →
      ValMatchesLLBCShr L S ρ_s v v_llbc hv S_sym →
      shrTokBag (GF := GF) γt L S f_work ls_pool ⊢
        ∃ (poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (f_work' : FracMap),
          ⌜TyMatchesLLBCDag τ v_llbc hv ∧
            ShrTokMatch allShrs (llbcShrLeavesDag τ v_llbc hv) ∧
            allShrs.Perm (poolInShrs.map fun x => (x.1, L x.2.1, x.2.2)) ∧
            f_work = FracMap.add (shrFoldNested poolInShrs) f_work' ∧
            (∀ ℓ, (f_work' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_work' ℓ)) ∧
            (∀ x ∈ poolInShrs,
              (x.1 ∈ regions ∨
                (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
              τ.containsRegion x.1 = Bool.true ∧
              Ω.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ r ℓ, valHasShrAtDag Ω r ℓ v τ = Bool.true ↔
              ∃ x ∈ poolInShrs, x.1 = r ∧ x.2.1 = ℓ)⌝ ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_work' ls_pool := by
  induction hwt with
  | @symbolic _ v τ hnoBor hplain _ hty =>
    intro _ hunf f_work v_llbc hv hf_cov hf_pos hvm
    have hp := Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩
    have hsp := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns hp hvm
    have hown := shrPlainValTy_to_ownPlainValTy_of_canUnfoldShared_dag hunf hnoBor hsp
    iintro Hbag
    iexists [], [], f_work
    isplitl []
    · ipureintro
      refine ⟨.plain hnoBor hown, ?_, .nil, by simp [shrFoldNested, FracMap.empty_add],
        hf_cov, hf_pos, (fun _ hx => by cases hx), fun r ℓ => ?_⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeaves_eq_nil_of_hasBorrows_false hnoBor]
        exact .nil
      · simp only [List.not_mem_nil, _root_.false_and, exists_false, iff_false]
        rw [valHasShrAtDag_eq_false_of_hasBorrows_false hnoBor]; simp
    · isplitl []
      · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      · iexact Hbag
  | @pair _ v₀ v₁ τ₀ τ₁ h₀ h₁ ih₀ ih₁ =>
    intro ha hunf f_work v_llbc hv hf_cov hf_pos hvm
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    rcases hvm with ⟨v₀_llbc, v₁_llbc, hv₀, hv₁, rfl, rfl, hvm₀, hvm₁⟩
    iintro Hbag
    icases (ih₀ ha hunf.1 hf_cov hf_pos hvm₀) $$ Hbag with
      ⟨%in₀, %all₀, %f_work₁, ⟨%hm₀, %hsm₀, %hp₀, %hf₀, %hcov₁, %hpos₁, %hin₀, %hsr₀⟩, Hraw₀, Hbag₁⟩
    icases (ih₁ ha hunf.2 hcov₁ hpos₁ hvm₁) $$ Hbag₁ with
      ⟨%in₁, %all₁, %f_work₂, ⟨%hm₁, %hsm₁, %hp₁, %hf₁, %hcov₂, %hpos₂, %hin₁, %hsr₁⟩, Hraw₁, Hbag₂⟩
    iexists (in₀ ++ in₁), (all₀ ++ all₁), f_work₂
    isplitl []
    · ipureintro
      refine ⟨.pair hm₀ hm₁, ?_, ?_, ?_, hcov₂, hpos₂, ?_, fun r ℓ => ?_⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm₀ hsm₁ ⊢
        exact ShrTokMatch.append hsm₀ hsm₁
      · rw [List.map_append]; exact List.Perm.append hp₀ hp₁
      · rw [shrFoldNested_append, FracMap.add_assoc, ← hf₁, ← hf₀]
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨h1, h2, h3⟩ := hin₀ x h; exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
        · obtain ⟨h1, h2, h3⟩ := hin₁ x h; exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · dsimp only [valHasShrAtDag]
        simp only [Bool.or_eq_true, List.mem_append, hsr₀ r ℓ, hsr₁ r ℓ]
        exact ⟨fun h => h.elim (fun ⟨x, hx, he⟩ => ⟨x, .inl hx, he⟩)
            (fun ⟨x, hx, he⟩ => ⟨x, .inr hx, he⟩),
          fun ⟨x, hx, he⟩ => hx.elim (fun h => .inl ⟨x, h, he⟩) (fun h => .inr ⟨x, h, he⟩)⟩
    · isplitl [Hraw₀ Hraw₁]
      · rw [List.map_append]; iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr; iframe Hraw₀ Hraw₁
      · iexact Hbag₂
  | sumLeft _ _ | sumRight _ _ | «mut» _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ | mutNested _ _ _ _ _ =>
    intro _ hunf; simp [Ty.canUnfoldShared] at hunf
  | @sharedOpaque _ _ _ _ τ_in _ _ _ _ hbor _ _ _ _ _ hnoTopRef =>
    intro _ hunf
    rw [Ty.canUnfoldShared] at hunf
    rw [Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hunf, hnoTopRef] at hbor
    cases hbor
  | @symProj _ _ _ τ_s _ _ _ _ hhead _ _ =>
    intro _ hunf
    cases τ_s <;> first | (simp [Ty.isSymProjHeadDag] at hhead; done) | simp [Ty.canUnfoldShared] at hunf
  | symProjInner _ _ _ _ _ _ =>
    intro ha; cases ha
  | @shared _ ℓ ρ' τ h_loan v_shr hmem_reg hnoBor hloan hplain _ hty =>
    intro _ _ f_work v_llbc hv hf_cov hf_pos hvm
    rcases hvm with ⟨u_s, rfl, hS_s⟩
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u_pl, hv_s, hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS_s] at hS'; cases hS'
    have hpt := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    iintro Hbag
    icases (shrTokBag_split_half_pos γt L S (hf_pos ℓ hcon) hls_nd hf_cov) $$ Hbag with
      ⟨%q, %hfq, Htok, Hbag'⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
    rw [hS_s] at hS'; cases hS'
    let f_work' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_work ℓ'
    have hadd_eq : f_work = FracMap.add (shrFoldNested [(ρ', ℓ, q.half, u_s)]) f_work' := by
      have hsf : shrFoldNested [(ρ', ℓ, q.half, u_s)] = FracMap.single ℓ q.half.toShrFrac := by
        simp [shrFoldNested, FracMap.add_empty]
      rw [hsf]; funext ℓ'; dsimp only [FracMap.add, FracMap.single, f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; cases f_work ℓ' <;> rfl
    have hcov' : ∀ ℓ', (f_work' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_work'] at hs
      by_cases he : ℓ' = ℓ
      · subst he; exact hf_cov ℓ' (by rw [hfq]; rfl)
      · rw [beq_false_of_ne he] at hs; exact hf_cov ℓ' hs
    have hpos' : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work' ℓ') := fun ℓ' hc => by
      dsimp only [f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact hf_pos ℓ' hc
    iexists [(ρ', ℓ, q.half, u_s)], [(ρ', L ℓ, q.half, u_s)], f_work'
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, ?_, by simp, hadd_eq, hcov', hpos', ?_, fun r ℓ' => ?_⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves]; dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, by simp [hnoBor, hpt], hpt.sizeof_eq,
          by simp [Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]⟩
      · intro x hx; rw [List.mem_singleton] at hx; subst hx
        exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS_s⟩
      · dsimp only [valHasShrAtDag]
        simp only [hnoBor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq, List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    · isplitl [Hshr Haddr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hbag'
  | @staticShared ℓ τ h_loan v_shr hnoBor hinStatic hloan hplain _ hty _ =>
    intro _ _ f_work v_llbc hv hf_cov hf_pos hvm
    rcases hvm with ⟨u_s, rfl, hS_s⟩
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u_pl, hv_s, hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS_s] at hS'; cases hS'
    have hpt := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy_ns (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    obtain ⟨A, hA, hstatic, hA_con⟩ :=
      containsLoanShr_of_insideStaticAbs_of_lookup_dag (ℓ := ℓ) hinStatic hloan (by simp [Val.containsLoanShr])
    iintro Hbag
    icases (shrTokBag_split_half_pos γt L S (hf_pos ℓ hcon) hls_nd hf_cov) $$ Hbag with
      ⟨%q, %hfq, Htok, Hbag'⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
    rw [hS_s] at hS'; cases hS'
    let f_work' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_work ℓ'
    have hadd_eq : f_work = FracMap.add (shrFoldNested [(staticRegion, ℓ, q.half, u_s)]) f_work' := by
      have hsf : shrFoldNested [(staticRegion, ℓ, q.half, u_s)] = FracMap.single ℓ q.half.toShrFrac := by
        simp [shrFoldNested, FracMap.add_empty]
      rw [hsf]; funext ℓ'; dsimp only [FracMap.add, FracMap.single, f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; cases f_work ℓ' <;> rfl
    have hcov' : ∀ ℓ', (f_work' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_work'] at hs
      by_cases he : ℓ' = ℓ
      · subst he; exact hf_cov ℓ' (by rw [hfq]; rfl)
      · rw [beq_false_of_ne he] at hs; exact hf_cov ℓ' hs
    have hpos' : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work' ℓ') := fun ℓ' hc => by
      dsimp only [f_work']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact hf_pos ℓ' hc
    iexists [(staticRegion, ℓ, q.half, u_s)], [(staticRegion, L ℓ, q.half, u_s)], f_work'
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, ?_, by simp, hadd_eq, hcov', hpos', ?_, fun r ℓ' => ?_⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves]; dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, by simp [hnoBor, hpt], hpt.sizeof_eq,
          by simp [Ty.hasRef_eq_false_of_hasBorrows_false hnoBor]⟩
      · intro x hx; rw [List.mem_singleton] at hx; subst hx
        exact ⟨Or.inr ⟨rfl, A, hA, hstatic, hA_con⟩, by simp [Ty.containsRegion], hcon, _, hS_s⟩
      · dsimp only [valHasShrAtDag]
        simp only [hnoBor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq, List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    · isplitl [Hshr Haddr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hbag'
  | @sharedNested _ ℓ ρ_b τ_b τ_in h_loan v_shr hmem_reg hbor hunf_in hloan hinner _ ih =>
    intro _ _ f_work v_llbc hv hf_cov hf_pos hvm
    rcases hvm with ⟨u_s, rfl, hS_s⟩
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u_pl, hv_s, hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS_s] at hS'; cases hS'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    have hcov_h : ∀ ℓ', (f_work.half ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs =>
      hf_cov ℓ' (by cases hw : f_work ℓ' <;> simp_all [FracMap.half])
    have hpos_h : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work.half ℓ') := fun ℓ' hc =>
      optFracIsPos_map_half (hf_pos ℓ' hc)
    iintro Hbag
    rw [show f_work = FracMap.add f_work.half f_work.half from (FracMap.half_add_half f_work).symm]
    icases (shrTokBag_add (GF := GF) γt L S f_work.half f_work.half ls_pool).mp $$ Hbag with
      ⟨Hbag_l, Hbag_r⟩
    icases (shrTokBag_split_half_pos γt L S (hpos_h ℓ hcon) hls_nd hcov_h) $$ Hbag_l with
      ⟨%q, %hfq, Htok, Hbag_l'⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
    rw [hS_s] at hS'; cases hS'
    icases (ih rfl hunf_in hcov_h hpos_h hm') $$ Hbag_r with
      ⟨%in_sub, %all_sub, %f_right', ⟨%hm_in, %hsm_sub, %hp_sub, %hf_sub, %hcov_r, %hpos_r, %hin_sub, %hsr_sub⟩,
        Hraw_sub, Hbag_r'⟩
    let f_left' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_work.half ℓ'
    let f_work' : FracMap := FracMap.add f_left' f_right'
    have hsym_in := symTyMatchesShr_dag_of_canUnfoldShared hunf_in hm_in hsm_sub
    have hflat_in := Ty.canUnfoldShared_flatMut hunf_in
    have href_in := hasRef_of_canUnfoldShared_of_hasBorrows_dag hunf_in hbor
    have hadd_left : f_work.half = FracMap.add (FracMap.single ℓ q.half.toShrFrac) f_left' := by
      funext ℓ'; dsimp only [FracMap.add, FracMap.single, f_left']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; cases f_work.half ℓ' <;> rfl
    have hadd_eq : FracMap.add f_work.half f_work.half =
        FracMap.add (shrFoldNested ((ρ_b, ℓ, q.half, u_s) :: in_sub)) f_work' := by
      have hfold : shrFoldNested ((ρ_b, ℓ, q.half, u_s) :: in_sub) =
          FracMap.add (FracMap.single ℓ q.half.toShrFrac) (shrFoldNested in_sub) := rfl
      have hl : FracMap.add f_work.half f_work.half =
          FracMap.add (FracMap.add (FracMap.single ℓ q.half.toShrFrac) f_left')
            (FracMap.add (shrFoldNested in_sub) f_right') := by rw [← hadd_left, ← hf_sub]
      rw [hl, hfold]; dsimp only [f_work']; rw [FracMap.add_assoc, FracMap.add_assoc]; congr 1
      rw [← FracMap.add_assoc f_left' (shrFoldNested in_sub) f_right',
        FracMap.add_comm f_left' (shrFoldNested in_sub),
        FracMap.add_assoc (shrFoldNested in_sub) f_left' f_right']
    have hcov' : ∀ ℓ', (f_work' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_work'] at hs; rw [FracMap.isSome_add, Bool.or_eq_true] at hs
      rcases hs with hsl | hsr
      · dsimp only [f_left'] at hsl
        by_cases he : ℓ' = ℓ
        · subst he; exact hcov_h ℓ' (by rw [hfq]; rfl)
        · rw [beq_false_of_ne he] at hsl; exact hcov_h ℓ' hsl
      · exact hcov_r ℓ' hsr
    have hpos' : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_work' ℓ') := fun ℓ' hc => by
      dsimp only [f_work']; apply optFracIsPos_add_left; dsimp only [f_left']
      by_cases he : ℓ' = ℓ
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact hpos_h ℓ' hc
    iexists ((ρ_b, ℓ, q.half, u_s) :: in_sub), ((ρ_b, L ℓ, q.half, u_s) :: all_sub), f_work'
    isplitl []
    · ipureintro
      refine ⟨.shrProj hbor hflat_in hsym_in.valHasType, ?_, List.Perm.cons _ hp_sub,
        hadd_eq, hcov', hpos', ?_, fun r ℓ' => ?_⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm_sub ⊢
        dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        refine ⟨rfl, rfl, by simp [hbor, hsym_in, hflat_in], hm_in.sizeof_eq, ?_⟩
        simp only [href_in, ↓reduceIte]
        rw [ShrTokMatch_splitCallShrFor_eq_some_of_shr hsym_in hsm_sub]
        exact ⟨hsm_sub, ShrTokMatch.nil⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_sub
        · exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS_s⟩
        · obtain ⟨h1, h2, h3⟩ := hin_sub x hx_sub
          exact ⟨h1, by simp [Ty.containsRegion, h2], h3⟩
      · dsimp only [valHasShrAtDag]
        simp only [hbor, hunf_in, Bool.and_self, ↓reduceIte, hfind, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.mem_cons, hsr_sub r ℓ']
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨x, hx, h1, h2⟩)
          · exact ⟨_, .inl rfl, rfl, rfl⟩
          · exact ⟨x, .inr hx, h1, h2⟩
        · rintro ⟨x, (rfl | hx), h1, h2⟩
          · exact .inl ⟨h1.symm, h2.symm⟩
          · exact .inr ⟨x, hx, h1, h2⟩
    · isplitl [Hshr Haddr Hraw_sub]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · iexact Hraw_sub
      · iapply (shrTokBag_add (GF := GF) γt L S f_left' f_right' ls_pool).mpr
        iframe Hbag_l' Hbag_r'

private theorem ownValFrac_wellTypedArgDag_extract_aux {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup)
    {allowAny : Bool} {v : Val} {τ : Ty}
    (hwt : WellTypedArgDag Ω regions allowAny v τ) :
    ∀ (lvl : Nat),
      (allowAny = Bool.true → 1 ≤ lvl) →
      τ.noNestedMutInSumDag = Bool.true →
      noDeepAdtShrAt lvl τ = Bool.true →
    ∀ {f f_pool : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) →
      OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ∗
      symRawShrBagOf γt S_sym (valAllSymBs v) ∗
      shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
        ∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (f_pool' : FracMap),
          ⌜TyMatchesLLBCDag τ v_llbc hv ∧
            ShrTokMatch allShrs (llbcShrLeavesDag τ v_llbc hv) ∧
            allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
            f = shrFoldNested envInShrs ∧
            f_pool = FracMap.add (shrFoldNested poolInShrs) f_pool' ∧
            (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
            (∀ x ∈ envInShrs ++ poolInShrs,
              (x.1 ∈ regions ∨
                (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
              τ.containsRegion x.1 = Bool.true ∧
              Ω.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ x ∈ symShrs, x.1 ∈ regions) ∧
            (∀ r ℓ, valHasShrAtDag Ω r ℓ v τ = Bool.true ↔
              ∃ x ∈ envInShrs ++ poolInShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
            (∀ r dir nest projs pipe, ProjInputDag Ω r allowAny v τ dir nest projs pipe →
              rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
                concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcDagAdtShrSlotsAt r τ v_llbc) ⊢
                absProjShrOutputs γt S_sym projs)⌝ ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag (GF := GF) γt L S f_pool' ls_pool := by
  induction hwt with
  | @symbolic allowAny v τ hnoBor hplain hsz hty =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    have hwt0 : WellTypedArg Ω regions v τ := .symbolic hnoBor hplain hsz hty
    have hflat : τ.flatMut = Bool.true := flatMut_of_hasBorrows_false_ns hnoBor
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd hwt0 hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %_⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm.to_tyMatchesLLBCDag, ?_, hp, hf, hfp, hcov', hpos', hin, hsym, ?_, ?_⟩
      · rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
      · intro r ℓ; rw [valHasShrAtDag_eq_of_flatMut hflat]; exact hsr r ℓ
      · intro r dir nest projs pipe hpi
        obtain ⟨_, _, hprojs, _⟩ := projInputDag_isPlainVal_eq_nil hnoBor hplain hpi
        rw [hprojs]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @pair allowAny v₀ v₁ τ₀ τ₁ h₀ h₁ ih₀ ih₁ =>
    intro lvl h1 hnsum hnoDeep f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSumDag, noDeepAdtShrAt_pair, Bool.and_eq_true] at hnsum hnoDeep
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₀, %v_llbc₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁,
      ⟨%hveq, %hheq, %hfeq, %_⟩, H₀, H₁⟩, Hsb, Hpool⟩
    subst hveq hheq hfeq
    icases (symRawShrBagOf_append (GF := GF) (γt := γt) (valAllSymBs v₀) (valAllSymBs v₁)).mp $$ Hsb with
      ⟨Hsb₀, Hsb₁⟩
    ihave H₀_ex := (ih₀ lvl h1 hnsum.1 hnoDeep.1 hf_cov hf_pos) $$ [H₀ Hsb₀ Hpool]
    · isplitl [H₀]; · unfold OwnValFrac; iexists fl₀; iexact H₀
      · isplitl [Hsb₀]; · iexact Hsb₀
        · iexact Hpool
    icases H₀_ex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool₁,
      ⟨%hm₀, %hsm₀, %hp₀, %hf₀, %hfp₀, %hcov₁, %hpos₁, %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw₀, Hpool₁⟩
    ihave H₁_ex := (ih₁ lvl h1 hnsum.2 hnoDeep.2 hcov₁ hpos₁) $$ [H₁ Hsb₁ Hpool₁]
    · isplitl [H₁]; · unfold OwnValFrac; iexists fl₁; iexact H₁
      · isplitl [Hsb₁]; · iexact Hsb₁
        · iexact Hpool₁
    icases H₁_ex with ⟨%env₁, %pool₁, %sym₁, %all₁, %f_pool₂,
      ⟨%hm₁, %hsm₁, %hp₁, %hf₁, %hfp₁, %hcov₂, %hpos₂, %hin₁, %hsym₁, %hsr₁, %hsh₁⟩, Hraw₁, Hpool₂⟩
    iexists (env₀ ++ env₁), (pool₀ ++ pool₁), (sym₀ ++ sym₁), (all₀ ++ all₁), f_pool₂
    isplitl []
    · ipureintro
      refine ⟨.pair hm₀ hm₁, ?_, ?_, ?_, ?_, hcov₂, hpos₂, ?_, ?_, fun r ℓ => ?_, fun r dir nest projs pipe hpi => ?_⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm₀ hsm₁ ⊢; exact ShrTokMatch.append hsm₀ hsm₁
      · have hp₀' : all₀.Perm ((env₀.map (fun x => (x.1, L x.2.1, x.2.2)) ++
              pool₀.map (fun x => (x.1, L x.2.1, x.2.2))) ++ sym₀) := by
          simpa only [List.map_append] using hp₀
        have hp₁' : all₁.Perm ((env₁.map (fun x => (x.1, L x.2.1, x.2.2)) ++
              pool₁.map (fun x => (x.1, L x.2.1, x.2.2))) ++ sym₁) := by
          simpa only [List.map_append] using hp₁
        simp only [List.map_append]
        exact (List.Perm.append hp₀' hp₁').trans (perm_pair_dag_extract _ _ _ _ _ _)
      · rw [shrFoldNested_append, hf₀, hf₁]
      · rw [shrFoldNested_append, FracMap.add_assoc, ← hfp₁, ← hfp₀]
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨h1', h2', h3'⟩ := hin₀ x (List.mem_append_left _ h')
            exact ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩
          · obtain ⟨h1', h2', h3'⟩ := hin₁ x (List.mem_append_left _ h')
            exact ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨h1', h2', h3'⟩ := hin₀ x (List.mem_append_right _ h')
            exact ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩
          · obtain ⟨h1', h2', h3'⟩ := hin₁ x (List.mem_append_right _ h')
            exact ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hsym₀ x h
        · exact hsym₁ x h
      · dsimp only [valHasShrAtDag]
        simp only [Bool.or_eq_true, List.mem_append, hsr₀ r ℓ, hsr₁ r ℓ]
        constructor
        · rintro (⟨x, h | h, he⟩ | ⟨x, h | h, he⟩)
          · exact ⟨x, .inl (.inl h), he⟩
          · exact ⟨x, .inr (.inl h), he⟩
          · exact ⟨x, .inl (.inr h), he⟩
          · exact ⟨x, .inr (.inr h), he⟩
        · rintro ⟨x, (h | h) | (h | h), he⟩
          · exact .inl ⟨x, .inl h, he⟩
          · exact .inr ⟨x, .inl h, he⟩
          · exact .inl ⟨x, .inr h, he⟩
          · exact .inr ⟨x, .inr h, he⟩
      · cases hpi with
        | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
        | pair hpi₀ hpi₁ =>
          dsimp only [adtShrSlotsAt, llbcDagAdtShrSlotsAt]
          have hst : shrTokAt r (sym₀ ++ sym₁) = shrTokAt r sym₀ ++ shrTokAt r sym₁ := by
            simp [shrTokAt, List.filter_append, List.map_append]
          rw [hst]
          iintro ⟨Hshr, Hcp⟩
          icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) (shrTokAt r sym₀) (shrTokAt r sym₁)).mp $$
            Hshr with ⟨Hs₀, Hs₁⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
            (adtShrSlotsAt r τ₀ v_llbc₀ ++ adtShrSlotsAt r τ₁ v_llbc₁)
            (llbcDagAdtShrSlotsAt r τ₀ v_llbc₀ ++ llbcDagAdtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hcp with ⟨Hc_a, Hc_n⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
            (adtShrSlotsAt r τ₀ v_llbc₀) (adtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hc_a with ⟨Ha₀, Ha₁⟩
          icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
            (llbcDagAdtShrSlotsAt r τ₀ v_llbc₀) (llbcDagAdtShrSlotsAt r τ₁ v_llbc₁)).mp $$ Hc_n with ⟨Hn₀, Hn₁⟩
          iapply (absProjShrOutputs_append (GF := GF) (γt := γt) _ _).mpr
          isplitl [Hs₀ Ha₀ Hn₀]
          · iapply (hsh₀ r _ _ _ _ hpi₀); isplitl [Hs₀]; · iexact Hs₀
            · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Ha₀ Hn₀
          · iapply (hsh₁ r _ _ _ _ hpi₁); isplitl [Hs₁]; · iexact Hs₁
            · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Ha₁ Hn₁
    · isplitl [Hraw₀ Hraw₁]
      · rw [List.map_append]; iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr; iframe Hraw₀ Hraw₁
      · iexact Hpool₂
  | @sumLeft allowAny v τ₁' τ₀ τ₁ hinner heq₁ ih =>
    intro lvl h1 hnsum hnoDeep f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSumDag, noDeepAdtShrAt_sum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum hnoDeep
    have hns0 : τ₀.noNestedMutInSumDag = Bool.true :=
      noNestedMutInSumDag_of_hasMutBorrows_false hnsum.1.2 hnsum.1.1.1
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₀, %τ₁_llbc, %hv₀, ⟨%hveq, %hsz, %hheq⟩, H⟩, Hsb, Hpool⟩
    subst hveq hheq
    ihave Hex := (ih lvl h1 hns0 hnoDeep.1 hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]; · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool',
      ⟨%hm₀, %hsm₀, %hp₀, %hf₀, %hfp₀, %hcov', %hpos', %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw, Hpool'⟩
    iexists env₀, pool₀, sym₀, all₀, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.left hm₀ (hsz.trans (eqUpToRegions_sizeof_eq_ns heq₁)), hsm₀, hp₀, hf₀, hfp₀,
        hcov', hpos',
        (fun x hx => let ⟨h1', h2', h3'⟩ := hin₀ x hx; ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩),
        hsym₀, hsr₀, fun r dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | sumLeft hp0 _ _ =>
        have hnil := llbcDagAdtShrSlotsAt_eq_nil_of_noNestedMutDag (r := r) (v := v_llbc₀) hnsum.1.1.1
        simp only [adtShrSlotsAt, llbcDagAdtShrSlotsAt, List.append_nil]
        iintro ⟨Hs, Hc⟩
        iapply (hsh₀ r dir nest projs pipe hp0)
        isplitl [Hs]; · iexact Hs
        · rw [hnil, List.append_nil]; iexact Hc
    · iframe Hraw Hpool'
  | @sumRight allowAny v τ₀' τ₀ τ₁ hinner heq₀ ih =>
    intro lvl h1 hnsum hnoDeep f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSumDag, noDeepAdtShrAt_sum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum hnoDeep
    have hns1 : τ₁.noNestedMutInSumDag = Bool.true :=
      noNestedMutInSumDag_of_hasMutBorrows_false hnsum.2 hnsum.1.1.2
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_llbc₁, %τ₀_llbc, %hv₁, ⟨%hveq, %hsz, %hheq⟩, H⟩, Hsb, Hpool⟩
    subst hveq hheq
    ihave Hex := (ih lvl h1 hns1 hnoDeep.2 hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]; · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₁, %pool₁, %sym₁, %all₁, %f_pool',
      ⟨%hm₁, %hsm₁, %hp₁, %hf₁, %hfp₁, %hcov', %hpos', %hin₁, %hsym₁, %hsr₁, %hsh₁⟩, Hraw, Hpool'⟩
    iexists env₁, pool₁, sym₁, all₁, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.right hm₁ (hsz.trans (eqUpToRegions_sizeof_eq_ns heq₀)), hsm₁, hp₁, hf₁, hfp₁,
        hcov', hpos',
        (fun x hx => let ⟨h1', h2', h3'⟩ := hin₁ x hx; ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩),
        hsym₁, hsr₁, fun r dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | sumRight hp1 _ _ =>
        have hnil := llbcDagAdtShrSlotsAt_eq_nil_of_noNestedMutDag (r := r) (v := v_llbc₁) hnsum.1.1.2
        simp only [adtShrSlotsAt, llbcDagAdtShrSlotsAt, List.append_nil]
        iintro ⟨Hs, Hc⟩
        iapply (hsh₁ r dir nest projs pipe hp1)
        isplitl [Hs]; · iexact Hs
        · rw [hnil, List.append_nil]; iexact Hc
    · iframe Hraw Hpool'
  | @shared allowAny ℓ ρ' τ h_loan v_shr hmem hnoBor hloan hplain hsz hty =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    have hwt0 : WellTypedArg Ω regions (.borrowShr ℓ τ) (.ref ρ' τ) :=
      .shared hmem hnoBor hloan hplain hsz hty
    have hflat : (Ty.ref ρ' τ).flatMut = Bool.true := by
      dsimp [Ty.flatMut]; exact flatMut_of_hasBorrows_false_ns hnoBor
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd hwt0 hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %_⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm.to_tyMatchesLLBCDag, ?_, hp, hf, hfp, hcov', hpos', hin, hsym, ?_, ?_⟩
      · rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
      · intro r ℓ'; rw [valHasShrAtDag_eq_of_flatMut hflat]; exact hsr r ℓ'
      · intro r dir nest projs pipe hpi
        have hprojs : projs = [] := by
          cases hpi with
          | ignore _ | shared _ => rfl
          | sharedOpaque _ _ hbor _ _ | sharedNested hbor _ _ _ _ => simp [hbor] at hnoBor
        rw [hprojs]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @staticShared ℓ τ h_loan v_shr hnoBor hinStatic hloan hplain hsz hty hnr =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    have hwt0 : WellTypedArg Ω regions (.borrowShr ℓ τ) (.ref staticRegion τ) :=
      .staticShared hnoBor hinStatic hloan hplain hsz hty hnr
    have hflat : (Ty.ref staticRegion τ).flatMut = Bool.true := by
      dsimp [Ty.flatMut]; exact flatMut_of_hasBorrows_false_ns hnoBor
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd hwt0 hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %_⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm.to_tyMatchesLLBCDag, ?_, hp, hf, hfp, hcov', hpos', hin, hsym, ?_, ?_⟩
      · rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
      · intro r ℓ'; rw [valHasShrAtDag_eq_of_flatMut hflat]; exact hsr r ℓ'
      · intro r dir nest projs pipe hpi
        have hprojs : projs = [] := by
          cases hpi with
          | ignore _ | shared _ => rfl
          | sharedOpaque _ _ hbor _ _ | sharedNested hbor _ _ _ _ => simp [hbor] at hnoBor
        rw [hprojs]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @sharedOpaque allowAny ℓ ρ_b τ_b τ_in τ_sv h_loan σ hmem hbor hflat hloan heq_b heq_sv hnoRawPtr hnoTopRef =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    have hwt0 : WellTypedArg Ω regions (.borrowShr ℓ τ_b) (.ref ρ_b τ_in) :=
      .sharedOpaque hmem hbor hflat hloan heq_b heq_sv hnoRawPtr hnoTopRef
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd hwt0 hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %_⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm.to_tyMatchesLLBCDag, ?_, hp, hf, hfp, hcov', hpos', hin, hsym, ?_, ?_⟩
      · rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
      · intro r ℓ'; rw [valHasShrAtDag_eq_of_flatMut (τ := .ref ρ_b τ_in) hflat]; exact hsr r ℓ'
      · intro r dir nest projs pipe hpi
        have hprojs : projs = [] := by
          cases hpi with
          | ignore _ | sharedOpaque _ _ _ _ _ => rfl
          | shared hnb => simp [hnb] at hbor
          | sharedNested _ hunf _ _ _ =>
            rw [Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnoTopRef] at hunf
            cases hunf
        rw [hprojs]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @sharedNested allowAny ℓ ρ_b τ_b τ_in h_loan v_shr hmem_reg hbor hunf hloan hinner heq_b =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩, _, Hpool⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS] at hS'; cases hS'
    have hcon : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
    icases (wellTypedArgDag_canUnfoldShared_pool_extract hval hall huniq hls_nd hinner rfl hunf hf_cov hf_pos hm') $$ Hpool with
      ⟨%pool_sub, %all_sub, %f_pool',
        ⟨%hm_in, %hsm_sub, %hp_sub, %hfp_sub, %hcov', %hpos', %hin_sub, %hsr_sub⟩,
        Hraw_sub, Hpool'⟩
    have hsym_in := symTyMatchesShr_dag_of_canUnfoldShared hunf hm_in hsm_sub
    have hflat_in := Ty.canUnfoldShared_flatMut hunf
    have href_in := hasRef_of_canUnfoldShared_of_hasBorrows_dag hunf hbor
    iexists [(ρ_b, ℓ, q, u_pl)], pool_sub, [], ((ρ_b, L ℓ, q, u_pl) :: all_sub), f_pool'
    isplitl []
    · ipureintro
      refine ⟨.shrProj hbor hflat_in hsym_in.valHasType, ?_,
        (by simp only [List.singleton_append, List.map_cons, List.append_nil]; exact List.Perm.cons _ hp_sub),
        by simp [shrFoldNested, FracMap.add_empty], hfp_sub, hcov', hpos',
        ?_, (fun _ hx => by cases hx), fun r ℓ' => ?_, fun r dir nest projs pipe hpi => ?_⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm_sub ⊢
        dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        refine ⟨rfl, rfl, by simp [hbor, hsym_in, hflat_in], hm_in.sizeof_eq, ?_⟩
        simp only [href_in, ↓reduceIte]
        rw [ShrTokMatch_splitCallShrFor_eq_some_of_shr hsym_in hsm_sub]
        exact ⟨hsm_sub, ShrTokMatch.nil⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_sub
        · exact ⟨Or.inl hmem_reg, by simp [Ty.containsRegion], hcon, _, hS⟩
        · obtain ⟨h1', h2', h3'⟩ := hin_sub x hx_sub
          exact ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩
      · dsimp only [valHasShrAtDag]
        simp only [hbor, hunf, Bool.and_self, ↓reduceIte, hfind, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.singleton_append, List.mem_cons, hsr_sub r ℓ']
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨x, hx, h1', h2'⟩)
          · exact ⟨_, .inl rfl, rfl, rfl⟩
          · exact ⟨x, .inr hx, h1', h2'⟩
        · rintro ⟨x, (rfl | hx), h1', h2'⟩
          · exact .inl ⟨h1'.symm, h2'.symm⟩
          · exact .inr ⟨x, hx, h1', h2'⟩
      · have hprojs : projs = [] := by
          cases hpi with
          | ignore _ => rfl
          | shared hnb => simp [hnb] at hbor
          | sharedOpaque _ _ _ _ hnt =>
            simp [Ty.canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false hbor hnt] at hunf
          | sharedNested _ hunf' _ _ hpi_in =>
            exact projInputDag_projs_eq_nil_of_canUnfoldShared rfl hunf' hpi_in
        rw [hprojs]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · isplitl [Hshr Haddr Hraw_sub]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
        · iexact Hraw_sub
      · iexact Hpool'
  | @«mut» allowAny ℓ v₀ ρ' τ hmem hnoBor hplain hsz hty =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    have hwt0 : WellTypedArg Ω regions (.borrowMut ℓ v₀) (.refMut ρ' τ) :=
      .mut hmem hnoBor hplain hsz hty
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd hwt0 hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %_⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm.to_tyMatchesLLBCDag, ?_, hp, hf, hfp, hcov', hpos', hin, hsym, ?_, ?_⟩
      · rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
      · intro r ℓ'; simp only [valHasShrAtDag, hnoBor, Bool.false_and, Bool.and_false]
        rw [← hsr r ℓ']; simp [valHasShrAt, hnoBor]
      · intro r dir nest projs pipe hpi
        have hprojs : projs = [] := by
          cases hpi with
          | ignore _ | «mut» _ => rfl
          | mutNested hbor _ _ _ => simp [hbor] at hnoBor
        rw [hprojs]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @staticMut ℓ v₀ τ A hnoBor hA hstatic hloan hplain hsz hty hnr =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    have hwt0 : WellTypedArg Ω regions (.borrowMut ℓ v₀) (.refMut staticRegion τ) :=
      .staticMut hnoBor hA hstatic hloan hplain hsz hty hnr
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd hwt0 hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %_⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm.to_tyMatchesLLBCDag, ?_, hp, hf, hfp, hcov', hpos', hin, hsym, ?_, ?_⟩
      · rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
      · intro r ℓ'; simp only [valHasShrAtDag, hnoBor, Bool.false_and, Bool.and_false]
        rw [← hsr r ℓ']; simp [valHasShrAt, hnoBor]
      · intro r dir nest projs pipe hpi
        have hprojs : projs = [] := by
          cases hpi with
          | ignore _ | «mut» _ => rfl
          | mutNested hbor _ _ _ => simp [hbor] at hnoBor
        rw [hprojs]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @mutNested allowAny ℓ v_in ρ' τ_in hmem hbor hshape hnoSelf hinner ih =>
    intro lvl _ hnsum hnoDeep f f_pool v_llbc hv hf_cov hf_pos
    simp only [Ty.noNestedMutInSumDag, noDeepAdtShrAt_refMut, Bool.and_eq_true] at hnsum hnoDeep
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_in_llbc, %hveq, H⟩, Hsb, Hpool⟩
    subst hveq
    ihave Hex := (ih (lvl + 1) (fun _ => Nat.le_add_left 1 lvl) hnsum.2 hnoDeep hf_cov hf_pos) $$ [H Hsb Hpool]
    · isplitl [H]; · unfold OwnValFrac; iexists fl; iexact H
      · isplitl [Hsb]; · iexact Hsb
        · iexact Hpool
    icases Hex with ⟨%env₀, %pool₀, %sym₀, %all₀, %f_pool',
      ⟨%hm₀, %hsm₀, %hp₀, %hf₀, %hfp₀, %hcov', %hpos', %hin₀, %hsym₀, %hsr₀, %hsh₀⟩, Hraw, Hpool'⟩
    have hsym_in : SymTyMatchesOwn τ_in v_in_llbc hv :=
      hm₀.to_symTyMatchesOwn_of_shrTokMatch hshape hsm₀
    iexists env₀, pool₀, sym₀, all₀, f_pool'
    isplitl []
    · ipureintro
      refine ⟨.mutProj hbor hshape hsym_in, ?_, hp₀, hf₀, hfp₀, hcov', hpos', ?_, hsym₀,
        fun r ℓ' => ?_, fun r dir nest projs pipe hpi => ?_⟩
      · dsimp only [llbcShrLeavesDag]
        cases href : τ_in.hasRef
        · rw [llbcShrLeavesDag_eq_nil_of_hasRef_false href] at hsm₀; simpa [href] using hsm₀
        · simpa [href] using hsm₀
      · intro x hx
        obtain ⟨h1', h2', h3'⟩ := hin₀ x hx
        exact ⟨h1', by simp [Ty.containsRegion, h2'], h3'⟩
      · dsimp only [valHasShrAtDag]
        by_cases hrp : (ρ' != r) = Bool.true
        · simp [hrp, hbor, hshape, hsr₀ r ℓ']
        · have hreq : r = ρ' := by
            cases h_eq : (r == ρ')
            · have hne : ρ' ≠ r := fun h => by subst h; simp at h_eq
              exact absurd (bne_iff_ne.mpr hne) hrp
            · exact beq_iff_eq.mp h_eq
          subst hreq
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff,
            not_exists, not_and]
          intro x hx h1 h2
          obtain ⟨_, hc, _⟩ := hin₀ x hx
          rw [h1, hnoSelf] at hc; cases hc
      · cases hpi with
        | ignore _ | «mut» _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
        | mutNested _ _ _ hpi_in =>
          by_cases hr : r == ρ'
          · simp only [hr, ↓reduceIte]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
          · have hr' : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hr
            simp only [hr', Bool.false_eq_true, ↓reduceIte]
            by_cases hcr : τ_in.containsRegion r = Bool.true
            · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by
                subst h; exact hr (by simp)
              dsimp only [adtShrSlotsAt, llbcDagAdtShrSlotsAt]
              simp only [hne, hbor, hshape, hcr, Bool.and_self, ↓reduceIte, List.nil_append]
              iintro ⟨Hshr, Hcp⟩
              have hnoDeep_in : Ty.noDeepAdtShrInRefMut τ_in = Bool.true :=
                noDeepAdtShrAt_succ_imp_noDeepInRefMut (Nat.le_add_left 1 lvl) hnoDeep
              iapply (hsh₀ r _ _ _ _ hpi_in)
              isplitl [Hshr]; · iexact Hshr
              · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
                  (adtShrSlotsAt r τ_in v_in_llbc) (llbcDagAdtShrSlotsAt r τ_in v_in_llbc)).mpr
                isplitl [Hcp]; · iexact Hcp
                · iapply (concreteProjShr_dagAdtShrSlots_emp_of_noDeep hm₀ hnoDeep_in); ipureintro; trivial
            · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
              obtain ⟨hp_in, _⟩ := projInputDag_projs_eq_nil_of_containsRegion_false hcf hpi_in
              rw [hp_in]; exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
    · iframe Hraw Hpool'
  | @symProj allowAny σ τ_sv τ hbor hflat hregs heq hhead hnoRefInRef hnoRawPtr =>
    intro lvl _ _ _ f f_pool v_llbc hv hf_cov hf_pos
    have hwt0 : WellTypedArg Ω regions (.symB σ τ_sv) τ :=
      .symProj hbor hflat hregs heq hhead hnoRefInRef hnoRawPtr
    iintro H
    icases (ownValFrac_wellTypedArg_extract_ns hval hall huniq hls_nd hwt0 hf_cov hf_pos) $$ H with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool',
        ⟨%hm, %hsm, %hp, %hf, %hfp, %hcov', %hpos', %hin, %hsym, %hsr, %hsh⟩, Hraw, Hpool'⟩
    iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool'
    isplitl []
    · ipureintro
      refine ⟨hm.to_tyMatchesLLBCDag, ?_, hp, hf, hfp, hcov', hpos', hin, hsym, ?_, ?_⟩
      · rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
      · intro r ℓ'; constructor
        · intro h; simp [show valHasShrAtDag Ω r ℓ' (.symB σ τ_sv) τ = Bool.false by cases τ <;> rfl] at h
        · intro h; rw [← hsr r ℓ'] at h; simp [show valHasShrAt Ω r ℓ' (.symB σ τ_sv) τ = Bool.false by cases τ <;> rfl] at h
      · intro r dir nest projs pipe hpi
        have hpi0 : ProjInput Ω r (.symB σ τ_sv) τ dir projs := by
          cases hpi with
          | ignore h => exact .ignore h
          | symProj hreg _ heq' _ hnr => exact .symProj hreg hflat heq' hhead hnr
          | symProjInner hreg _ heq' hnr => exact .symProj hreg hflat heq' hhead hnr
        iintro ⟨Hshr, Hcp⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
          (adtShrSlotsAt r τ v_llbc) (llbcDagAdtShrSlotsAt r τ v_llbc)).mp $$ Hcp with ⟨Hc1, _⟩
        iapply (hsh r dir projs hpi0); iframe Hshr Hc1
    · iframe Hraw Hpool'
  | @symProjInner σ τ_sv τ hbor hshape hregs heq hnoRefInRef hnoRawPtr =>
    intro lvl h1 _ hnoDeep f f_pool v_llbc hv hf_cov hf_pos
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %shrOrig, _, %hS_sym, %hm_sv, %htok_sv, _, %hfeq, _⟩, Hsb, Hpool⟩
    subst hfeq
    obtain ⟨symShrs, hsm_s, hmap_eq, hcov⟩ :=
      symShrLeaves_to_shrTokMatch_of_eqUpToRegions_dag heq hnoRawPtr hshape hm_sv htok_sv
    have hm_t : TyMatchesLLBCDag τ v_llbc hv :=
      TyMatchesLLBCDag.of_symTyMatchesOwn (hm_sv.of_eqUpToRegions_noRawPtr heq hnoRawPtr) hshape
    have hsm_d : ShrTokMatch symShrs (llbcShrLeavesDag τ v_llbc hv) := by
      rwa [llbcShrLeavesDag_eq_llbcShrLeaves]
    iexists [], [], symShrs, symShrs, f_pool
    isplitl []
    · ipureintro
      refine ⟨hm_t, hsm_d, by simp, rfl, by simp [shrFoldNested, FracMap.empty_add],
        hf_cov, hf_pos, (fun _ hx => by cases hx), (fun x hx => hregs x.1 (hcov x hx)),
        (fun r ℓ' => by simp [show valHasShrAtDag Ω r ℓ' (.symB σ τ_sv) τ = Bool.false by cases τ <;> rfl]),
        fun r dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | ignore _ => exact absProjShrOutputs_noProjBorrows_of_emp (by nofun)
      | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
        dsimp only [absProjShrOutputs, projShrAtom]; rw [hS_sym]
        dsimp only [SymReal.shrOrig, SymReal.lv]
        have heq_map : shrOrig = symShrs.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) := hmap_eq.symm
        rw [heq_map]
        iintro ⟨Hshr, Hcp⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
          (adtShrSlotsAt r τ v_llbc) (llbcDagAdtShrSlotsAt r τ v_llbc)).mp $$ Hcp with ⟨Hc1, _⟩
        isplitl [Hshr Hc1]
        · iapply (projResShr_iff_rawShrTokBag_concreteProjShr_of_nestedMutShapeOk
            (GF := GF) (γt := γt) (r := r) hm_t hshape hsm_d).mpr
          iframe Hshr Hc1
        · ipureintro; trivial
    · isplitl [Hsb]
      · irevert Hsb; dsimp only [symRawShrBagOf]; rw [hS_sym]; dsimp only [SymReal.shrOrig]; iintro ⟨Htok, _⟩
        have hiff : symRawShrTokBag (GF := GF) γt shrOrig ⊢
            rawShrTokBag γt (shrOrig.map fun x => (x.1, x.2.1.toShrFrac, x.2.2)) := by
          clear hsm_s hsm_d hmap_eq hcov hm_t hS_sym hm_sv htok_sv
          induction shrOrig with
          | nil => dsimp only [symRawShrTokBag, List.map, rawShrTokBag]; exact .rfl
          | cons x xs ih =>
            dsimp only [symRawShrTokBag, List.map, rawShrTokBag]
            refine BI.sep_mono ?_ ih
            dsimp only [symRawShrTok, rawShrTok]
            iintro ⟨%a_pl, Hsh, Had⟩; iexists a_pl; iframe Had Hsh
        ihave Hraw := hiff $$ Htok
        rw [← hmap_eq, List.map_map]
        irevert Hraw; dsimp only [Function.comp_def]; iintro Hraw; iexact Hraw
      · iexact Hpool

theorem ownValFrac_wellTypedArgDag_extract {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup)
    {v : Val} {τ : Ty}
    (hwt : WellTypedArgDag Ω regions Bool.false v τ)
    (hnsum : τ.noNestedMutInSumDag = Bool.true)
    (hnoDeep : Ty.noDeepAdtShr τ = Bool.true)
    {f f_pool : FracMap} {v_llbc : LLBC.Val} {hv : DataVal}
    (hf_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hf_pos : ∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ∗
    symRawShrBagOf γt S_sym (valAllSymBs v) ∗
    shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      ∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
        (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
        (f_pool' : FracMap),
        ⌜TyMatchesLLBCDag τ v_llbc hv ∧
          ShrTokMatch allShrs (llbcShrLeavesDag τ v_llbc hv) ∧
          allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
          f = shrFoldNested envInShrs ∧
          f_pool = FracMap.add (shrFoldNested poolInShrs) f_pool' ∧
          (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
          (∀ x ∈ envInShrs ++ poolInShrs,
            (x.1 ∈ regions ∨
              (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
            τ.containsRegion x.1 = Bool.true ∧
            Ω.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
          (∀ x ∈ symShrs, x.1 ∈ regions) ∧
          (∀ r ℓ, valHasShrAtDag Ω r ℓ v τ = Bool.true ↔
            ∃ x ∈ envInShrs ++ poolInShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
          (∀ r dir nest projs pipe, ProjInputDag Ω r Bool.false v τ dir nest projs pipe →
            rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
              concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcDagAdtShrSlotsAt r τ v_llbc) ⊢
              absProjShrOutputs γt S_sym projs)⌝ ∗
        rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        shrTokBag (GF := GF) γt L S f_pool' ls_pool :=
  ownValFrac_wellTypedArgDag_extract_aux hval hall huniq hls_nd hwt 0 (by nofun) hnsum hnoDeep hf_cov hf_pos


/-! ### Part 1B: DAG Mutable Projection Flattening & `callArgsDag_extract` -/

/-- DAG version of `TyFlattenTargetMatch`: adds `.refMut` recursing through outer `&^ρ' mut τ_in`
    with `ρ' ≠ r` so arbitrary-depth `.refMut` chains flatten cleanly. -/
inductive TyFlattenTargetMatchDag (r : RegionVar) : Ty → List DataTy → Prop where
  | exact (τ : Ty) : TyFlattenTargetMatchDag r τ [giveBackDataTy [r] τ]
  | pair {τ₀ τ₁ : Ty} {ts₀ ts₁ : List DataTy}
      (hg₀ : (giveBackDataTy? [r] τ₀).isSome = Bool.true)
      (hg₁ : (giveBackDataTy? [r] τ₁).isSome = Bool.true) :
      TyFlattenTargetMatchDag r τ₀ ts₀ → TyFlattenTargetMatchDag r τ₁ ts₁ →
      TyFlattenTargetMatchDag r (.pair τ₀ τ₁) (ts₀ ++ ts₁)
  | pairLeft {τ₀ τ₁ : Ty} {ts₀ : List DataTy}
      (hg₀ : (giveBackDataTy? [r] τ₀).isSome = Bool.true)
      (hg₁ : giveBackDataTy? [r] τ₁ = none) :
      TyFlattenTargetMatchDag r τ₀ ts₀ → TyFlattenTargetMatchDag r (.pair τ₀ τ₁) ts₀
  | pairRight {τ₀ τ₁ : Ty} {ts₁ : List DataTy}
      (hg₀ : giveBackDataTy? [r] τ₀ = none)
      (hg₁ : (giveBackDataTy? [r] τ₁).isSome = Bool.true) :
      TyFlattenTargetMatchDag r τ₁ ts₁ → TyFlattenTargetMatchDag r (.pair τ₀ τ₁) ts₁
  | refMut {ρ' : RegionVar} {τ_in : Ty} {ts : List DataTy}
      (hne : ρ' ≠ r) (hg : (giveBackDataTy? [r] τ_in).isSome = Bool.true) :
      TyFlattenTargetMatchDag r τ_in ts → TyFlattenTargetMatchDag r (.refMut ρ' τ_in) ts

theorem TyFlattenTargetMatchDag.toData {r : RegionVar} :
    ∀ {τ : Ty} {ts : List DataTy},
      TyFlattenTargetMatchDag r τ ts → FlattenTargetMatch (giveBackDataTy [r] τ) ts
  | _, _, .exact τ => .exact (giveBackDataTy [r] τ)
  | .pair τ₀ τ₁, _, .pair hg₀ hg₁ h₀ h₁ => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : DataTy.pair (giveBackDataTy [r] τ₀) (giveBackDataTy [r] τ₁) =
        giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hgb]
    exact hgd ▸ .pair h₀.toData h₁.toData
  | .pair τ₀ τ₁, _, .pairLeft hg₀ hg₁ h₀ => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    have hgd : giveBackDataTy [r] τ₀ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hg₁]
    exact hgd ▸ h₀.toData
  | .pair τ₀ τ₁, _, .pairRight hg₀ hg₁ h₁ => by
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] τ₁ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hg₀, hgb]
    exact hgd ▸ h₁.toData
  | .refMut ρ' τ_in, _, .refMut hne _ h => by
    have hgd : giveBackDataTy [r] τ_in = giveBackDataTy [r] (.refMut ρ' τ_in) := by
      simp [giveBackDataTy, giveBackDataTy?, hne]
    exact hgd ▸ h.toData

/-- List-level `TyFlattenTargetMatchDag` across parameter/output slots. -/
inductive TyFlattenTargetMatchDagList (r : RegionVar) : List Ty → List DataTy → Prop where
  | nil : TyFlattenTargetMatchDagList r [] []
  | cons {τ : Ty} {τs : List Ty} {t₀ t₁ : List DataTy} :
      TyFlattenTargetMatchDag r τ t₀ → TyFlattenTargetMatchDagList r τs t₁ →
      TyFlattenTargetMatchDagList r (τ :: τs) (t₀ ++ t₁)

theorem TyFlattenTargetMatchDagList.toData {r : RegionVar} :
    ∀ {τs : List Ty} {tgtTys : List DataTy},
      TyFlattenTargetMatchDagList r τs tgtTys →
      FlattenTargetMatchList (τs.map (giveBackDataTy [r])) tgtTys
  | [], [], .nil => .nil
  | _ :: _, _, .cons h₀ h₁ => .cons h₀.toData h₁.toData

theorem TyFlattenTargetMatchDagList.refl (r : RegionVar) :
    ∀ τs : List Ty, TyFlattenTargetMatchDagList r τs (τs.map (giveBackDataTy [r]))
  | [] => .nil
  | τ :: τs => by
    simpa [List.map_cons] using TyFlattenTargetMatchDagList.cons (.exact τ) (TyFlattenTargetMatchDagList.refl r τs)

theorem TyFlattenTargetMatchDagList.append {r : RegionVar} :
    ∀ {τs₀ τs₁ : List Ty} {ts₀ ts₁ : List DataTy},
      TyFlattenTargetMatchDagList r τs₀ ts₀ → TyFlattenTargetMatchDagList r τs₁ ts₁ →
      TyFlattenTargetMatchDagList r (τs₀ ++ τs₁) (ts₀ ++ ts₁)
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _, _, .cons h₀ h₁, h => by
    simpa [List.cons_append, List.append_assoc] using .cons h₀ (h₁.append h)

private theorem projResMut_tyMatchesFlatten_dag {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {τ : Ty} {ts : List DataTy} {hm : TyFlattenTargetMatchDag r τ ts}
      (v_llbc : LLBC.Val) (hv : DataVal),
      ProjResMut (GF := GF) γt [r] τ v_llbc hv ⊢
        ⌜DataValMatchesFlatten hm.toData hv⌝ ∗
        ProjResMut (GF := GF) γt [r] τ v_llbc hv
  | _, _, .exact τ, _, hv => by
    iintro H; isplitl []; · ipureintro; exact .exact _ hv
    · iexact H
  | .pair τ₀ τ₁, _, .pair hg₀ hg₁ h₀ h₁, v_llbc, hv => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : DataTy.pair (giveBackDataTy [r] τ₀) (giveBackDataTy [r] τ₁) =
        giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hgb]
    dsimp only [ProjResMut]; rw [hga, hgb]
    cases v_llbc with
    | pair v₀ v₁ =>
      cases hv with
      | pair gb₀ gb₁ =>
        iintro ⟨H0, H1⟩
        icases projResMut_tyMatchesFlatten_dag (hm := h₀) v₀ gb₀ $$ H0 with ⟨%hs0, H0'⟩
        icases projResMut_tyMatchesFlatten_dag (hm := h₁) v₁ gb₁ $$ H1 with ⟨%hs1, H1'⟩
        isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd (.pair hs0 hs1)
        · isplitl [H0']; · iexact H0'
          · iexact H1'
      | _ => iintro Hfalse; iexfalso; iexact Hfalse
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .pair τ₀ τ₁, _, .pairLeft hg₀ hg₁ h₀, v_llbc, hv => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    have hgd : giveBackDataTy [r] τ₀ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hg₁]
    dsimp only [ProjResMut]; rw [hga, hg₁]
    cases v_llbc with
    | pair v₀ v₁ =>
      iintro H0
      icases projResMut_tyMatchesFlatten_dag (hm := h₀) v₀ hv $$ H0 with ⟨%hs0, H0'⟩
      isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd hs0
      · iexact H0'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .pair τ₀ τ₁, _, .pairRight hg₀ hg₁ h₁, v_llbc, hv => by
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] τ₁ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hg₀, hgb]
    dsimp only [ProjResMut]; rw [hg₀, hgb]
    cases v_llbc with
    | pair v₀ v₁ =>
      iintro H1
      icases projResMut_tyMatchesFlatten_dag (hm := h₁) v₁ hv $$ H1 with ⟨%hs1, H1'⟩
      isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd hs1
      · iexact H1'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .refMut ρ' τ_in, _, .refMut hne hg h₀, v_llbc, hv => by
    have hnc : ([r].contains ρ') = Bool.false := by simp [hne]
    cases hgi : giveBackDataTy? [r] τ_in <;> rw [hgi] at hg
    · cases hg
    have hgd : giveBackDataTy [r] τ_in = giveBackDataTy [r] (.refMut ρ' τ_in) := by
      simp [giveBackDataTy, giveBackDataTy?, hne]
    dsimp only [ProjResMut]; simp only [hnc, Bool.false_eq_true, ↓reduceIte, hgi]
    cases v_llbc with
    | borrowMut _ v_snap =>
      iintro H0
      icases projResMut_tyMatchesFlatten_dag (hm := h₀) v_snap hv $$ H0 with ⟨%hs0, H0'⟩
      isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd hs0
      · iexact H0'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse

private theorem concreteProjMut_tyMatchesFlatten_dag {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ (slots : List (Ty × LLBC.Val)) {tgtTys : List DataTy}
      {hm : TyFlattenTargetMatchDagList r (slots.map Prod.fst) tgtTys}
      (hvs : List DataVal),
      concreteProjMut (GF := GF) γt r slots hvs ⊢
        ⌜DataValsMatchFlattenList hm.toData hvs⌝ ∗
        concreteProjMut (GF := GF) γt r slots hvs
  | [], _, hm, [] => by
    cases hm; dsimp only [concreteProjMut]
    iintro Htr; isplitl []; · ipureintro; exact .nil
    · iexact Htr
  | [], _, _, _ :: _ | _ :: _, _, _, [] => by
    dsimp only [concreteProjMut]; iintro Hfalse; iexfalso; iexact Hfalse
  | (τ, v_llbc) :: slots, _, .cons hm₀ hm₁, hv :: hvs => by
    dsimp only [concreteProjMut]
    iintro ⟨H0, H1⟩
    icases projResMut_tyMatchesFlatten_dag (hm := hm₀) v_llbc hv $$ H0 with ⟨%hs0, H0'⟩
    icases concreteProjMut_tyMatchesFlatten_dag slots (hm := hm₁) hvs $$ H1 with ⟨%hs1, H1'⟩
    isplitl []; · ipureintro; exact .cons hs0 hs1
    · isplitl [H0']; · iexact H0'
      · iexact H1'

theorem absMutBorrowOutputsNested_append_dag {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots₀.length + slots₁.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx (slots₀ ++ slots₁) hvs ⊣⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx slots₀ (hvs.take slots₀.length) ∗
        absMutBorrowOutputsNested (GF := GF) γt L ctx slots₁ (hvs.drop slots₀.length)
  | [], slots₁, hvs, _ => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, absMutBorrowOutputsNested]
    exact BI.emp_sep.symm
  | (ℓ, τ) :: slots₀, slots₁, hv :: hvs, hlen => by
    have htl := absMutBorrowOutputsNested_append_dag (γt := γt) (L := L)
      (ctx := ctx) (slots₀ := slots₀) (slots₁ := slots₁) (hvs := hvs) (by simp at hlen; omega)
    dsimp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      absMutBorrowOutputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      exact (BI.sep_congr_right htl).trans BI.sep_assoc.symm
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact (BI.sep_congr_right htl).trans BI.sep_assoc.symm
  | _ :: _, _, [], hlen => by simp at hlen; omega

private theorem concreteProjMut_flatten_append_nest_dag {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} {r : RegionVar}
    {slotsConc₀ slotsConc₁ : List (Ty × LLBC.Val)} {nestSlots₀ nestSlots₁ : List (Loan × Ty)}
    {hm₀ : TyFlattenTargetMatchDagList r (slotsConc₀.map Prod.fst) (nestSlots₀.map fun p => eraseTyData p.2)}
    {hm₁ : TyFlattenTargetMatchDagList r (slotsConc₁.map Prod.fst) (nestSlots₁.map fun p => eraseTyData p.2)}
    (hc0 : ∀ hvs0, hvs0.length = slotsConc₀.length →
      concreteProjMut (GF := GF) γt r slotsConc₀ hvs0 ⊢
        absMutBorrowOutputsNested γt L ctx nestSlots₀
          (flattenDataValsToTys (slotsConc₀.map fun q => giveBackDataTy [r] q.1)
            (nestSlots₀.map fun p => eraseTyData p.2) hvs0))
    (hc1 : ∀ hvs1, hvs1.length = slotsConc₁.length →
      concreteProjMut (GF := GF) γt r slotsConc₁ hvs1 ⊢
        absMutBorrowOutputsNested γt L ctx nestSlots₁
          (flattenDataValsToTys (slotsConc₁.map fun q => giveBackDataTy [r] q.1)
            (nestSlots₁.map fun p => eraseTyData p.2) hvs1))
    {hvs : List DataVal} (hlen : hvs.length = (slotsConc₀ ++ slotsConc₁).length) :
    concreteProjMut (GF := GF) γt r (slotsConc₀ ++ slotsConc₁) hvs ⊢
      absMutBorrowOutputsNested γt L ctx (nestSlots₀ ++ nestSlots₁)
        (flattenDataValsToTys ((slotsConc₀ ++ slotsConc₁).map fun q => giveBackDataTy [r] q.1)
          ((nestSlots₀ ++ nestSlots₁).map fun p => eraseTyData p.2) hvs) := by
  have hlen_split : hvs.length = slotsConc₀.length + slotsConc₁.length := by simpa using hlen
  iintro Hc
  icases (concreteProjMut_append slotsConc₀ slotsConc₁ hvs).mp $$ Hc with ⟨Hc0, Hc1⟩
  icases concreteProjMut_tyMatchesFlatten_dag slotsConc₀ (hm := hm₀) (hvs.take slotsConc₀.length) $$ Hc0 with
    ⟨%hm_d0, Hc0'⟩
  icases concreteProjMut_tyMatchesFlatten_dag slotsConc₁ (hm := hm₁) (hvs.drop slotsConc₀.length) $$ Hc1 with
    ⟨%hm_d1, Hc1'⟩
  have hsplit : hvs = hvs.take slotsConc₀.length ++ hvs.drop slotsConc₀.length :=
    (List.take_append_drop _ _).symm
  obtain ⟨hflat, hlen0⟩ := FlattenTargetMatchList.flatten_append
    (ss₁ := slotsConc₁.map fun q => giveBackDataTy [r] q.1)
    (ts₁ := nestSlots₁.map fun p => eraseTyData p.2)
    (dvs₁ := hvs.drop slotsConc₀.length) hm_d0
  simp only [List.map_map, Function.comp_def] at hflat hlen0
  have hflat' :
      flattenDataValsToTys ((slotsConc₀ ++ slotsConc₁).map fun q => giveBackDataTy [r] q.1)
        ((nestSlots₀ ++ nestSlots₁).map fun p => eraseTyData p.2) hvs =
      flattenDataValsToTys (slotsConc₀.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₀.map fun p => eraseTyData p.2) (hvs.take slotsConc₀.length) ++
      flattenDataValsToTys (slotsConc₁.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₁.map fun p => eraseTyData p.2) (hvs.drop slotsConc₀.length) := by
    conv => lhs; rw [hsplit]
    simpa only [List.map_append] using hflat
  rw [hflat']
  have hl1 : (flattenDataValsToTys (slotsConc₁.map fun q => giveBackDataTy [r] q.1)
      (nestSlots₁.map fun p => eraseTyData p.2) (hvs.drop slotsConc₀.length)).length = nestSlots₁.length := by
    simpa [List.length_map, List.map_map, Function.comp_def] using FlattenTargetMatchList.flatten_length hm_d1
  have hl0 : (flattenDataValsToTys (slotsConc₀.map fun q => giveBackDataTy [r] q.1)
      (nestSlots₀.map fun p => eraseTyData p.2) (hvs.take slotsConc₀.length)).length = nestSlots₀.length := by
    simpa [List.length_map] using hlen0
  have htot : (flattenDataValsToTys (slotsConc₀.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₀.map fun p => eraseTyData p.2) (hvs.take slotsConc₀.length) ++
      flattenDataValsToTys (slotsConc₁.map fun q => giveBackDataTy [r] q.1)
        (nestSlots₁.map fun p => eraseTyData p.2) (hvs.drop slotsConc₀.length)).length =
      nestSlots₀.length + nestSlots₁.length := by rw [List.length_append, hl0, hl1]
  iapply (absMutBorrowOutputsNested_append_dag (GF := GF) (γt := γt) (L := L) (ctx := ctx)
    (slots₀ := nestSlots₀) (slots₁ := nestSlots₁) htot).mpr
  rw [List.take_left' hl0, List.drop_left' hl0]
  have hlen_t : (hvs.take slotsConc₀.length).length = slotsConc₀.length := by simp [hlen_split]
  have hlen_d : (hvs.drop slotsConc₀.length).length = slotsConc₁.length := by simp [hlen_split]
  isplitl [Hc0']
  · iapply (hc0 (hvs.take slotsConc₀.length) hlen_t); iexact Hc0'
  · iapply (hc1 (hvs.drop slotsConc₀.length) hlen_d); iexact Hc1'

private theorem concreteProjMut_flatten_append_sym_dag {γt : LLBC.ThreadId}
    {S_sym : SymCtx} {r : RegionVar}
    {slotsSym₀ slotsSym₁ : List (Ty × LLBC.Val)} {ps₀ ps₁ : List AbsProj}
    {hm₀ : TyFlattenTargetMatchDagList r (slotsSym₀.map Prod.fst)
      ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)}
    {_hm₁ : TyFlattenTargetMatchDagList r (slotsSym₁.map Prod.fst)
      ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)}
    (hc0 : ∀ hvs0, hvs0.length = slotsSym₀.length →
      concreteProjMut (GF := GF) γt r slotsSym₀ hvs0 ⊢
        absProjMutOutputs γt S_sym ps₀
          (flattenDataValsToTys (slotsSym₀.map fun q => giveBackDataTy [r] q.1)
            ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs0))
    (hc1 : ∀ hvs1, hvs1.length = slotsSym₁.length →
      concreteProjMut (GF := GF) γt r slotsSym₁ hvs1 ⊢
        absProjMutOutputs γt S_sym ps₁
          (flattenDataValsToTys (slotsSym₁.map fun q => giveBackDataTy [r] q.1)
            ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs1))
    {hvs : List DataVal} (hlen : hvs.length = (slotsSym₀ ++ slotsSym₁).length) :
    concreteProjMut (GF := GF) γt r (slotsSym₀ ++ slotsSym₁) hvs ⊢
      absProjMutOutputs γt S_sym (ps₀ ++ ps₁)
        (flattenDataValsToTys ((slotsSym₀ ++ slotsSym₁).map fun q => giveBackDataTy [r] q.1)
          (((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs) := by
  have hlen_split : hvs.length = slotsSym₀.length + slotsSym₁.length := by simpa using hlen
  iintro Hc
  icases (concreteProjMut_append slotsSym₀ slotsSym₁ hvs).mp $$ Hc with ⟨Hc0, Hc1⟩
  icases concreteProjMut_tyMatchesFlatten_dag slotsSym₀ (hm := hm₀) (hvs.take slotsSym₀.length) $$ Hc0 with
    ⟨%hm_d0, Hc0'⟩
  have hsplit : hvs = hvs.take slotsSym₀.length ++ hvs.drop slotsSym₀.length :=
    (List.take_append_drop _ _).symm
  obtain ⟨hflat, hlen0⟩ := FlattenTargetMatchList.flatten_append
    (ss₁ := slotsSym₁.map fun q => giveBackDataTy [r] q.1)
    (ts₁ := (ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)
    (dvs₁ := hvs.drop slotsSym₀.length) hm_d0
  simp only [List.map_map, Function.comp_def] at hflat hlen0
  have hflat' :
      flattenDataValsToTys ((slotsSym₀ ++ slotsSym₁).map fun q => giveBackDataTy [r] q.1)
        (((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs =
      flattenDataValsToTys (slotsSym₀.map fun q => giveBackDataTy [r] q.1)
        ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) (hvs.take slotsSym₀.length) ++
      flattenDataValsToTys (slotsSym₁.map fun q => giveBackDataTy [r] q.1)
        ((ps₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) (hvs.drop slotsSym₀.length) := by
    conv => lhs; rw [hsplit]
    simpa only [List.map_append, List.filterMap_append] using hflat
  rw [hflat']
  have hl0 : (flattenDataValsToTys (slotsSym₀.map fun q => giveBackDataTy [r] q.1)
      ((ps₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)
      (hvs.take slotsSym₀.length)).length = (ps₀.filterMap AbsProj.projBorrowsSlotData?).length := by
    simpa [List.length_map] using hlen0
  have hlen_t : (hvs.take slotsSym₀.length).length = slotsSym₀.length := by simp [hlen_split]
  have hlen_d : (hvs.drop slotsSym₀.length).length = slotsSym₁.length := by simp [hlen_split]
  iapply (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
    (ps₀ := ps₀) (ps₁ := ps₁) hl0).mpr
  isplitl [Hc0']
  · iapply (hc0 (hvs.take slotsSym₀.length) hlen_t); iexact Hc0'
  · iapply (hc1 (hvs.drop slotsSym₀.length) hlen_d); iexact Hc1

/-- Extract concrete nested inner mutable-borrow projector slots from `(τ, v, v_llbc)`. -/
def llbcDagParamMutSlotsConcrete (r : RegionVar) :
    Ty → Val → LLBC.Val → List (Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair v₀_llbc v₁_llbc =>
      llbcDagParamMutSlotsConcrete r τ₀ v₀ v₀_llbc ++ llbcDagParamMutSlotsConcrete r τ₁ v₁ v₁_llbc
  | .refMut ρ' τ_in, .borrowMut _ v_in, .borrowMut _ v_in_llbc =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        if (giveBackDataTyDag? [r] τ_in).isSome && subHasConcreteMutAtDag r v_in τ_in then
          [(τ_in, v_in_llbc)]
        else []
      else []
  | _, _, _ => []

/-- Extract symbolic nested inner mutable-borrow projector slots from `(τ, v, v_llbc)`. -/
def llbcDagParamMutSlotsSym (r : RegionVar) :
    Ty → Val → LLBC.Val → List (Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair v₀_llbc v₁_llbc =>
      llbcDagParamMutSlotsSym r τ₀ v₀ v₀_llbc ++ llbcDagParamMutSlotsSym r τ₁ v₁ v₁_llbc
  | .refMut ρ' τ_in, .borrowMut _ v_in, .borrowMut _ v_in_llbc =>
      if ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r then
        if (giveBackDataTyDag? [r] τ_in).isSome && subHasSymMutAtDag r v_in τ_in then
          [(τ_in, v_in_llbc)]
        else []
      else []
  | _, _, _ => []

private theorem giveBackDataTy?_singleton_eq_none_of_containsRegion_false_dag {r : RegionVar}
    {τ : Ty} (h : τ.containsRegion r = Bool.false) : giveBackDataTy? [r] τ = none :=
  giveBackDataTy?_eq_none_of_containsAnyRegion_false (R := [r]) (by simp [Ty.containsAnyRegion, h])

private theorem subHasMutAtDag_false_of_giveBack_none {r : RegionVar} :
    ∀ (v : Val) (τ : Ty), giveBackDataTy? [r] τ = none →
      subHasConcreteMutAtDag r v τ = Bool.false ∧ subHasSymMutAtDag r v τ = Bool.false := by
  intro v τ hg
  induction v generalizing τ with
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      unfold giveBackDataTy? combinePairBackTy at hg
      cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
        rw [hga, hgb] at hg <;> try cases hg
      obtain ⟨hc0, hs0⟩ := ih₀ τ₀ hga
      obtain ⟨hc1, hs1⟩ := ih₁ τ₁ hgb
      exact ⟨by simp [subHasConcreteMutAtDag, hc0, hc1], by simp [subHasSymMutAtDag, hs0, hs1]⟩
    | _ => simp [subHasConcreteMutAtDag, subHasSymMutAtDag, giveBackDataTyDag?, hg]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ τ_in =>
      dsimp only [giveBackDataTy?] at hg
      by_cases hr : ρ = r
      · subst hr; simp at hg
      · have hnc : ([r].contains ρ) = Bool.false := by simp [hr]
        simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hg
        obtain ⟨hc, hs⟩ := ih τ_in hg
        have hbeq : (ρ == r) = Bool.false := beq_false_of_ne hr
        exact ⟨by simp [subHasConcreteMutAtDag, hbeq, hc], by simp [subHasSymMutAtDag, hbeq, hs]⟩
    | _ => simp [subHasConcreteMutAtDag, subHasSymMutAtDag, giveBackDataTyDag?, hg]
  | symB _ _ => simp [subHasConcreteMutAtDag, subHasSymMutAtDag, giveBackDataTyDag?, hg]
  | lit _ | rawPtr _ _ _ | left _ _ | right _ _ | bot _ | loanMut _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [subHasConcreteMutAtDag, subHasSymMutAtDag, giveBackDataTyDag?, hg]

private theorem projInputDag_noMutProjBorrows_of_giveBack_none {γt : LLBC.ThreadId} {Ω : State}
    {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      giveBackDataTy? [r] τ = none →
      projs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
      ((emp : IProp GF) ⊢ absProjMutOutputs γt S_sym projs []) := by
  intro allowAny v τ dir nest projs pipe hpi hg
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ => exact ⟨rfl, .rfl⟩
  | sharedNested _ hunf _ _ _ ih =>
    exact ih (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
      (hasMutBorrows_false_of_canUnfoldShared_dag hunf))
  | @pair _ _ _ _ _ _ _ _ _ projs₀ projs₁ _ _ _ _ ih₀ ih₁ =>
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    obtain ⟨hf0, he0⟩ := ih₀ hga
    obtain ⟨hf1, he1⟩ := ih₁ hgb
    refine ⟨by simp [hf0, hf1], ?_⟩
    rw [← List.append_nil ([] : List DataVal)]
    exact (BI.emp_sep.mpr.trans (BI.sep_mono he0 he1)).trans
      (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
        (ps₀ := projs₀) (ps₁ := projs₁) (hvs₀ := []) (hvs₁ := []) (by simp [hf0])).mpr
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ _ _ _ _ ih =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg
    · exact ih hga
    · cases giveBackDataTy? [r] τ₁ <;> simp at hg
  | @sumRight _ _ _ τ₀ τ₁ _ _ _ _ _ _ _ ih =>
    unfold giveBackDataTy? at hg
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg
    · exact ih hgb
    · cases giveBackDataTy? [r] τ₀ <;> simp at hg
  | «mut» _ => simp [giveBackDataTy?] at hg
  | @mutNested _ _ _ ρ' _ _ _ _ _ _ _ _ _ ih =>
    dsimp only [giveBackDataTy?] at hg
    split at hg
    · simp at hg
    · rename_i hnc
      have hne : r ≠ ρ' := fun h => by subst h; simp at hnc
      have hbeq : (r == ρ') = Bool.false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hg
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    refine ⟨by simp [AbsProj.projBorrowsSlotData?, hg], ?_⟩
    dsimp only [absProjMutOutputs]; rw [hg]

private theorem projInputDag_dir_eq_nil_of_giveBack_none {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      giveBackDataTy? [r] τ = none →
      (dir ++ nest).flatMap activeBorrowMutTys = [] := by
  intro allowAny v τ dir nest projs pipe hpi hg
  induction hpi with
  | ignore _ | shared _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => rfl
  | @sharedOpaque _ _ ρ_b _ _ _ _ _ _ _ => by_cases hr : r == ρ_b <;> simp [hr, activeBorrowMutTys]
  | @sharedNested _ ℓ ρ_b _ τ_in' _ _ _ _ _ _ hunf _ _ _ ih =>
    have h0 := ih (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
      (hasMutBorrows_false_of_canUnfoldShared_dag hunf))
    rw [List.append_assoc, List.flatMap_append]
    have h1 : (if r == ρ_b then [Val.borrowShr ℓ τ_in'] else []).flatMap activeBorrowMutTys = [] := by
      split <;> rfl
    rw [List.flatMap_append, h1, List.nil_append, ← List.flatMap_append, h0]
  | pair _ _ ih₀ ih₁ =>
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    have hl0 := ih₀ hga; have hl1 := ih₁ hgb
    simp only [List.flatMap_append, List.append_eq_nil_iff] at hl0 hl1 ⊢
    exact ⟨⟨hl0.1, hl1.1⟩, ⟨hl0.2, hl1.2⟩⟩
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ _ _ _ _ ih =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg
    · exact ih hga
    · cases giveBackDataTy? [r] τ₁ <;> simp at hg
  | @sumRight _ _ _ τ₀ τ₁ _ _ _ _ _ _ _ ih =>
    unfold giveBackDataTy? at hg
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg
    · exact ih hgb
    · cases giveBackDataTy? [r] τ₀ <;> simp at hg
  | «mut» _ => simp [giveBackDataTy?] at hg
  | @mutNested _ _ _ ρ' _ _ _ _ _ _ _ _ _ ih =>
    dsimp only [giveBackDataTy?] at hg
    split at hg
    · simp at hg
    · rename_i hnc
      have hne : r ≠ ρ' := fun h => by subst h; simp at hnc
      have hbeq : (r == ρ') = Bool.false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih hg

private theorem projInputDag_dir_activeBorrowMutTys_nil_of_allowAny_true {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      allowAny = Bool.true →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      dir.flatMap activeBorrowMutTys = [] := by
  intro allowAny v τ dir nest projs pipe ha hpi
  induction hpi with
  | ignore _ | shared _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => rfl
  | @sharedOpaque _ _ ρ_b _ _ _ _ _ _ _ => by_cases hr : r == ρ_b <;> simp [hr, activeBorrowMutTys]
  | @sharedNested _ ℓ ρ_b _ τ_in' _ _ _ _ _ _ hunf _ _ hinner =>
    have h0 := projInputDag_dir_eq_nil_of_giveBack_none hinner
      (giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
        (hasMutBorrows_false_of_canUnfoldShared_dag hunf))
    rw [List.flatMap_append] at h0 ⊢
    have h1 : (if r == ρ_b then [Val.borrowShr ℓ τ_in'] else []).flatMap activeBorrowMutTys = [] := by
      split <;> rfl
    rw [h1, List.nil_append, (List.append_eq_nil_iff.mp h0).1]
  | pair _ _ ih₀ ih₁ => simp only [List.flatMap_append, ih₀ ha, ih₁ ha, List.nil_append]
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih ha
  | «mut» _ => subst ha; rfl
  | mutNested _ _ _ _ => subst ha; simp

private theorem projInputDag_isNested_eq_nil_of_hasNestedMutDag_false {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      allowAny = Bool.false →
      τ.hasNestedMutDag = Bool.false →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      nest = [] ∧ pipe = [] := by
  intro allowAny v τ dir nest projs pipe ha hnn hpi
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    exact ⟨rfl, rfl⟩
  | «mut» _ => subst ha; exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hnn
    obtain ⟨n0, p0⟩ := ih₀ ha hnn.1; obtain ⟨n1, p1⟩ := ih₁ ha hnn.2; simp [n0, n1, p0, p1]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hnn; exact ih ha hnn.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hnn; exact ih ha hnn.2
  | sharedNested _ hunf _ _ _ ih =>
    exact ih rfl (hasNestedMutDag_false_of_canUnfoldShared_dag hunf)
  | mutNested hbor hshape _ _ => simp [Ty.hasNestedMutDag, hbor, hshape] at hnn

private theorem llbcDagParamMutSlotsAt_eq_nil_of_hasNestedMutDag_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasNestedMutDag = Bool.false → llbcDagParamMutSlotsAt r τ v = [] := by
  intro τ v h
  induction τ generalizing v with
  | pair _ _ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at h
      simp [llbcDagParamMutSlotsAt, ih₀ h.1, ih₁ h.2]
    | _ => rfl
  | refMut _ _ _ =>
    cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with h1 | h1 <;> simp [llbcDagParamMutSlotsAt, h1]
    | _ => rfl
  | _ => rfl

private theorem llbcDagPendingLoansAt_eq_nil_of_hasNestedMutDag_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasNestedMutDag = Bool.false → llbcDagPendingLoansAt r τ v = [] := by
  intro τ v h
  induction τ generalizing v with
  | pair _ _ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at h
      simp [llbcDagPendingLoansAt, ih₀ h.1, ih₁ h.2]
    | _ => rfl
  | refMut _ _ _ =>
    cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with h1 | h1 <;> simp [llbcDagPendingLoansAt, h1]
    | _ => rfl
  | _ => rfl

private theorem projInputDag_inner_mutProj_match_gen {γt : LLBC.ThreadId} {Ω : State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v_in : Val} {τ_in : Ty} {v_in_llbc : LLBC.Val}
      {innerDir innerNest : List Val} {innerProjs pipeInner : List AbsProj},
      allowAny = Bool.true →
      WellTypedArgDag Ω regions allowAny v_in τ_in →
      WellTypedArgLLBCFacts L S_sym τ_in v_in v_in_llbc →
      τ_in.nestedMutShapeOk = Bool.true →
      τ_in.noNestedMutInSumDag = Bool.true →
      τ_in.nestedPairCleanAtDag r = Bool.true →
      (!(subHasConcreteMutAtDag r v_in τ_in && subHasSymMutAtDag r v_in τ_in)) = Bool.true →
      ProjInputDag Ω r allowAny v_in τ_in innerDir innerNest innerProjs pipeInner →
      (giveBackDataTy? [r] τ_in = none →
        subHasConcreteMutAtDag r v_in τ_in = Bool.false ∧
        subHasSymMutAtDag r v_in τ_in = Bool.false ∧
        (innerDir ++ innerNest).flatMap activeBorrowMutTys = [] ∧
        innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
        ((emp : IProp GF) ⊢ absProjMutOutputs γt S_sym innerProjs [])) ∧
      (∀ dty : DataTy, giveBackDataTy? [r] τ_in = some dty →
        (subHasConcreteMutAtDag r v_in τ_in = Bool.true ∧
         subHasSymMutAtDag r v_in τ_in = Bool.false ∧
         innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
         ((emp : IProp GF) ⊢ absProjMutOutputs γt S_sym innerProjs []) ∧
         (innerDir ++ innerNest).flatMap activeBorrowMutTys ≠ [] ∧
         TyFlattenTargetMatchDag r τ_in
           (((innerDir ++ innerNest).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
         ∀ (ctx : NestedResCtx GF),
           (∀ p ∈ (innerDir ++ innerNest).flatMap activeBorrowMutTys,
             isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx.resBor p.1 v shr) →
           ∀ hv : DataVal,
             ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
               absMutBorrowOutputsNested γt L ctx ((innerDir ++ innerNest).flatMap activeBorrowMutTys)
                 (flattenDataValToTys dty
                   (((innerDir ++ innerNest).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hv).1) ∨
        (subHasConcreteMutAtDag r v_in τ_in = Bool.false ∧
         subHasSymMutAtDag r v_in τ_in = Bool.true ∧
         (innerDir ++ innerNest).flatMap activeBorrowMutTys = [] ∧
         innerProjs.filterMap AbsProj.projBorrowsSlotData? ≠ [] ∧
         TyFlattenTargetMatchDag r τ_in
           ((innerProjs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
         ∀ hv : DataVal,
           ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
             absProjMutOutputs γt S_sym innerProjs
               (flattenDataValToTys dty
                 ((innerProjs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1)) := by
  intro allowAny v_in τ_in v_in_llbc innerDir innerNest innerProjs pipeInner ha hwt hfacts hshape hnsum hclean hnoMix hpi
  induction hpi generalizing v_in_llbc with
  | ignore hnoReg =>
    have hg : giveBackDataTy? [r] _ = none := giveBackDataTy?_singleton_eq_none_of_containsRegion_false_dag hnoReg
    obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hg
    exact ⟨fun _ => ⟨hc, hs, rfl, rfl, .rfl⟩, fun _ h => by rw [hg] at h; cases h⟩
  | @pair allowAny' v₀ v₁ τ₀ τ₁ dir₀ dir₁ nest₀ nest₁ projs₀ projs₁ pipe₀ pipe₁ hpi₀ hpi₁ ih₀ ih₁ =>
    cases hwt with
    | symbolic hnb hp _ _ =>
      have hg : giveBackDataTy? [r] (.pair τ₀ τ₁) = none := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
      obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hg
      obtain ⟨hd, hn, hpr, _⟩ := projInputDag_isPlainVal_eq_nil hnb hp (.pair hpi₀ hpi₁)
      refine ⟨fun _ => ⟨hc, hs, by simp [hd, hn], by simp [hpr], by simp [hpr]; exact .rfl⟩,
        fun _ h => by rw [hg] at h; cases h⟩
    | pair hw₀ hw₁ =>
      rcases hfacts with ⟨v₀_l, v₁_l, rfl, hf₀, hf₁⟩
      simp only [Ty.nestedMutShapeOk, Ty.noNestedMutInSumDag, Ty.nestedPairCleanAtDag, Bool.and_eq_true] at hshape hnsum hclean
      have hmix0 : (!(subHasConcreteMutAtDag r v₀ τ₀ && subHasSymMutAtDag r v₀ τ₀)) = Bool.true := by
        cases hc0 : subHasConcreteMutAtDag r v₀ τ₀ <;> cases hs0 : subHasSymMutAtDag r v₀ τ₀ <;> simp_all [subHasConcreteMutAtDag, subHasSymMutAtDag]
      have hmix1 : (!(subHasConcreteMutAtDag r v₁ τ₁ && subHasSymMutAtDag r v₁ τ₁)) = Bool.true := by
        cases hc1 : subHasConcreteMutAtDag r v₁ τ₁ <;> cases hs1 : subHasSymMutAtDag r v₁ τ₁ <;> simp_all [subHasConcreteMutAtDag, subHasSymMutAtDag]
      obtain ⟨hn0, hs0⟩ := ih₀ ha hw₀ hf₀ hshape.1 hnsum.1 hclean.1 hmix0
      obtain ⟨hn1, hs1⟩ := ih₁ ha hw₁ hf₁ hshape.2 hnsum.2 hclean.2 hmix1
      have hd0_nil : dir₀.flatMap activeBorrowMutTys = [] :=
        projInputDag_dir_activeBorrowMutTys_nil_of_allowAny_true ha hpi₀
      have hd1_nil : dir₁.flatMap activeBorrowMutTys = [] :=
        projInputDag_dir_activeBorrowMutTys_nil_of_allowAny_true ha hpi₁
      have hd_app : ((dir₀ ++ dir₁) ++ (nest₀ ++ nest₁)).flatMap activeBorrowMutTys =
          (dir₀ ++ nest₀).flatMap activeBorrowMutTys ++ (dir₁ ++ nest₁).flatMap activeBorrowMutTys := by
        simp only [List.flatMap_append, hd0_nil, hd1_nil, List.nil_append]
      constructor
      · intro hg
        unfold giveBackDataTy? combinePairBackTy at hg
        cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        obtain ⟨c0, s0, d0, p0, e0⟩ := hn0 hga
        obtain ⟨c1, s1, d1, p1, e1⟩ := hn1 hgb
        refine ⟨by simp [subHasConcreteMutAtDag, c0, c1], by simp [subHasSymMutAtDag, s0, s1],
          by rw [hd_app, d0, d1]; rfl, by simp [p0, p1], ?_⟩
        rw [← List.append_nil ([] : List DataVal)]
        exact (BI.emp_sep.mpr.trans (BI.sep_mono e0 e1)).trans
          (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
            (ps₀ := projs₀) (ps₁ := projs₁) (hvs₀ := []) (hvs₁ := []) (by simp [p0])).mpr
      · intro dty hg
        cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁
        · simp [giveBackDataTy?, combinePairBackTy, hga, hgb] at hg
        · rename_i d1
          have hd_eq : dty = d1 := by simp [giveBackDataTy?, combinePairBackTy, hga, hgb] at hg; exact hg.symm
          subst hd_eq
          obtain ⟨c0, s0, d0, p0, e0⟩ := hn0 hga
          rcases hs1 dty hgb with ⟨c1, s1, p1, e1, dne1, htf1, hpr1⟩ | ⟨c1, s1, d1_n, p1, htf1, hpr1⟩
          · refine .inl ⟨by simp [subHasConcreteMutAtDag, c0, c1], by simp [subHasSymMutAtDag, s0, s1],
              by simp [p0, p1], ?_, by rw [hd_app, d0, List.nil_append]; exact dne1,
              by rw [hd_app, d0, List.nil_append]; exact .pairRight hga (by simp [hgb]) htf1,
              fun ctx hres hv => ?_⟩
            · rw [← List.append_nil ([] : List DataVal)]
              exact (BI.emp_sep.mpr.trans (BI.sep_mono e0 e1)).trans
                (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                  (ps₀ := projs₀) (ps₁ := projs₁) (hvs₀ := []) (hvs₁ := []) (by simp [p0])).mpr
            · simp only [hd_app, d0, List.nil_append]
              have hres1 : ∀ p ∈ (dir₁ ++ nest₁).flatMap activeBorrowMutTys,
                  isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx.resBor p.1 v shr :=
                fun p hp => hres p (by rw [hd_app, d0, List.nil_append]; exact hp)
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hpr1 ctx hres1 hv
          · refine .inr ⟨by simp [subHasConcreteMutAtDag, c0, c1], by simp [subHasSymMutAtDag, s0, s1],
              by rw [hd_app, d0, d1_n]; rfl, by simp [p1],
              by simp only [List.filterMap_append, p0, List.nil_append]
                 exact .pairRight hga (by simp [hgb]) htf1,
              fun hv => ?_⟩
            simp only [List.filterMap_append, p0, List.nil_append]
            dsimp only [ProjResMut]; rw [hga, hgb]
            iintro H1
            icases hpr1 hv $$ H1 with Hout1
            have hstep : absProjMutOutputs (GF := GF) γt S_sym projs₀ [] ∗
                absProjMutOutputs γt S_sym projs₁
                  (flattenDataValToTys dty
                    ((projs₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1 ⊢
                absProjMutOutputs γt S_sym (projs₀ ++ projs₁)
                  (flattenDataValToTys dty
                    ((projs₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1 :=
              (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := projs₀) (ps₁ := projs₁) (hvs₀ := [])
                (hvs₁ := (flattenDataValToTys dty
                  ((projs₁.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1)
                (by simp [p0])).mpr
            iapply hstep
            isplitl []; · iapply e0; ipureintro; trivial
            · iexact Hout1
        · rename_i d0
          have hd_eq : dty = d0 := by simp [giveBackDataTy?, combinePairBackTy, hga, hgb] at hg; exact hg.symm
          subst hd_eq
          obtain ⟨c1, s1, d1, p1, e1⟩ := hn1 hgb
          rcases hs0 dty hga with ⟨c0, s0, p0, e0, dne0, htf0, hpr0⟩ | ⟨c0, s0, d0_n, p0, htf0, hpr0⟩
          · refine .inl ⟨by simp [subHasConcreteMutAtDag, c0, c1], by simp [subHasSymMutAtDag, s0, s1],
              by simp [p0, p1], ?_, by rw [hd_app, d1, List.append_nil]; exact dne0,
              by rw [hd_app, d1, List.append_nil]; exact .pairLeft (by simp [hga]) hgb htf0,
              fun ctx hres hv => ?_⟩
            · rw [← List.append_nil ([] : List DataVal)]
              exact (BI.emp_sep.mpr.trans (BI.sep_mono e0 e1)).trans
                (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                  (ps₀ := projs₀) (ps₁ := projs₁) (hvs₀ := []) (hvs₁ := []) (by simp [p0])).mpr
            · simp only [hd_app, d1, List.append_nil]
              have hres0 : ∀ p ∈ (dir₀ ++ nest₀).flatMap activeBorrowMutTys,
                  isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx.resBor p.1 v shr :=
                fun p hp => hres p (by rw [hd_app, d1, List.append_nil]; exact hp)
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hpr0 ctx hres0 hv
          · refine .inr ⟨by simp [subHasConcreteMutAtDag, c0, c1], by simp [subHasSymMutAtDag, s0, s1],
              by rw [hd_app, d0_n, d1]; rfl, by simp [p0],
              by simp only [List.filterMap_append, p1, List.append_nil]
                 exact .pairLeft (by simp [hga]) hgb htf0,
              fun hv => ?_⟩
            simp only [List.filterMap_append, p1, List.append_nil]
            dsimp only [ProjResMut]; rw [hga, hgb]
            iintro H0
            icases projResMut_tyMatchesFlatten_dag (hm := htf0) v₀_l hv $$ H0 with ⟨%hm0, H0'⟩
            have hgd0 : giveBackDataTy [r] τ₀ = dty := by dsimp only [giveBackDataTy]; rw [hga]; rfl
            let hvs₀ := (flattenDataValToTys dty
              ((projs₀.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hv).1
            have hlen0 : hvs₀.length = (projs₀.filterMap AbsProj.projBorrowsSlotData?).length := by
              simpa [hvs₀, List.length_map] using
                (FlattenTargetMatch.flatten_append (hm := hgd0 ▸ htf0.toData) (rest := [])
                  (DataValMatchesFlatten_cast (hm' := hgd0 ▸ htf0.toData) hgd0 hm0)).2
            icases hpr0 hv $$ H0' with Hout0
            have hstep : absProjMutOutputs (GF := GF) γt S_sym projs₀ hvs₀ ∗
                absProjMutOutputs γt S_sym projs₁ [] ⊢
                absProjMutOutputs γt S_sym (projs₀ ++ projs₁) hvs₀ := by
              simpa [List.append_nil] using (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := projs₀) (ps₁ := projs₁) (hvs₀ := hvs₀) (hvs₁ := []) hlen0).mpr
            iapply hstep
            isplitl [Hout0]; · iexact Hout0
            · iapply e1; ipureintro; trivial
        · rename_i d0 d1
          have hd_eq : dty = .pair d0 d1 := by simp [giveBackDataTy?, combinePairBackTy, hga, hgb] at hg; exact hg.symm
          subst hd_eq
          rcases hs0 d0 hga with ⟨c0, s0, p0, e0, dne0, htf0, hpr0⟩ | ⟨c0, s0, d0_n, p0, htf0, hpr0⟩
          · rcases hs1 d1 hgb with ⟨c1, s1, p1, e1, dne1, htf1, hpr1⟩ | ⟨c1, s1, d1_n, p1, htf1, hpr1⟩
            · refine .inl ⟨by simp [subHasConcreteMutAtDag, c0, c1], by simp [subHasSymMutAtDag, s0, s1],
                by simp [p0, p1], ?_, ?_, ?_, fun ctx hres hv => ?_⟩
              · rw [← List.append_nil ([] : List DataVal)]
                exact (BI.emp_sep.mpr.trans (BI.sep_mono e0 e1)).trans
                  (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                    (ps₀ := projs₀) (ps₁ := projs₁) (hvs₀ := []) (hvs₁ := []) (by simp [p0])).mpr
              · rw [hd_app]; intro h_emp; exact dne0 (List.append_eq_nil_iff.mp h_emp).1
              · rw [hd_app, List.map_append]; exact .pair (by simp [hga]) (by simp [hgb]) htf0 htf1
              · cases hv with
                | pair gb0 gb1 =>
                  have hgd0 : giveBackDataTy [r] τ₀ = d0 := by dsimp only [giveBackDataTy]; rw [hga]; rfl
                  have hgd1 : giveBackDataTy [r] τ₁ = d1 := by dsimp only [giveBackDataTy]; rw [hgb]; rfl
                  rw [hd_app, List.map_append]
                  dsimp only [ProjResMut]; rw [hga, hgb]
                  iintro ⟨H0, H1⟩
                  icases projResMut_tyMatchesFlatten_dag (hm := htf0) v₀_l gb0 $$ H0 with ⟨%hm0, H0'⟩
                  icases projResMut_tyMatchesFlatten_dag (hm := htf1) v₁_l gb1 $$ H1 with ⟨%hm1, H1'⟩
                  obtain ⟨hflat, hl0, hl1⟩ := flattenDataValToTys_pair_of_match
                    (hm₀ := hgd0 ▸ htf0.toData) (hm₁ := hgd1 ▸ htf1.toData)
                    (DataValMatchesFlatten_cast (hm' := hgd0 ▸ htf0.toData) hgd0 hm0)
                    (DataValMatchesFlatten_cast (hm' := hgd1 ▸ htf1.toData) hgd1 hm1)
                  simp only [List.length_map] at hl0 hl1
                  rw [hflat]
                  have htot : ((flattenDataValToTys d0
                        (((dir₀ ++ nest₀).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) gb0).1 ++
                      (flattenDataValToTys d1
                        (((dir₁ ++ nest₁).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) gb1).1).length =
                      ((dir₀ ++ nest₀).flatMap activeBorrowMutTys).length +
                        ((dir₁ ++ nest₁).flatMap activeBorrowMutTys).length := by
                    rw [List.length_append, hl0, hl1]
                  iapply (absMutBorrowOutputsNested_append_dag (GF := GF) (γt := γt) (L := L) (ctx := ctx)
                    (slots₀ := (dir₀ ++ nest₀).flatMap activeBorrowMutTys)
                    (slots₁ := (dir₁ ++ nest₁).flatMap activeBorrowMutTys) htot).mpr
                  rw [List.take_left' hl0, List.drop_left' hl0]
                  isplitl [H0']
                  · iapply (hpr0 ctx (fun p hp => hres p (by rw [hd_app]; exact List.mem_append_left _ hp)) gb0)
                    iexact H0'
                  · iapply (hpr1 ctx (fun p hp => hres p (by rw [hd_app]; exact List.mem_append_right _ hp)) gb1)
                    iexact H1'
                | _ => dsimp only [ProjResMut]; rw [hga, hgb]; iintro Hfalse; iexfalso; iexact Hfalse
            · exfalso; simp [subHasConcreteMutAtDag, subHasSymMutAtDag, c0, s1] at hnoMix
          · rcases hs1 d1 hgb with ⟨c1, s1, _, _, _, _, _⟩ | ⟨c1, s1, d1_n, p1, htf1, hpr1⟩
            · exfalso; simp [subHasConcreteMutAtDag, subHasSymMutAtDag, c1, s0] at hnoMix
            · refine .inr ⟨by simp [subHasConcreteMutAtDag, c0, c1], by simp [subHasSymMutAtDag, s0, s1],
                by rw [hd_app, d0_n, d1_n]; rfl, by simp [p0, p1],
                by simp only [List.filterMap_append, List.map_append]; exact .pair (by simp [hga]) (by simp [hgb]) htf0 htf1,
                fun hv => ?_⟩
              cases hv with
              | pair gb0 gb1 =>
                have hgd0 : giveBackDataTy [r] τ₀ = d0 := by dsimp only [giveBackDataTy]; rw [hga]; rfl
                have hgd1 : giveBackDataTy [r] τ₁ = d1 := by dsimp only [giveBackDataTy]; rw [hgb]; rfl
                simp only [List.filterMap_append, List.map_append]
                dsimp only [ProjResMut]; rw [hga, hgb]
                iintro ⟨H0, H1⟩
                icases projResMut_tyMatchesFlatten_dag (hm := htf0) v₀_l gb0 $$ H0 with ⟨%hm0, H0'⟩
                icases projResMut_tyMatchesFlatten_dag (hm := htf1) v₁_l gb1 $$ H1 with ⟨%hm1, H1'⟩
                obtain ⟨hflat, hl0, _⟩ := flattenDataValToTys_pair_of_match
                  (hm₀ := hgd0 ▸ htf0.toData) (hm₁ := hgd1 ▸ htf1.toData)
                  (DataValMatchesFlatten_cast (hm' := hgd0 ▸ htf0.toData) hgd0 hm0)
                  (DataValMatchesFlatten_cast (hm' := hgd1 ▸ htf1.toData) hgd1 hm1)
                simp only [List.length_map] at hl0
                rw [hflat]
                iapply (absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                  (ps₀ := projs₀) (ps₁ := projs₁) hl0).mpr
                isplitl [H0']
                · iapply (hpr0 gb0); iexact H0'
                · iapply (hpr1 gb1); iexact H1'
              | _ => dsimp only [ProjResMut]; rw [hga, hgb]; iintro Hfalse; iexfalso; iexact Hfalse
  | @shared allowAny' ℓ τ hnb =>
    have hg : giveBackDataTy? [r] (.ref r τ) = none := rfl
    obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hg
    exact ⟨fun _ => ⟨hc, hs, rfl, rfl, .rfl⟩, fun _ h => by cases h⟩
  | @sharedOpaque allowAny' ℓ ρ_b τ_b τ_in' hmem hflat hbor heq hnoTop =>
    have hg : giveBackDataTy? [r] (.ref ρ_b τ_in') = none := rfl
    obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hg
    exact ⟨fun _ => ⟨hc, hs, by by_cases hr : r == ρ_b <;> simp [hr, activeBorrowMutTys], rfl, .rfl⟩,
      fun _ h => by cases h⟩
  | @sharedNested allowAny' ℓ ρ_b τ_b τ_in' v_shr dir_in nest_in projs_in pipe_in hbor hunf heq hfind hinner _ =>
    have hg : giveBackDataTy? [r] (.ref ρ_b τ_in') = none := rfl
    obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hg
    have hpi' : ProjInputDag Ω r allowAny' (.borrowShr ℓ τ_b) (.ref ρ_b τ_in')
        ((if r == ρ_b then [.borrowShr ℓ τ_in'] else []) ++ dir_in) nest_in projs_in pipe_in :=
      .sharedNested hbor hunf heq hfind hinner
    obtain ⟨hp_nil, he_emp⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt) (S_sym := S_sym) hpi' hg
    have hd_nil := projInputDag_dir_eq_nil_of_giveBack_none hpi' hg
    exact ⟨fun _ => ⟨hc, hs, hd_nil, hp_nil, he_emp⟩, fun _ h => by cases h⟩
  | @sumLeft allowAny' v_s τ₁' τ₀ τ₁ dir_s nest_s projs_s pipe_s hinner heq₁ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hg
    have hpi' : ProjInputDag Ω r allowAny' (.left v_s τ₁') (.sum τ₀ τ₁) dir_s nest_s projs_s pipe_s :=
      .sumLeft hinner heq₁ hnm
    obtain ⟨hp_nil, he_emp⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt) (S_sym := S_sym) hpi' hg
    have hd_nil := projInputDag_dir_eq_nil_of_giveBack_none hpi' hg
    exact ⟨fun _ => ⟨hc, hs, hd_nil, hp_nil, he_emp⟩, fun _ h => by rw [hg] at h; cases h⟩
  | @sumRight allowAny' v_s τ₀' τ₀ τ₁ dir_s nest_s projs_s pipe_s hinner heq₀ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hg
    have hpi' : ProjInputDag Ω r allowAny' (.right v_s τ₀') (.sum τ₀ τ₁) dir_s nest_s projs_s pipe_s :=
      .sumRight hinner heq₀ hnm
    obtain ⟨hp_nil, he_emp⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt) (S_sym := S_sym) hpi' hg
    have hd_nil := projInputDag_dir_eq_nil_of_giveBack_none hpi' hg
    exact ⟨fun _ => ⟨hc, hs, hd_nil, hp_nil, he_emp⟩, fun _ h => by rw [hg] at h; cases h⟩
  | @«mut» allowAny' ℓ v_s τ hnb =>
    subst ha
    obtain ⟨v_l, rfl, _⟩ := hfacts
    constructor
    · intro h; simp [giveBackDataTy?] at h
    · intro dty hg
      have hd_eq : eraseTyData τ = dty := by
        simpa [giveBackDataTy?] using hg
      subst hd_eq
      have hgd : giveBackDataTy [r] (.refMut r τ) = eraseTyData τ := by
        dsimp only [giveBackDataTy]; rw [hg]; rfl
      have hcont : ([r].contains r) = Bool.true := by simp
      refine .inl ⟨by simp [subHasConcreteMutAtDag], by simp [subHasSymMutAtDag], rfl,
        (by dsimp only [absProjMutOutputs]; exact .rfl),
        (by simp [activeBorrowMutTys]), ?_, fun ctx hres hv => ?_⟩
      · simpa [activeBorrowMutTys, Val.ty, hgd] using TyFlattenTargetMatchDag.exact (r := r) (.refMut r τ)
      · simp only [↓reduceIte, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys, Val.ty, List.map_cons, List.map_nil]
        rw [flattenDataValToTys_self]
        dsimp only [ProjResMut, absMutBorrowOutputsNested]
        simp only [hcont, ↓reduceIte]
        by_cases htb : τ.hasBorrows = Bool.true
        · have hsh : τ.nestedMutShapeOk = Bool.true := by
            cases hwt with
            | symbolic hnb' _ _ _ => simp [Ty.hasBorrows] at hnb'
            | «mut» _ hnb' _ _ _ => rw [htb] at hnb'; cases hnb'
            | mutNested _ _ hsh' _ _ => exact hsh'
          have hnm : isNestedMutSlot τ = Bool.true := by simp [isNestedMutSlot, htb, hsh]
          simp only [htb, hnm, ↓reduceIte]
          iintro ⟨%v_in, %shr_in, Hpt, Htok, %hm⟩
          iapply BI.sep_emp.mpr
          iexists v_in, shr_in
          isplitl [Hpt]; · iexact Hpt
          isplitl [Htok]; · iexact Htok
          isplitl []
          · iapply (hres (ℓ, τ) (by simp [activeBorrowMutTys, Val.ty]) hnm v_in shr_in); ipureintro; trivial
          · ipureintro; exact hm
        · have htf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr htb
          have hnm : isNestedMutSlot τ = Bool.false := by simp [isNestedMutSlot, htf]
          simp only [htf, hnm, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%v_in, %hm, Hpt⟩
          iapply BI.sep_emp.mpr
          iexists v_in
          isplitl [Hpt]; · iexact Hpt
          · ipureintro; exact hm.2
  | @mutNested allowAny' ℓ v_s ρ' τ_in' innerDir' innerNest' innerProjs' _ hbor hshape_in hnoSelf hinner ih =>
    subst ha
    obtain ⟨v_l, rfl, hf_in⟩ := hfacts
    by_cases hrr : r == ρ'
    · have hr_eq : r = ρ' := beq_iff_eq.mp hrr
      subst hr_eq
      constructor
      · intro h; simp [giveBackDataTy?] at h
      · intro dty hg
        have hd_eq : eraseTyData τ_in' = dty := by simpa [giveBackDataTy?] using hg
        subst hd_eq
        have hgd : giveBackDataTy [r] (.refMut r τ_in') = eraseTyData τ_in' := by
          dsimp only [giveBackDataTy]; rw [hg]; rfl
        have hcont : ([r].contains r) = Bool.true := by simp
        refine .inl ⟨by simp [subHasConcreteMutAtDag], by simp [subHasSymMutAtDag],
          (by simp), (by simp only [beq_self_eq_true, ↓reduceIte, absProjMutOutputs]; exact .rfl),
          (by simp [activeBorrowMutTys]), ?_, fun ctx hres hv => ?_⟩
        · simpa [activeBorrowMutTys, Val.ty, hgd] using TyFlattenTargetMatchDag.exact (r := r) (.refMut r τ_in')
        · have hnm : isNestedMutSlot τ_in' = Bool.true := by
            simp [isNestedMutSlot, hbor, hshape_in]
          simp only [beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            activeBorrowMutTys, Val.ty, List.map_cons, List.map_nil]
          rw [flattenDataValToTys_self]
          dsimp only [ProjResMut, absMutBorrowOutputsNested]
          simp only [hcont, ↓reduceIte, hbor, hnm]
          iintro ⟨%v_in, %shr_in, Hpt, Htok, %hm⟩
          iapply BI.sep_emp.mpr
          iexists v_in, shr_in
          isplitl [Hpt]; · iexact Hpt
          isplitl [Htok]; · iexact Htok
          isplitl []
          · iapply (hres (ℓ, τ_in') (by simp [activeBorrowMutTys, Val.ty]) hnm v_in shr_in); ipureintro; trivial
          · ipureintro; exact hm
    · have hne : ρ' ≠ r := fun h => hrr (beq_iff_eq.mpr h.symm)
      have hrp : (ρ' == r) = Bool.false := beq_false_of_ne hne
      have hrr_f : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      have hnc : ([r].contains ρ') = Bool.false := by simp [hne]
      have hw_in : WellTypedArgDag Ω regions Bool.true v_s τ_in' := by
        cases hwt with
        | symbolic hnb _ _ _ => simp [Ty.hasBorrows] at hnb
        | «mut» _ hnb _ _ _ => rw [hbor] at hnb; cases hnb
        | mutNested _ _ _ _ hw => exact hw
      simp only [Ty.noNestedMutInSumDag, Ty.nestedPairCleanAtDag, Bool.and_eq_true] at hnsum hclean
      have hmix_in : (!(subHasConcreteMutAtDag r v_s τ_in' && subHasSymMutAtDag r v_s τ_in')) = Bool.true := by
        simpa [subHasConcreteMutAtDag, subHasSymMutAtDag, hrp] using hnoMix
      obtain ⟨hn_in, hs_in⟩ := ih rfl hw_in hf_in hshape_in hnsum.2 hclean hmix_in
      simp only [hrr_f, Bool.false_eq_true, ↓reduceIte, subHasConcreteMutAtDag, subHasSymMutAtDag, hrp]
      constructor
      · intro hg
        have hg_in : giveBackDataTy? [r] τ_in' = none := by
          simpa [giveBackDataTy?, hne] using hg
        exact hn_in hg_in
      · intro dty hg
        have hg_in : giveBackDataTy? [r] τ_in' = some dty := by
          simpa [giveBackDataTy?, hne] using hg
        rcases hs_in dty hg_in with ⟨c0, s0, p0, e0, dne0, htf0, hpr0⟩ | ⟨c0, s0, dn0, p0, htf0, hpr0⟩
        · refine .inl ⟨c0, s0, p0, e0, dne0, .refMut hne (by simp [hg_in]) htf0, fun ctx hres hv => ?_⟩
          dsimp only [ProjResMut]; simp only [hnc, Bool.false_eq_true, ↓reduceIte, hg_in]
          exact hpr0 ctx hres hv
        · refine .inr ⟨c0, s0, dn0, p0, .refMut hne (by simp [hg_in]) htf0, fun hv => ?_⟩
          dsimp only [ProjResMut]; simp only [hnc, Bool.false_eq_true, ↓reduceIte, hg_in]
          exact hpr0 hv
  | @symProj allowAny' σ τ_sv τ hreg hflat heq hhead hnoRef =>
    by_cases hgb : giveBackDataTy? [r] τ = none
    · obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hgb
      have hpi' : ProjInputDag Ω r allowAny' (.symB σ τ_sv) τ [] [] [.projBorrows σ τ [r]] [] :=
        .symProj hreg hflat heq hhead hnoRef
      obtain ⟨hp_nil, he_emp⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt) (S_sym := S_sym) hpi' hgb
      exact ⟨fun _ => ⟨hc, hs, rfl, hp_nil, he_emp⟩, fun _ h => by rw [hgb] at h; cases h⟩
    · constructor
      · intro h; exact absurd h hgb
      · intro dty hg
        have hgb_dag : (giveBackDataTyDag? [r] τ).isSome = Bool.true := by
          change (giveBackDataTy? [r] τ).isSome = Bool.true; simp [hg]
        have hgd : giveBackDataTy [r] τ = dty := by dsimp only [giveBackDataTy]; rw [hg]; rfl
        refine .inr ⟨by simp [subHasConcreteMutAtDag], by simp [subHasSymMutAtDag, hgb_dag], rfl,
          by simp [AbsProj.projBorrowsSlotData?, hg], ?_, fun hv => ?_⟩
        · simpa [AbsProj.projBorrowsSlotData?, hg, hgd] using TyFlattenTargetMatchDag.exact (r := r) τ
        · simp only [AbsProj.projBorrowsSlotData?, hg, Option.map_some, List.filterMap_cons,
            List.filterMap_nil, List.map_cons, List.map_nil]
          rw [flattenDataValToTys_self]
          dsimp only [absProjMutOutputs]; rw [hg]
          have hsym_facts : ∃ shrOrig hv_sb, S_sym σ = some (.owned v_in_llbc shrOrig) ∧
              SymShrTokMatch shrOrig (symShrLeaves τ_sv v_in_llbc hv_sb) := by
            cases τ <;> exact hfacts
          rcases hsym_facts with ⟨shrOrig, hv_sb, hS_s, _⟩
          dsimp only [projMutAtom]; rw [hS_s]
          exact BI.sep_emp.mpr
  | @symProjInner σ τ_sv τ hreg hshape_in heq hnoRef =>
    by_cases hgb : giveBackDataTy? [r] τ = none
    · obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none _ _ hgb
      have hpi' : ProjInputDag Ω r Bool.true (.symB σ τ_sv) τ [] [] [.projBorrows σ τ [r]] [] :=
        .symProjInner hreg hshape_in heq hnoRef
      obtain ⟨hp_nil, he_emp⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt) (S_sym := S_sym) hpi' hgb
      exact ⟨fun _ => ⟨hc, hs, rfl, hp_nil, he_emp⟩, fun _ h => by rw [hgb] at h; cases h⟩
    · constructor
      · intro h; exact absurd h hgb
      · intro dty hg
        have hgb_dag : (giveBackDataTyDag? [r] τ).isSome = Bool.true := by
          change (giveBackDataTy? [r] τ).isSome = Bool.true; simp [hg]
        have hgd : giveBackDataTy [r] τ = dty := by dsimp only [giveBackDataTy]; rw [hg]; rfl
        refine .inr ⟨by simp [subHasConcreteMutAtDag], by simp [subHasSymMutAtDag, hgb_dag], rfl,
          by simp [AbsProj.projBorrowsSlotData?, hg], ?_, fun hv => ?_⟩
        · simpa [AbsProj.projBorrowsSlotData?, hg, hgd] using TyFlattenTargetMatchDag.exact (r := r) τ
        · simp only [AbsProj.projBorrowsSlotData?, hg, Option.map_some, List.filterMap_cons,
            List.filterMap_nil, List.map_cons, List.map_nil]
          rw [flattenDataValToTys_self]
          dsimp only [absProjMutOutputs]; rw [hg]
          have hsym_facts : ∃ shrOrig hv_sb, S_sym σ = some (.owned v_in_llbc shrOrig) ∧
              SymShrTokMatch shrOrig (symShrLeaves τ_sv v_in_llbc hv_sb) := by
            cases τ <;> exact hfacts
          rcases hsym_facts with ⟨shrOrig, hv_sb, hS_s, _⟩
          dsimp only [projMutAtom]; rw [hS_s]
          exact BI.sep_emp.mpr

private theorem valHasConcreteNestedMutAtDag_false_of_hasNestedMutDag_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val), τ.hasNestedMutDag = Bool.false → valHasConcreteNestedMutAtDag r v τ = Bool.false := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hn; cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hn
      simp [valHasConcreteNestedMutAtDag, ih₀ v₀ hn.1, ih₁ v₁ hn.2]
    | _ => rfl
  | refMut ρ' τ_in _ =>
    intro v hn; cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
      rcases hn.1 with h | h <;> simp [valHasConcreteNestedMutAtDag, h]
    | _ => rfl
  | _ => intro v _; cases v <;> rfl

private theorem valHasSymNestedMutAtDag_false_of_hasNestedMutDag_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val), τ.hasNestedMutDag = Bool.false → valHasSymNestedMutAtDag r v τ = Bool.false := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hn; cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff] at hn
      simp [valHasSymNestedMutAtDag, ih₀ v₀ hn.1, ih₁ v₁ hn.2]
    | _ => rfl
  | refMut ρ' τ_in _ =>
    intro v hn; cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMutDag, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
      rcases hn.1 with h | h <;> simp [valHasSymNestedMutAtDag, h]
    | _ => rfl
  | _ => intro v _; cases v <;> rfl

private theorem llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      valHasConcreteNestedMutAtDag r v τ = Bool.false →
      llbcDagParamMutSlotsConcrete r τ v v_llbc = [] := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v v_llbc h; cases v with
    | pair v₀ v₁ =>
      cases v_llbc with
      | pair l₀ l₁ =>
        simp only [valHasConcreteNestedMutAtDag, Bool.or_eq_false_iff] at h
        simp [llbcDagParamMutSlotsConcrete, ih₀ v₀ l₀ h.1, ih₁ v₁ l₁ h.2]
      | _ => rfl
    | _ => rfl
  | refMut ρ' τ_in _ =>
    intro v v_llbc h; cases v with
    | borrowMut _ v_in =>
      cases v_llbc with
      | borrowMut _ l_in =>
        dsimp only [valHasConcreteNestedMutAtDag] at h
        dsimp only [llbcDagParamMutSlotsConcrete]
        split at h <;> rename_i hcond
        · simp only [hcond, ↓reduceIte]
          have hgb : (giveBackDataTyDag? [r] τ_in).isSome = Bool.false ∨
              subHasConcreteMutAtDag r v_in τ_in = Bool.false := by
            simp [h]
          cases hg : (giveBackDataTyDag? [r] τ_in).isSome <;> cases hc : subHasConcreteMutAtDag r v_in τ_in <;>
            simp [hg, hc] at hgb ⊢
        · simp [hcond]
      | _ => rfl
    | _ => rfl
  | _ => intro _ _ _; rfl

private theorem llbcDagParamMutSlotsSym_eq_nil_of_valHasSym_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      valHasSymNestedMutAtDag r v τ = Bool.false →
      llbcDagParamMutSlotsSym r τ v v_llbc = [] := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v v_llbc h; cases v with
    | pair v₀ v₁ =>
      cases v_llbc with
      | pair l₀ l₁ =>
        simp only [valHasSymNestedMutAtDag, Bool.or_eq_false_iff] at h
        simp [llbcDagParamMutSlotsSym, ih₀ v₀ l₀ h.1, ih₁ v₁ l₁ h.2]
      | _ => rfl
    | _ => rfl
  | refMut ρ' τ_in _ =>
    intro v v_llbc h; cases v with
    | borrowMut _ v_in =>
      cases v_llbc with
      | borrowMut _ l_in =>
        dsimp only [valHasSymNestedMutAtDag] at h
        dsimp only [llbcDagParamMutSlotsSym]
        split at h <;> rename_i hcond
        · simp only [hcond, ↓reduceIte]
          have hgb : (giveBackDataTyDag? [r] τ_in).isSome = Bool.false ∨
              subHasSymMutAtDag r v_in τ_in = Bool.false := by
            simp [h]
          cases hg : (giveBackDataTyDag? [r] τ_in).isSome <;> cases hs : subHasSymMutAtDag r v_in τ_in <;>
            simp [hg, hs] at hgb ⊢
        · simp [hcond]
      | _ => rfl
    | _ => rfl
  | _ => intro _ _ _; rfl

private theorem llbcDagParamMutSlots_split_of_wellTyped {Ω : State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val},
      WellTypedArgDag Ω regions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSumDag = Bool.true →
      τ.nestedParamInnerCleanDag r = Bool.true →
      nestedArgMutOrderAuxDag r v τ = Bool.true →
      llbcDagParamMutSlotsAt r τ v_llbc =
        llbcDagParamMutSlotsConcrete r τ v v_llbc ++
          llbcDagParamMutSlotsSym r τ v v_llbc := by
  intro v τ v_llbc hwt hfacts hnsum hclean hord
  generalize ha : Bool.false = allowAny at hwt
  induction hwt generalizing v_llbc with
  | @symbolic allowAny' v_s τ_s hnb _ _ _ =>
    have hnn := hasNestedMutDag_false_of_hasBorrows_false hnb
    rw [llbcDagParamMutSlotsAt_eq_nil_of_hasNestedMutDag_false hnn,
      llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false τ_s v_s v_llbc
        (valHasConcreteNestedMutAtDag_false_of_hasNestedMutDag_false τ_s v_s hnn),
      llbcDagParamMutSlotsSym_eq_nil_of_valHasSym_false τ_s v_s v_llbc
        (valHasSymNestedMutAtDag_false_of_hasNestedMutDag_false τ_s v_s hnn)]
    rfl
  | pair h0 h1 ih0 ih1 =>
    obtain ⟨l0, l1, rfl, hf0, hf1⟩ := hfacts
    simp only [Ty.noNestedMutInSumDag, Ty.nestedParamInnerCleanDag, nestedArgMutOrderAuxDag,
      Bool.and_eq_true, Bool.not_eq_true'] at hnsum hclean hord
    have hh0 := ih0 hf0 hnsum.1 hclean.1 hord.1.1 ha
    have hh1 := ih1 hf1 hnsum.2 hclean.2 hord.1.2 ha
    dsimp only [llbcDagParamMutSlotsAt, llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym]
    rw [hh0, hh1]
    rcases Bool.and_eq_false_iff.mp hord.2 with hsym0 | hconc1
    · rw [llbcDagParamMutSlotsSym_eq_nil_of_valHasSym_false _ _ l0 hsym0]; simp
    · rw [llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false _ _ l1 hconc1]; simp
  | sumLeft _ _ | sumRight _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _
  | sharedOpaque _ _ _ _ _ _ _ _ | sharedNested _ _ _ _ _ _ => rfl
  | «mut» _ hnb _ _ _ | staticMut hnb _ _ _ _ _ _ _ =>
    obtain ⟨_, rfl, _⟩ := hfacts
    simp [llbcDagParamMutSlotsAt, llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym, hnb]
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hshape _ _ =>
    obtain ⟨l_in, rfl, hf_in⟩ := hfacts
    dsimp only [llbcDagParamMutSlotsAt, llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym]
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte]
      cases hgb : giveBackDataTy? [r] τ_in with
      | none =>
        have hgbd : (giveBackDataTyDag? [r] τ_in).isSome = Bool.false := by
          change (giveBackDataTy? [r] τ_in).isSome = Bool.false; simp [hgb]
        simp [hgbd]
      | some dty =>
        have hgbd : (giveBackDataTyDag? [r] τ_in).isSome = Bool.true := by
          change (giveBackDataTy? [r] τ_in).isSome = Bool.true; simp [hgb]
        simp only [hgbd, Bool.true_and]
        simp only [Ty.nestedParamInnerCleanDag, hcond, ↓reduceIte] at hclean
        have hmix_in : !(subHasConcreteMutAtDag r v_in τ_in && subHasSymMutAtDag r v_in τ_in) = Bool.true := by
          dsimp only [nestedArgMutOrderAuxDag] at hord
          simpa [hcond] using hord
        have hgb_isSome : ∀ {x : Ty}, giveBackDataTy? [r] x ≠ none →
            (giveBackDataTyDag? [r] x).isSome = Bool.true := fun {x} hx => by
          change (giveBackDataTy? [r] x).isSome = Bool.true
          cases h_eq : giveBackDataTy? [r] x
          · exact absurd h_eq hx
          · rfl
        have hdisj :
            ∀ (vi : Val) (τi : Ty),
              τi.nestedPairCleanAtDag r = Bool.true →
              !(subHasConcreteMutAtDag r vi τi && subHasSymMutAtDag r vi τi) = Bool.true →
              giveBackDataTy? [r] τi ≠ none →
              (subHasConcreteMutAtDag r vi τi = Bool.true ∧ subHasSymMutAtDag r vi τi = Bool.false) ∨
              (subHasConcreteMutAtDag r vi τi = Bool.false ∧ subHasSymMutAtDag r vi τi = Bool.true) := by
          intro vi; induction vi with
          | pair a b iha ihb =>
            intro τi hcl hmx hg
            cases τi with
            | pair t0 t1 =>
              simp only [Ty.nestedPairCleanAtDag, Bool.and_eq_true] at hcl
              have hm' := hmx
              simp only [subHasConcreteMutAtDag, subHasSymMutAtDag, Bool.not_eq_true'] at hm'
              have hm_or := Bool.and_eq_false_iff.mp hm'
              have hma : !(subHasConcreteMutAtDag r a t0 && subHasSymMutAtDag r a t0) = Bool.true := by
                simp only [Bool.not_eq_true']; apply Bool.and_eq_false_iff.mpr
                rcases hm_or with h | h
                · exact .inl (Bool.or_eq_false_iff.mp h).1
                · exact .inr (Bool.or_eq_false_iff.mp h).1
              have hmb : !(subHasConcreteMutAtDag r b t1 && subHasSymMutAtDag r b t1) = Bool.true := by
                simp only [Bool.not_eq_true']; apply Bool.and_eq_false_iff.mpr
                rcases hm_or with h | h
                · exact .inl (Bool.or_eq_false_iff.mp h).2
                · exact .inr (Bool.or_eq_false_iff.mp h).2
              unfold giveBackDataTy? combinePairBackTy at hg
              cases hg0 : giveBackDataTy? [r] t0 <;> cases hg1 : giveBackDataTy? [r] t1
              · simp [hg0, hg1] at hg
              · obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none a t0 hg0
                rcases ihb t1 hcl.2 hmb (by simp [hg1]) with ⟨hc1, hs1⟩ | ⟨hc1, hs1⟩
                · exact .inl ⟨by simp [subHasConcreteMutAtDag, hc, hc1], by simp [subHasSymMutAtDag, hs, hs1]⟩
                · exact .inr ⟨by simp [subHasConcreteMutAtDag, hc, hc1], by simp [subHasSymMutAtDag, hs, hs1]⟩
              · obtain ⟨hc, hs⟩ := subHasMutAtDag_false_of_giveBack_none b t1 hg1
                rcases iha t0 hcl.1 hma (by simp [hg0]) with ⟨hc0, hs0⟩ | ⟨hc0, hs0⟩
                · exact .inl ⟨by simp [subHasConcreteMutAtDag, hc0, hc], by simp [subHasSymMutAtDag, hs0, hs]⟩
                · exact .inr ⟨by simp [subHasConcreteMutAtDag, hc0, hc], by simp [subHasSymMutAtDag, hs0, hs]⟩
              · rcases iha t0 hcl.1 hma (by simp [hg0]) with ⟨hc0, hs0⟩ | ⟨hc0, hs0⟩ <;>
                rcases ihb t1 hcl.2 hmb (by simp [hg1]) with ⟨hc1, hs1⟩ | ⟨hc1, hs1⟩
                · exact .inl ⟨by simp [subHasConcreteMutAtDag, hc0, hc1], by simp [subHasSymMutAtDag, hs0, hs1]⟩
                · exact absurd (Bool.and_eq_true_iff.mpr ⟨hc0, hs1⟩)
                    (by simp [subHasConcreteMutAtDag, subHasSymMutAtDag, hc0, hs1, Bool.true_or, Bool.or_true] at hmx)
                · exact absurd (Bool.and_eq_true_iff.mpr ⟨hs0, hc1⟩)
                    (by simp [subHasConcreteMutAtDag, subHasSymMutAtDag, hs0, hc1, Bool.true_or, Bool.or_true] at hmx)
                · exact .inr ⟨by simp [subHasConcreteMutAtDag, hc0, hc1], by simp [subHasSymMutAtDag, hs0, hs1]⟩
            | _ =>
              have hso := hgb_isSome hg
              exact .inl ⟨by
                simp only [subHasConcreteMutAtDag, giveBackDataTyDag?, giveBackDataTy?] at hso ⊢
                exact hso,
                by simp [subHasSymMutAtDag]⟩
          | symB _ _ =>
            intro τi _ _ hg
            have hso : (giveBackDataTyDag? [r] τi).isSome = Bool.true := by
              change (giveBackDataTy? [r] τi).isSome = Bool.true
              cases h_eq : giveBackDataTy? [r] τi <;> simp_all
            exact .inr ⟨by simp [subHasConcreteMutAtDag], hso⟩
          | borrowMut _ w ihw =>
            intro τi hcl hmx hg
            cases τi with
            | refMut ρ_i t_i =>
              by_cases hr : ρ_i == r
              · exact .inl ⟨by simp [subHasConcreteMutAtDag, hr], by simp [subHasSymMutAtDag, hr]⟩
              · have hne : ρ_i ≠ r := fun h => hr (beq_iff_eq.mpr h)
                have hg_i : giveBackDataTy? [r] t_i ≠ none := by
                  simpa [giveBackDataTy?, hne] using hg
                simp only [Ty.nestedPairCleanAtDag] at hcl
                have hmx_i : !(subHasConcreteMutAtDag r w t_i && subHasSymMutAtDag r w t_i) = Bool.true := by
                  simpa [subHasConcreteMutAtDag, subHasSymMutAtDag, hr] using hmx
                rcases ihw t_i hcl hmx_i hg_i with ⟨hc_i, hs_i⟩ | ⟨hc_i, hs_i⟩
                · exact .inl ⟨by simp [subHasConcreteMutAtDag, hr, hc_i], by simp [subHasSymMutAtDag, hr, hs_i]⟩
                · exact .inr ⟨by simp [subHasConcreteMutAtDag, hr, hc_i], by simp [subHasSymMutAtDag, hr, hs_i]⟩
            | _ =>
              have hso := hgb_isSome hg
              exact .inl ⟨by
                simp only [subHasConcreteMutAtDag, giveBackDataTyDag?, giveBackDataTy?] at hso ⊢
                exact hso,
                by simp [subHasSymMutAtDag]⟩
          | _ =>
            intro τi _ _ hg
            have hso : (giveBackDataTyDag? [r] τi).isSome = Bool.true := by
              change (giveBackDataTy? [r] τi).isSome = Bool.true
              cases h_eq : giveBackDataTy? [r] τi
              · exact absurd h_eq hg
              · rfl
            exact .inl ⟨by cases τi <;> exact hso, by cases τi <;> rfl⟩
        rcases hdisj v_in τ_in hclean hmix_in (by simp [hgb]) with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · simp [hc, hs]
        · simp [hc, hs]
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hcond
      simp [hcf]
  | @symProj _ _ _ τ_sp _ _ _ _ hhead _ _ =>
    cases τ_sp with
    | sum _ _ | adt _ => rfl
    | _ => simp [Ty.isSymProjHeadDag] at hhead
  | symProjInner _ _ _ _ _ _ => cases ha

private theorem llbcDagSlotsConcSym_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      τ.containsRegion r = Bool.false →
      llbcDagParamMutSlotsConcrete r τ v v_llbc = [] ∧
        llbcDagParamMutSlotsSym r τ v v_llbc = [] := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v v_llbc h; cases v with
    | pair v₀ v₁ =>
      cases v_llbc with
      | pair l₀ l₁ =>
        simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
        have h0 := ih₀ v₀ l₀ h.1
        have h1 := ih₁ v₁ l₁ h.2
        simp [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym, h0.1, h0.2, h1.1, h1.2]
      | _ => exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | refMut ρ' τ_in _ =>
    intro v v_llbc h; cases v with
    | borrowMut _ _ =>
      cases v_llbc with
      | borrowMut _ _ =>
        simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
        simp [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym, h.2]
      | _ => exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => intro _ _ _; exact ⟨rfl, rfl⟩

private theorem llbcDagParamMutSlotsSym_eq_nil_of_tys_nil {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      τ.nestedMutInnerDataTysAtDag r = [] → llbcDagParamMutSlotsSym r τ v v_llbc = []
  | τ, v, v_llbc, h => by
    cases τ <;> cases v <;> cases v_llbc <;> try rfl
    case pair.pair.pair τ₀ τ₁ v₀ v₁ l₀ l₁ =>
      simp only [Ty.nestedMutInnerDataTysAtDag, List.append_eq_nil_iff] at h
      simp [llbcDagParamMutSlotsSym,
        llbcDagParamMutSlotsSym_eq_nil_of_tys_nil τ₀ v₀ l₀ h.1,
        llbcDagParamMutSlotsSym_eq_nil_of_tys_nil τ₁ v₁ l₁ h.2]
    case refMut.borrowMut.borrowMut ρ' τ_in _ v_in _ l_in =>
      dsimp only [Ty.nestedMutInnerDataTysAtDag] at h
      dsimp only [llbcDagParamMutSlotsSym]
      split at h <;> rename_i hcond
      · have : (giveBackDataTyDag? [r] τ_in).isSome = Bool.false := by
          cases hgb : giveBackDataTyDag? [r] τ_in <;> simp [hgb] at h ⊢
        simp [hcond, this]
      · simp [hcond]

private theorem mayEmitDirectMutProjDag_eq (ρ : RegionVar) :
    ∀ (τ : Ty), τ.mayEmitDirectMutProjDag ρ = τ.mayEmitDirectMutProj ρ
  | .pair τ₀ τ₁ => by
    simp only [Ty.mayEmitDirectMutProjDag, Ty.mayEmitDirectMutProj,
      mayEmitDirectMutProjDag_eq ρ τ₀, mayEmitDirectMutProjDag_eq ρ τ₁]
  | .sum _ _ | .adt _ | .bool | .int | .unit | .rawPtr _ | .unsafeCell _
  | .ref _ _ | .refMut _ _ => rfl

private theorem llbcDagParamMutSlotsAt_eq_nil_of_tys_nil {r : RegionVar} :
    ∀ (τ : Ty) (v_llbc : LLBC.Val),
      τ.nestedMutInnerDataTysAtDag r = [] → llbcDagParamMutSlotsAt r τ v_llbc = []
  | τ, v_llbc, h => by
    cases τ <;> cases v_llbc <;> try rfl
    case pair.pair τ₀ τ₁ l₀ l₁ =>
      simp only [Ty.nestedMutInnerDataTysAtDag, List.append_eq_nil_iff] at h
      simp [llbcDagParamMutSlotsAt,
        llbcDagParamMutSlotsAt_eq_nil_of_tys_nil τ₀ l₀ h.1,
        llbcDagParamMutSlotsAt_eq_nil_of_tys_nil τ₁ l₁ h.2]
    case refMut.borrowMut ρ' τ_in _ l_in =>
      dsimp only [Ty.nestedMutInnerDataTysAtDag] at h
      dsimp only [llbcDagParamMutSlotsAt]
      split at h <;> rename_i hcond
      · have : (giveBackDataTyDag? [r] τ_in).isSome = Bool.false := by
          cases hgb : giveBackDataTyDag? [r] τ_in <;> simp [hgb] at h ⊢
        simp [hcond, this]
      · simp [hcond]

private theorem flatMap_llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false
    {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {vs : List Val} {llbcs : List LLBC.Val} {τs : List Ty},
      ps.map Prod.snd = τs →
      (vs.zip τs).any (fun p => valHasConcreteNestedMutAtDag r p.1 p.2) = Bool.false →
      (ps.zip (vs.zip llbcs)).flatMap (fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) = []
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, [], hps, _ => by cases hps
  | p :: ps, v :: vs, l :: llbcs, τ :: τs, hps, h => by
    simp only [List.map_cons, List.cons.injEq] at hps
    rcases hps with ⟨rfl, hps1⟩
    simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.zip_cons_cons, List.flatMap_cons,
      llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false p.2 v l h.1, List.nil_append]
    exact flatMap_llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false hps1 h.2

private theorem flatMap_llbcDagParamMutSlotsSym_eq_nil_of_tys_nil {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {vs : List Val} {llbcs : List LLBC.Val} {τs : List Ty},
      ps.map Prod.snd = τs →
      τs.flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] →
      (ps.zip (vs.zip llbcs)).flatMap (fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = []
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, [], hps, _ => by cases hps
  | p :: ps, v :: vs, l :: llbcs, τ :: τs, hps, h => by
    simp only [List.map_cons, List.cons.injEq] at hps
    rcases hps with ⟨rfl, hps1⟩
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    simp only [List.zip_cons_cons, List.flatMap_cons,
      llbcDagParamMutSlotsSym_eq_nil_of_tys_nil p.2 v l h.1, List.nil_append]
    exact flatMap_llbcDagParamMutSlotsSym_eq_nil_of_tys_nil hps1 h.2

private theorem flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmitDag_false {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {llbcs : List LLBC.Val} {τs : List Ty},
      ps.map Prod.snd = τs →
      τs.all (fun τ => !τ.mayEmitDirectMutProjDag r) = Bool.true →
      (ps.zip llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = []
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, [], hps, _ => by cases hps
  | p :: ps, l :: llbcs, τ :: τs, hps, h => by
    simp only [List.map_cons, List.cons.injEq] at hps
    rcases hps with ⟨rfl, hps1⟩
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [mayEmitDirectMutProjDag_eq] at h
    simp only [List.zip_cons_cons, List.flatMap_cons,
      llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := l) h.1, List.nil_append]
    exact flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmitDag_false hps1 h.2

private theorem projInputDag_mutProj_match {γt : LLBC.ThreadId} {Ω : State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val}
      {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgDag Ω regions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSumDag = Bool.true →
      τ.nestedParamInnerCleanDag r = Bool.true →
      nestedArgMutOrderAuxDag r v τ = Bool.true →
      (τ.nestedMutInnerDataTysAtDag r = [] ∨ τ.mayEmitDirectMutProjDag r = Bool.false) →
      ProjInputDag Ω r Bool.false v τ dir nest projs pipe →
      TyFlattenTargetMatchDagList r
        ((llbcDagParamMutSlotsConcrete r τ v v_llbc).map Prod.fst)
        ((nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      (∀ (ctx : NestedResCtx GF),
        (∀ p ∈ nest.flatMap activeBorrowMutTys,
          isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx.resBor p.1 v shr) →
        ∀ hvs, hvs.length = (llbcDagParamMutSlotsConcrete r τ v v_llbc).length →
        concreteProjMut (GF := GF) γt r (llbcDagParamMutSlotsConcrete r τ v v_llbc) hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L ctx
            (nest.flatMap activeBorrowMutTys)
            (flattenDataValsToTys
              ((llbcDagParamMutSlotsConcrete r τ v v_llbc).map fun q => giveBackDataTy [r] q.1)
              ((nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) ∧
      TyFlattenTargetMatchDagList r
        ((llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsSym r τ v v_llbc).map Prod.fst)
        ((projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
      (∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsSym r τ v v_llbc).length →
        concreteProjMut (GF := GF) γt r
          (llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsSym r τ v v_llbc) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs
            (flattenDataValsToTys
              ((llbcMutProjSlotsAt r τ v_llbc ++ llbcDagParamMutSlotsSym r τ v v_llbc).map
                fun q => giveBackDataTy [r] q.1)
              ((projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) := by
  intro v τ v_llbc dir nest projs pipe hwt hfacts hnsum hclean hord hnoMix hpi
  generalize ha : Bool.false = allowAny at hwt hpi
  induction hpi generalizing v_llbc with
  | @ignore allowAny' v_i τ_i hnoReg =>
    subst ha
    obtain ⟨hc_nil, hs_nil⟩ := llbcDagSlotsConcSym_eq_nil_of_containsRegion_false τ_i v_i v_llbc hnoReg
    rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg, hc_nil, hs_nil]
    simp only [flattenDataValsToTys, List.append_nil, List.flatMap_nil, List.map_nil,
      List.filterMap_nil]
    refine ⟨.nil,
      (fun _ _ hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absMutBorrowOutputsNested]
          exact BI.Affine.affine),
      .nil,
      (fun hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absProjMutOutputs]
          exact BI.Affine.affine)⟩
  | @pair allowAny' v₀ v₁ τ₀ τ₁ _ _ nest₀ nest₁ projs₀ projs₁ _ _ h₀ h₁ ih₀ ih₁ =>
    subst ha
    simp only [Ty.noNestedMutInSumDag, Ty.nestedParamInnerCleanDag, nestedArgMutOrderAuxDag,
      Bool.and_eq_true, Bool.not_eq_true'] at hnsum hclean hord
    have hmix0 : τ₀.nestedMutInnerDataTysAtDag r = [] ∨ τ₀.mayEmitDirectMutProjDag r = Bool.false := by
      rcases hnoMix with hm | hm
      · simp only [Ty.nestedMutInnerDataTysAtDag, List.append_eq_nil_iff] at hm; exact .inl hm.1
      · simp only [Ty.mayEmitDirectMutProjDag, Bool.or_eq_false_iff] at hm; exact .inr hm.1
    have hmix1 : τ₁.nestedMutInnerDataTysAtDag r = [] ∨ τ₁.mayEmitDirectMutProjDag r = Bool.false := by
      rcases hnoMix with hm | hm
      · simp only [Ty.nestedMutInnerDataTysAtDag, List.append_eq_nil_iff] at hm; exact .inl hm.2
      · simp only [Ty.mayEmitDirectMutProjDag, Bool.or_eq_false_iff] at hm; exact .inr hm.2
    have pairComb :
        ∀ (hw₀ : WellTypedArgDag Ω regions Bool.false v₀ τ₀)
          (hw₁ : WellTypedArgDag Ω regions Bool.false v₁ τ₁),
          TyFlattenTargetMatchDagList r
            ((llbcDagParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).map Prod.fst)
            (((nest₀ ++ nest₁).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
          (∀ (ctx : NestedResCtx GF),
            (∀ p ∈ (nest₀ ++ nest₁).flatMap activeBorrowMutTys,
              isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx.resBor p.1 v shr) →
            ∀ hvs, hvs.length = (llbcDagParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).length →
            concreteProjMut (GF := GF) γt r
              (llbcDagParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc) hvs ⊢
              absMutBorrowOutputsNested (GF := GF) γt L ctx
                ((nest₀ ++ nest₁).flatMap activeBorrowMutTys)
                (flattenDataValsToTys
                  ((llbcDagParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).map
                    fun q => giveBackDataTy [r] q.1)
                  (((nest₀ ++ nest₁).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) ∧
          TyFlattenTargetMatchDagList r
            ((llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc ++
              llbcDagParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).map Prod.fst)
            (((projs₀ ++ projs₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
          (∀ hvs, hvs.length = (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc ++
              llbcDagParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).length →
            concreteProjMut (GF := GF) γt r
              (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc ++
                llbcDagParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc) hvs ⊢
              absProjMutOutputs (GF := GF) γt S_sym (projs₀ ++ projs₁)
                (flattenDataValsToTys
                  ((llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc ++
                    llbcDagParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).map
                      fun q => giveBackDataTy [r] q.1)
                  (((projs₀ ++ projs₁).filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) := by
      intro hw₀ hw₁
      obtain ⟨l₀, l₁, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hm_c0, hc0, hm_s0, hpe0⟩ := ih₀ hf0 hnsum.1 hclean.1 hord.1.1 hmix0 rfl hw₀
      obtain ⟨hm_c1, hc1, hm_s1, hpe1⟩ := ih₁ hf1 hnsum.2 hclean.2 hord.1.2 hmix1 rfl hw₁
      refine ⟨?_, fun ctx hres hvs hlen => ?_, ?_, ?_⟩
      · simp only [llbcDagParamMutSlotsConcrete, List.flatMap_append, List.map_append]
        exact hm_c0.append hm_c1
      · dsimp only [llbcDagParamMutSlotsConcrete] at hlen ⊢
        rw [List.flatMap_append] at hres ⊢
        have hc0' := hc0 ctx (fun p hp => hres p (List.mem_append_left _ hp))
        have hc1' := hc1 ctx (fun p hp => hres p (List.mem_append_right _ hp))
        exact concreteProjMut_flatten_append_nest_dag (hm₀ := hm_c0) (hm₁ := hm_c1) hc0' hc1' hlen
      · rcases hnoMix with hm | hm
        · simp only [Ty.nestedMutInnerDataTysAtDag, List.append_eq_nil_iff] at hm
          have hs0 := llbcDagParamMutSlotsAt_eq_nil_of_tys_nil τ₀ l₀ hm.1
          have hs1 := llbcDagParamMutSlotsAt_eq_nil_of_tys_nil τ₁ l₁ hm.2
          have hsp0 := llbcDagParamMutSlots_split_of_wellTyped hw₀ hf0 hnsum.1 hclean.1 hord.1.1
          have hsp1 := llbcDagParamMutSlots_split_of_wellTyped hw₁ hf1 hnsum.2 hclean.2 hord.1.2
          rw [hs0] at hsp0; rw [hs1] at hsp1
          have hsy0 := (List.append_eq_nil_iff.mp hsp0.symm).2
          have hsy1 := (List.append_eq_nil_iff.mp hsp1.symm).2
          rw [hsy0, List.append_nil] at hm_s0
          rw [hsy1, List.append_nil] at hm_s1
          simp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsSym, hsy0, hsy1,
            List.append_nil, List.filterMap_append, List.map_append]
          exact hm_s0.append hm_s1
        · simp only [Ty.mayEmitDirectMutProjDag, Bool.or_eq_false_iff] at hm
          have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₀)
            ((mayEmitDirectMutProjDag_eq r τ₀) ▸ hm.1)
          have hd1 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₁)
            ((mayEmitDirectMutProjDag_eq r τ₁) ▸ hm.2)
          rw [hd0, List.nil_append] at hm_s0
          rw [hd1, List.nil_append] at hm_s1
          simp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsSym, hd0, hd1,
            List.nil_append, List.filterMap_append, List.map_append]
          exact hm_s0.append hm_s1
      · intro hvs hlen
        rcases hnoMix with hm | hm
        · simp only [Ty.nestedMutInnerDataTysAtDag, List.append_eq_nil_iff] at hm
          have hs0 := llbcDagParamMutSlotsAt_eq_nil_of_tys_nil τ₀ l₀ hm.1
          have hs1 := llbcDagParamMutSlotsAt_eq_nil_of_tys_nil τ₁ l₁ hm.2
          have hsp0 := llbcDagParamMutSlots_split_of_wellTyped hw₀ hf0 hnsum.1 hclean.1 hord.1.1
          have hsp1 := llbcDagParamMutSlots_split_of_wellTyped hw₁ hf1 hnsum.2 hclean.2 hord.1.2
          rw [hs0] at hsp0; rw [hs1] at hsp1
          have hsy0 := (List.append_eq_nil_iff.mp hsp0.symm).2
          have hsy1 := (List.append_eq_nil_iff.mp hsp1.symm).2
          rw [hsy0, List.append_nil] at hm_s0 hpe0
          rw [hsy1, List.append_nil] at hm_s1 hpe1
          dsimp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsSym] at hlen ⊢
          rw [hsy0, hsy1, List.nil_append, List.append_nil] at hlen ⊢
          exact concreteProjMut_flatten_append_sym_dag (hm₀ := hm_s0) (_hm₁ := hm_s1) hpe0 hpe1 hlen
        · simp only [Ty.mayEmitDirectMutProjDag, Bool.or_eq_false_iff] at hm
          have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₀)
            ((mayEmitDirectMutProjDag_eq r τ₀) ▸ hm.1)
          have hd1 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₁)
            ((mayEmitDirectMutProjDag_eq r τ₁) ▸ hm.2)
          rw [hd0, List.nil_append] at hm_s0 hpe0
          rw [hd1, List.nil_append] at hm_s1 hpe1
          dsimp only [llbcMutProjSlotsAt, llbcDagParamMutSlotsSym] at hlen ⊢
          rw [hd0, hd1, List.nil_append, List.nil_append] at hlen ⊢
          exact concreteProjMut_flatten_append_sym_dag (hm₀ := hm_s0) (_hm₁ := hm_s1) hpe0 hpe1 hlen
    cases hwt with
    | symbolic hnb _ _ _ =>
      have hnn := hasNestedMutDag_false_of_hasBorrows_false hnb
      obtain ⟨hn_nil, _⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnn (.pair h₀ h₁)
      rw [hn_nil]
      have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
      obtain ⟨hf, hent⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt)
        (S_sym := S_sym) (.pair h₀ h₁) hg
      have hdm := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := v_llbc)
        (mayEmitDirectMutProj_false_of_hasBorrows_false hnb)
      rw [llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false _ _ v_llbc
          (valHasConcreteNestedMutAtDag_false_of_hasNestedMutDag_false _ _ hnn),
        llbcDagParamMutSlotsSym_eq_nil_of_valHasSym_false _ _ v_llbc
          (valHasSymNestedMutAtDag_false_of_hasNestedMutDag_false _ _ hnn),
        hdm, List.append_nil]
      refine ⟨.nil, fun _ _ hvs hlen => ?_, by rw [hf]; exact .nil, fun hvs hlen => ?_⟩
      · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
      · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft allowAny' v_s τ₁' τ₀ τ₁ dir_s nest_s projs_s pipe_s h_s heq₁ hnm _ =>
    subst ha
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    obtain ⟨hn_nil, _⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnsum.1.1.1 h_s
    rw [hn_nil]
    have hpi' : ProjInputDag Ω r Bool.false _ (.sum τ₀ τ₁) _ _ projs_s _ :=
      .sumLeft h_s heq₁ hnm
    obtain ⟨hf, hent⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt)
      (S_sym := S_sym) hpi' hnm
    have hll : llbcMutProjSlotsAt r (.sum τ₀ τ₁) v_llbc = [] := by simp [llbcMutProjSlotsAt, hnm]
    have hc_nil : llbcDagParamMutSlotsConcrete r (.sum τ₀ τ₁) (.left v_s τ₁') v_llbc = [] := rfl
    have hs_nil : llbcDagParamMutSlotsSym r (.sum τ₀ τ₁) (.left v_s τ₁') v_llbc = [] := rfl
    rw [hc_nil, hs_nil, hll, List.append_nil]
    refine ⟨.nil, fun _ _ hvs hlen => ?_, by rw [hf]; exact .nil, fun hvs hlen => ?_⟩
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
  | @sumRight allowAny' v_s τ₀' τ₀ τ₁ dir_s nest_s projs_s pipe_s h_s heq₀ hnm _ =>
    subst ha
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    obtain ⟨hn_nil, _⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnsum.1.1.2 h_s
    rw [hn_nil]
    have hpi' : ProjInputDag Ω r Bool.false _ (.sum τ₀ τ₁) _ _ projs_s _ :=
      .sumRight h_s heq₀ hnm
    obtain ⟨hf, hent⟩ := projInputDag_noMutProjBorrows_of_giveBack_none (GF := GF) (γt := γt)
      (S_sym := S_sym) hpi' hnm
    have hll : llbcMutProjSlotsAt r (.sum τ₀ τ₁) v_llbc = [] := by simp [llbcMutProjSlotsAt, hnm]
    have hc_nil : llbcDagParamMutSlotsConcrete r (.sum τ₀ τ₁) (.right v_s τ₀') v_llbc = [] := rfl
    have hs_nil : llbcDagParamMutSlotsSym r (.sum τ₀ τ₁) (.right v_s τ₀') v_llbc = [] := rfl
    rw [hc_nil, hs_nil, hll, List.append_nil]
    refine ⟨.nil, fun _ _ hvs hlen => ?_, by rw [hf]; exact .nil, fun hvs hlen => ?_⟩
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
  | shared _ | sharedOpaque _ _ _ _ _ =>
    subst ha
    simp only [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym, llbcMutProjSlotsAt,
      List.flatMap_nil, List.map_nil, List.filterMap_nil, flattenDataValsToTys, List.append_nil]
    refine ⟨.nil,
      fun _ _ hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absMutBorrowOutputsNested]; exact BI.Affine.affine,
      .nil,
      fun hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absProjMutOutputs]; exact BI.Affine.affine⟩
  | @sharedNested allowAny' ℓ ρ_b τ_b τ_in' v_shr dir_in nest_in projs_in pipe_in hbor hunf heq hfind hinner =>
    subst ha
    have hnn := hasNestedMutDag_false_of_canUnfoldShared_dag hunf
    obtain ⟨hn_nil, _⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnn hinner
    rw [hn_nil]
    have hp_nil := projInputDag_projs_eq_nil_of_canUnfoldShared rfl hunf hinner
    rw [hp_nil]
    simp only [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym, llbcMutProjSlotsAt,
      List.flatMap_nil, List.map_nil, List.filterMap_nil, flattenDataValsToTys, List.append_nil]
    refine ⟨.nil,
      fun _ _ hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absMutBorrowOutputsNested]; exact BI.Affine.affine,
      .nil,
      fun hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absProjMutOutputs]; exact BI.Affine.affine⟩
  | «mut» _ =>
    subst ha
    obtain ⟨_, rfl, _⟩ := hfacts
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_nil, List.map_nil, List.filterMap_nil, flattenDataValsToTys,
      llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym, llbcMutProjSlotsAt, List.append_nil]
    refine ⟨.nil,
      fun _ _ hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absMutBorrowOutputsNested]; exact BI.Affine.affine,
      .nil,
      fun hvs hlen => by
        cases hvs with | cons => cases hlen | nil =>
          dsimp only [concreteProjMut, absProjMutOutputs]; exact BI.Affine.affine⟩
  | @mutNested allowAny' ℓ v_in ρ' τ_in innerDir innerNest innerProjs _ hbor hshape hnoSelf hinner =>
    subst ha
    obtain ⟨l_in, rfl, hfin⟩ := hfacts
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true] at hnsum
    have hwt_in : WellTypedArgDag Ω regions Bool.true v_in τ_in := by
      cases hwt with
      | symbolic hnb _ _ _ => simp [Ty.hasBorrows] at hnb
      | «mut» _ hnb _ _ _ | staticMut hnb _ _ _ _ _ _ _ => rw [hbor] at hnb; cases hnb
      | mutNested _ _ _ _ hw => exact hw
    have hdm : llbcMutProjSlotsAt r (.refMut ρ' τ_in) (.borrowMut (L ℓ) l_in) = [] := rfl
    rw [hdm, List.nil_append]
    by_cases hrr : r == ρ'
    · have hrp_false : (ρ' != r) = Bool.false := by
        simp [bne, beq_iff_eq.mp hrr]
      simp only [hrr, ↓reduceIte, hrp_false, Bool.false_and, Bool.false_eq_true,
        llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym,
        List.flatMap_nil, List.map_nil, List.filterMap_nil]
      refine ⟨.nil, fun _ _ hvs hlen => ?_, .nil, fun hvs hlen => ?_⟩
      · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
      · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
    · have hrp : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => hrr (beq_iff_eq.mpr h.symm)
      have hr_false : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      simp only [hr_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hcl_in : τ_in.nestedPairCleanAtDag r = Bool.true := by
          dsimp only [Ty.nestedParamInnerCleanDag] at hclean
          simpa [hrp, hbor, hshape, hcr] using hclean
        have hmix_in : !(subHasConcreteMutAtDag r v_in τ_in && subHasSymMutAtDag r v_in τ_in) = Bool.true := by
          dsimp only [nestedArgMutOrderAuxDag] at hord
          simpa [hrp, hbor, hshape, hcr] using hord
        obtain ⟨hn0, hs0⟩ := projInputDag_inner_mutProj_match_gen (GF := GF) rfl
          hwt_in hfin hshape hnsum.2 hcl_in hmix_in hinner
        cases hgb : giveBackDataTy? [r] τ_in with
        | none =>
          have hgbd : (giveBackDataTyDag? [r] τ_in).isSome = Bool.false := by
            change (giveBackDataTy? [r] τ_in).isSome = Bool.false; simp [hgb]
          obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hgb
          dsimp only [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym]
          simp only [hrp, hbor, hshape, hcr, hgbd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hd0, hf0']
          refine ⟨.nil, fun _ _ hvs hlen => ?_, .nil, fun hvs hlen => ?_⟩
          · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
          · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans he0
        | some dty =>
          have hgbd : (giveBackDataTyDag? [r] τ_in).isSome = Bool.true := by
            change (giveBackDataTy? [r] τ_in).isSome = Bool.true; simp [hgb]
          rcases hs0 dty hgb with ⟨hc0, hsym0, hf0', he0, _, htf0, hk0⟩ |
              ⟨hc0, hsym0, hd0, hf0', htf0, hk0⟩
          · dsimp only [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym]
            simp only [hrp, hbor, hshape, hcr, hgbd, hc0, hsym0,
              Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hf0']
            refine ⟨?_, fun ctx hres hvs hlen => ?_, .nil, fun hvs hlen => ?_⟩
            · simpa using TyFlattenTargetMatchDagList.cons htf0 .nil
            · cases hvs with
              | nil => cases hlen
              | cons hv tl =>
                cases tl with
                | cons => cases hlen
                | nil =>
                  have hgd_in : giveBackDataTy [r] τ_in = dty := by
                    dsimp only [giveBackDataTy]; rw [hgb]; rfl
                  simp only [List.map_cons, List.map_nil, flattenDataValsToTys,
                    hgd_in, List.append_nil]
                  dsimp only [concreteProjMut]
                  exact (BI.sep_mono .rfl BI.Affine.affine).trans
                    (BI.sep_emp.mp.trans (hk0 ctx hres hv))
            · cases hvs with
              | cons => cases hlen
              | nil => exact BI.Affine.affine.trans he0
          · dsimp only [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym]
            simp only [hrp, hbor, hshape, hcr, hgbd, hc0, hsym0,
              Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hd0]
            refine ⟨.nil, fun _ _ hvs hlen => ?_, ?_, fun hvs hlen => ?_⟩
            · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
            · simpa using TyFlattenTargetMatchDagList.cons htf0 .nil
            · cases hvs with
              | nil => cases hlen
              | cons hv tl =>
                cases tl with
                | cons => cases hlen
                | nil =>
                  have hgd_in : giveBackDataTy [r] τ_in = dty := by
                    dsimp only [giveBackDataTy]; rw [hgb]; rfl
                  simp only [List.map_cons, List.map_nil, flattenDataValsToTys,
                    hgd_in, List.append_nil]
                  dsimp only [concreteProjMut]
                  exact (BI.sep_mono .rfl BI.Affine.affine).trans
                    (BI.sep_emp.mp.trans (hk0 hv))
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        have hp_nil := projInputDag_projs_eq_nil_of_containsRegion_false hcf hinner
        dsimp only [llbcDagParamMutSlotsConcrete, llbcDagParamMutSlotsSym]
        simp only [hrp, hbor, hshape, hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hp_nil.1, hp_nil.2.1, hp_nil.2.2.1]
        simp only [List.append_nil, List.flatMap_nil, List.map_nil, List.filterMap_nil,
          flattenDataValsToTys]
        refine ⟨.nil, fun _ _ hvs hlen => ?_, .nil, fun hvs hlen => ?_⟩
        · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
        · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
  | @symProj allowAny' σ τ_sv τ_sp hreg hflat heq hhead hnoRef =>
    subst ha
    have hsp_c : llbcDagParamMutSlotsConcrete r τ_sp (.symB σ τ_sv) v_llbc = [] := by
      cases τ_sp <;> simp [Ty.isSymProjHeadDag] at hhead <;> rfl
    have hsp_s : llbcDagParamMutSlotsSym r τ_sp (.symB σ τ_sv) v_llbc = [] := by
      cases τ_sp <;> simp [Ty.isSymProjHeadDag] at hhead <;> rfl
    rw [hsp_c, hsp_s, List.append_nil]
    have hsym_facts : ∃ shrOrig hv_sb, S_sym σ = some (.owned v_llbc shrOrig) ∧
        SymShrTokMatch shrOrig (symShrLeaves τ_sv v_llbc hv_sb) := by
      cases τ_sp <;> exact hfacts
    rcases hsym_facts with ⟨shrOrig, hv_sb, hS_s, _⟩
    cases hg : giveBackDataTy? [r] τ_sp with
    | none =>
      have hll : llbcMutProjSlotsAt r τ_sp v_llbc = [] := by
        cases τ_sp <;> simp [Ty.isSymProjHeadDag] at hhead <;> simp [llbcMutProjSlotsAt, hg]
      rw [hll]
      refine ⟨.nil,
        fun _ _ hvs hlen => by
          cases hvs with | cons => cases hlen | nil =>
            simp only [List.flatMap_nil, List.map_nil]
            exact BI.Affine.affine,
        by simp [AbsProj.projBorrowsSlotData?, hg]; exact .nil,
        fun hvs hlen => by
          cases hvs with
          | cons => cases hlen
          | nil =>
            dsimp only [concreteProjMut, absProjMutOutputs]
            rw [hg]
            simp only [AbsProj.projBorrowsSlotData?, hg, Option.map_none,
              List.filterMap_cons, List.filterMap_nil, List.map_nil,
              flattenDataValsToTys, absProjMutOutputs]
            exact BI.Affine.affine⟩
    | some dty =>
      have hbor : τ_sp.hasBorrows = Bool.true := by
        by_cases hb : τ_sp.hasBorrows = Bool.true
        · exact hb
        · have := giveBackDataTy?_eq_none_of_hasBorrows_false [r] (Bool.eq_false_iff.mpr hb)
          rw [this] at hg; cases hg
      have hll : llbcMutProjSlotsAt r τ_sp v_llbc = [(τ_sp, v_llbc)] := by
        cases τ_sp with
        | sum _ _ => dsimp only [llbcMutProjSlotsAt]; rw [hg]; simp [hbor]
        | adt s =>
          have hsb : s.hasBorrows = Bool.true := hbor
          dsimp only [llbcMutProjSlotsAt]; rw [hsb, hg]; simp
        | _ => simp [Ty.isSymProjHeadDag] at hhead
      have hgd : giveBackDataTy [r] τ_sp = dty := by dsimp only [giveBackDataTy]; rw [hg]; rfl
      rw [hll]
      refine ⟨.nil,
        fun _ _ hvs hlen => by
          cases hvs with | cons => cases hlen | nil =>
            simp only [List.flatMap_nil, List.map_nil]
            exact BI.Affine.affine,
        ?_, fun hvs hlen => ?_⟩
      · simp only [List.map_cons, List.map_nil, AbsProj.projBorrowsSlotData?, hg, Option.map_some,
          List.filterMap_cons, List.filterMap_nil]
        exact .cons (by simpa [hgd] using TyFlattenTargetMatchDag.exact (r := r) τ_sp) .nil
      · cases hvs with
        | nil => cases hlen
        | cons hv tl =>
          cases tl with
          | cons => cases hlen
          | nil =>
            simp only [List.map_cons, List.map_nil, hgd, flattenDataValsToTys,
              AbsProj.projBorrowsSlotData?, hg, Option.map_some, List.filterMap_cons,
              List.filterMap_nil]
            rw [flattenDataValToTys_self]
            dsimp only [concreteProjMut, absProjMutOutputs, List.append_nil]; rw [hg]
            dsimp only [projMutAtom]; rw [hS_s]
            dsimp only [List.cons_append, List.nil_append, absProjMutOutputs]
            exact BI.sep_mono .rfl BI.Affine.affine
  | symProjInner _ _ _ _ => cases ha

private theorem projInputDag_borrowsOut_match {Ω : State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgDag Ω regions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSumDag = Bool.true →
      ProjInputDag Ω r Bool.false v τ dir nest projs pipe →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutAtNested r τ v_llbc)
        (dir.flatMap activeBorrowMutTys) := by
  intro v τ v_llbc dir nest projs pipe hwt hfacts hnsum hpi
  generalize ha : Bool.false = allowAny at hwt hpi
  induction hpi generalizing v_llbc with
  | @ignore _ _ τ_i hnoReg =>
    have hll : llbcBorrowsOutAtNested r τ_i v_llbc = [] := by
      clear hwt hfacts hnsum
      induction τ_i generalizing v_llbc with
      | pair τ₀ τ₁ ih₀ ih₁ =>
        cases v_llbc with
        | pair l₀ l₁ =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          simp [llbcBorrowsOutAtNested, ih₀ hnoReg.1 (v_llbc := l₀), ih₁ hnoReg.2 (v_llbc := l₁)]
        | _ => rfl
      | refMut ρ' _ _ =>
        cases v_llbc with
        | borrowMut _ _ =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have hne : (ρ' == r) = Bool.false :=
            Bool.eq_false_iff.mpr fun h => by
              obtain rfl := beq_iff_eq.mp h
              simp at hnoReg
          simp [llbcBorrowsOutAtNested, hne]
        | _ => rfl
      | _ => cases v_llbc <;> rfl
    rw [hll]; exact .nil
  | @pair allowAny' v₀ v₁ τ₀ τ₁ dir₀ dir₁ _ _ _ _ _ _ h₀ h₁ ih₀ ih₁ =>
    subst ha
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true] at hnsum
    cases hwt with
    | symbolic hnb hp _ _ =>
      obtain ⟨hd_nil, _⟩ := projInputDag_isPlainVal_eq_nil hnb hp (.pair h₀ h₁)
      have hll : llbcBorrowsOutAtNested r (.pair τ₀ τ₁) v_llbc = [] :=
        llbcBorrowsOutAtNested_eq_nil_of_hasBorrows_false hnb
      rw [hd_nil, hll]; exact .nil
    | pair hw₀ hw₁ =>
      obtain ⟨l0, l1, rfl, hf0, hf1⟩ := hfacts
      dsimp only [llbcBorrowsOutAtNested]; rw [List.flatMap_append]
      exact (ih₀ hf0 hnsum.1 rfl hw₀).append (ih₁ hf1 hnsum.2 rfl hw₁)
  | @sumLeft allowAny' v_s τ₁' τ₀ τ₁ dir_s nest_s projs_s pipe_s h_s heq₁ hnm _ =>
    subst ha
    have hll : llbcBorrowsOutAtNested r (.sum τ₀ τ₁) v_llbc = [] := by cases v_llbc <;> rfl
    have hpi' : ProjInputDag Ω r Bool.false (.left v_s τ₁') (.sum τ₀ τ₁) dir_s nest_s projs_s pipe_s :=
      .sumLeft h_s heq₁ hnm
    have hdn := projInputDag_dir_eq_nil_of_giveBack_none hpi' hnm
    rw [List.flatMap_append, List.append_eq_nil_iff] at hdn
    rw [hll, hdn.1]; exact .nil
  | @sumRight allowAny' v_s τ₀' τ₀ τ₁ dir_s nest_s projs_s pipe_s h_s heq₀ hnm _ =>
    subst ha
    have hll : llbcBorrowsOutAtNested r (.sum τ₀ τ₁) v_llbc = [] := by cases v_llbc <;> rfl
    have hpi' : ProjInputDag Ω r Bool.false (.right v_s τ₀') (.sum τ₀ τ₁) dir_s nest_s projs_s pipe_s :=
      .sumRight h_s heq₀ hnm
    have hdn := projInputDag_dir_eq_nil_of_giveBack_none hpi' hnm
    rw [List.flatMap_append, List.append_eq_nil_iff] at hdn
    rw [hll, hdn.1]; exact .nil
  | shared _ =>
    have hll : ∀ (ρ_s : RegionVar) (τ_s : Ty), llbcBorrowsOutAtNested r (.ref ρ_s τ_s) v_llbc = [] :=
      fun _ _ => by cases v_llbc <;> rfl
    rw [hll]; exact .nil
  | @sharedOpaque _ _ ρ_b _ _ _ _ _ _ _ =>
    have hll : ∀ τ_s, llbcBorrowsOutAtNested r (.ref ρ_b τ_s) v_llbc = [] :=
      fun _ => by cases v_llbc <;> rfl
    rw [hll]
    by_cases hr : r == ρ_b <;> simp [hr, activeBorrowMutTys]
  | @sharedNested allowAny' ℓ ρ_b τ_b τ_in' v_shr dir_in nest_in projs_in pipe_in hbor hunf heq hfind hinner _ =>
    subst ha
    have hll : llbcBorrowsOutAtNested r (.ref ρ_b τ_in') v_llbc = [] := by cases v_llbc <;> rfl
    have hpi' : ProjInputDag Ω r Bool.false (.borrowShr ℓ τ_b) (.ref ρ_b τ_in')
        ((if r == ρ_b then [.borrowShr ℓ τ_in'] else []) ++ dir_in) nest_in projs_in pipe_in :=
      .sharedNested hbor hunf heq hfind hinner
    have hdn := projInputDag_dir_eq_nil_of_giveBack_none hpi' rfl
    rw [List.flatMap_append, List.append_eq_nil_iff] at hdn
    rw [hll, hdn.1]; exact .nil
  | «mut» _ =>
    subst ha
    obtain ⟨v_l, rfl, _⟩ := hfacts
    simp [llbcBorrowsOutAtNested, activeBorrowMutTys, Val.ty]
  | @mutNested allowAny' ℓ _ ρ' τ_in _ _ _ _ _ _ _ _ =>
    subst ha
    obtain ⟨v_l, rfl, _⟩ := hfacts
    dsimp only [llbcBorrowsOutAtNested]
    by_cases hr : r == ρ'
    · have hr' : (ρ' == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeBorrowMutTys, Val.ty]
    · have hr' : (ρ' == r) = Bool.false :=
        Bool.eq_false_iff.mpr fun h => hr (beq_iff_eq.mpr (beq_iff_eq.mp h).symm)
      simp [hr, hr']
  | @symProj allowAny' σ τ_sv τ_sp hreg hflat heq hhead hnoRef =>
    have hll : llbcBorrowsOutAtNested r τ_sp v_llbc = [] := by
      cases τ_sp <;> simp [Ty.isSymProjHeadDag] at hhead <;> cases v_llbc <;> rfl
    rw [hll]; exact .nil
  | symProjInner _ _ _ _ => cases ha

private theorem llbcDagPendingLoansAt_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ (τ : Ty) (v_llbc : LLBC.Val), τ.containsRegion r = Bool.false → llbcDagPendingLoansAt r τ v_llbc = []
  | .pair τ₀ τ₁, .pair l₀ l₁, h => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [llbcDagPendingLoansAt, llbcDagPendingLoansAt_eq_nil_of_containsRegion_false τ₀ l₀ h.1,
      llbcDagPendingLoansAt_eq_nil_of_containsRegion_false τ₁ l₁ h.2]
  | .refMut _ τ_in, .borrowMut _ _, h => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [llbcDagPendingLoansAt, h.2]
  | .pair _ _, .lit _, _ | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _ | .pair _ _, .bot _, _
  | .pair _ _, .loanMut _ _, _ | .pair _ _, .borrowMut _ _, _ | .pair _ _, .loanShr _ _, _
  | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowRes _, _ | .pair _ _, .loc _ _, _
  | .pair _ _, .ptr _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .unsafeCell _ _ _, _
  | .pair _ _, .unsafeCellShr _ _ _, _ | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .adtShr _ _ _, _ => rfl
  | .refMut _ _, .lit _, _ | .refMut _ _, .left _ _, _ | .refMut _ _, .right _ _, _ | .refMut _ _, .pair _ _, _
  | .refMut _ _, .bot _, _ | .refMut _ _, .loanMut _ _, _ | .refMut _ _, .loanShr _ _, _
  | .refMut _ _, .borrowShr _, _ | .refMut _ _, .borrowRes _, _ | .refMut _ _, .loc _ _, _
  | .refMut _ _, .ptr _, _ | .refMut _ _, .rawPtr _ _, _ | .refMut _ _, .unsafeCell _ _ _, _
  | .refMut _ _, .unsafeCellShr _ _ _, _ | .refMut _ _, .adt _ _ _ _, _ | .refMut _ _, .adtShr _ _ _, _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .sum _ _, _, _ | .adt _, _, _ | .ref _ _, _, _ => rfl

private theorem projInputDag_pendingLoans_match {Ω : State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgDag Ω regions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSumDag = Bool.true →
      ProjInputDag Ω r Bool.false v τ dir nest projs pipe →
      llbcDagPendingLoansAt r τ v_llbc =
        pipe.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      ∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r] := by
  intro v τ v_llbc dir nest projs pipe hwt hfacts hnsum hpi
  generalize ha : Bool.false = allowAny at hwt hpi
  induction hpi generalizing v_llbc with
  | @ignore _ _ τ_i hnoReg =>
    exact ⟨llbcDagPendingLoansAt_eq_nil_of_containsRegion_false τ_i v_llbc hnoReg, fun _ hp => by cases hp⟩
  | @pair allowAny' v₀ v₁ τ₀ τ₁ _ _ _ _ _ _ pipe₀ pipe₁ h₀ h₁ ih₀ ih₁ =>
    subst ha
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true] at hnsum
    cases hwt with
    | symbolic hnb _ _ _ =>
      have hnn := hasNestedMutDag_false_of_hasBorrows_false hnb
      obtain ⟨_, hpi_nil⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnn (.pair h₀ h₁)
      rw [hpi_nil]
      exact ⟨llbcDagPendingLoansAt_eq_nil_of_hasNestedMutDag_false hnn, fun _ hp => by cases hp⟩
    | pair hw₀ hw₁ =>
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hl0, hm0⟩ := ih₀ hf0 hnsum.1 rfl hw₀
      obtain ⟨hl1, hm1⟩ := ih₁ hf1 hnsum.2 rfl hw₁
      refine ⟨by dsimp only [llbcDagPendingLoansAt]; rw [List.filterMap_append, hl0, hl1], fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp0 | hp1
      · exact hm0 p hp0
      · exact hm1 p hp1
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ _ h₀ _ _ _ =>
    subst ha
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hnn : (Ty.sum τ₀ τ₁).hasNestedMutDag = Bool.false := by
      simp [Ty.hasNestedMutDag, hnsum.1.1.1, hnsum.1.1.2]
    obtain ⟨_, hpi_nil⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnsum.1.1.1 h₀
    rw [hpi_nil]
    exact ⟨llbcDagPendingLoansAt_eq_nil_of_hasNestedMutDag_false hnn, fun _ hp => by cases hp⟩
  | @sumRight _ _ _ τ₀ τ₁ _ _ _ _ h₁ _ _ _ =>
    subst ha
    simp only [Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hnn : (Ty.sum τ₀ τ₁).hasNestedMutDag = Bool.false := by
      simp [Ty.hasNestedMutDag, hnsum.1.1.1, hnsum.1.1.2]
    obtain ⟨_, hpi_nil⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnsum.1.1.2 h₁
    rw [hpi_nil]
    exact ⟨llbcDagPendingLoansAt_eq_nil_of_hasNestedMutDag_false hnn, fun _ hp => by cases hp⟩
  | shared _ | sharedOpaque _ _ _ _ _ =>
    exact ⟨by cases v_llbc <;> rfl, fun _ hp => by cases hp⟩
  | @sharedNested _ _ _ _ τ_in' _ _ _ _ _ _ hunf _ _ hinner _ =>
    have hnn := hasNestedMutDag_false_of_canUnfoldShared_dag hunf
    obtain ⟨_, hpi_nil⟩ := projInputDag_isNested_eq_nil_of_hasNestedMutDag_false rfl hnn hinner
    rw [hpi_nil]
    exact ⟨by cases v_llbc <;> rfl, fun _ hp => by cases hp⟩
  | «mut» _ =>
    subst ha
    obtain ⟨_, rfl, _⟩ := hfacts
    simp [llbcDagPendingLoansAt]
  | @mutNested _ ℓ _ ρ' τ_in _ _ _ _ hbor hshape _ _ =>
    obtain ⟨_, rfl, _⟩ := hfacts
    dsimp only [llbcDagPendingLoansAt]
    have hne_sym : (ρ' != r) = (r != ρ') := bne_comm
    rw [hne_sym, hbor, hshape]
    by_cases hcond : r != ρ' && τ_in.containsRegion r
    · simp [hcond]
    · have hcf : (r != ρ' && τ_in.containsRegion r) = Bool.false := Bool.eq_false_iff.mpr hcond
      simp [hcf]
  | @symProj _ _ _ τ_sp _ _ _ hhead _ =>
    exact ⟨by cases τ_sp <;> simp [Ty.isSymProjHeadDag] at hhead <;> cases v_llbc <;> rfl,
      fun _ hp => by cases hp⟩
  | symProjInner _ _ _ _ => cases ha

theorem llbcDagPendingLoansListAt_eq_flatMap (r : RegionVar) :
    ∀ (ps : List (Var × Ty)) (vs : List LLBC.Val),
      llbcDagPendingLoansListAt r ps vs =
        (ps.zip vs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2
  | [], _ => by simp [llbcDagPendingLoansListAt]
  | _ :: _, [] => by simp [llbcDagPendingLoansListAt]
  | _ :: ps, _ :: vs => by
    simp only [llbcDagPendingLoansListAt, List.zip_cons_cons, List.flatMap_cons,
      llbcDagPendingLoansListAt_eq_flatMap r ps vs]

theorem callArgsDag_extract {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup) :
    ∀ {vs : List Val} {τs : List Ty},
      WellTypedArgsDag Ω regions vs τs →
      τs.all Ty.noNestedMutInSumDag = Bool.true →
      τs.all Ty.noDeepAdtShr = Bool.true →
      (∀ r ∈ regions, τs.flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] ∨
        τs.all (fun τ => !τ.mayEmitDirectMutProjDag r) = Bool.true) →
      (∀ r ∈ regions, τs.all (Ty.nestedParamInnerCleanDag r) = Bool.true) →
      (∀ r ∈ regions, nestedArgMutOrderListAuxDag r vs τs = Bool.true) →
    ∀ {fs : List FracMap} {f_pool : FracMap} {llbcs : List LLBC.Val} {hvs : List DataVal}
      {pls : List PL.PLVal} {us : List LLBC.Unnamed},
      fs.length = vs.length → llbcs.length = vs.length → hvs.length = vs.length →
      pls.length = vs.length → us.length = vs.length →
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) →
      ([∗list] p ∈ vs.zip (fs.zip (llbcs.zip (hvs.zip (pls.zip us)))),
        LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
        symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
        (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ∗
      shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      ∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
        (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
        (f_pool' : FracMap),
        ⌜List.Forall₂ (fun τ v_hv => TyMatchesLLBCDag τ v_hv.1 v_hv.2) τs (llbcs.zip hvs) ∧
          ShrTokMatch allShrs
            ((τs.zip (llbcs.zip hvs)).flatMap fun q => llbcShrLeavesDag q.1 q.2.1 q.2.2) ∧
          allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
          (∀ acc, fs.foldl FracMap.add acc = FracMap.add acc (shrFoldNested envInShrs)) ∧
          f_pool = FracMap.add (shrFoldNested poolInShrs) f_pool' ∧
          (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
          (∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
            ps.map Prod.snd = τs →
            ProjInputsDag Ω r vs τs ps_dir ps_nest projs_in pipe_in →
            List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
              (llbcBorrowsOutListAtNested r ps llbcs)
              (ps_dir.flatMap activeBorrowMutTys) ∧
            ((ps.zip llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
              pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
            (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
            ((ps.zip llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
            TyFlattenTargetMatchDagList r
              (((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
            TyFlattenTargetMatchDagList r
              ((((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) ∧
          (∀ r ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω r vs τs ps_dir ps_nest projs_in pipe_in →
            ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
              ∃ x ∈ envInShrs ++ poolInShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
          (∀ x ∈ envInShrs ++ poolInShrs,
            (x.1 ∈ regions ∨
              (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
            Ω.containsLoanShr x.2.1 ∧
            ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
          (∀ x ∈ symShrs, x.1 ∈ regions)⌝ ∗
        ([∗list] p ∈ pls.zip (llbcs.zip us),
          LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ∗
        rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        shrTokBag (GF := GF) γt L S f_pool' ls_pool ∗
        ⌜∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsDag Ω r vs τs ps_dir ps_nest projs_in pipe_in →
          ∀ (ctx : NestedResCtx GF),
            (∀ p ∈ ps_nest.flatMap activeBorrowMutTys,
              isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx.resBor p.1 v shr) →
            ∀ hvs, hvs.length =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
            concreteProjMut (GF := GF) γt r
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
              absMutBorrowOutputsNested (GF := GF) γt L ctx
                (ps_nest.flatMap activeBorrowMutTys)
                (flattenDataValsToTys
                  (((ps.zip (vs.zip llbcs)).flatMap fun q =>
                    llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
                  ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)⌝ ∗
        ⌜∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsDag Ω r vs τs ps_dir ps_nest projs_in pipe_in →
          ∀ hvs, hvs.length =
            (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
            concreteProjMut (GF := GF) γt r
              (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
              absProjMutOutputs (GF := GF) γt S_sym projs_in
                (flattenDataValsToTys
                  ((((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((ps.zip (vs.zip llbcs)).flatMap fun q =>
                      llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
                  ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)⌝ ∗
        ⌜∀ r ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsDag Ω r vs τs ps_dir ps_nest projs_in pipe_in →
          rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
            concreteProjShr γt r
              ((ps.zip llbcs).flatMap fun q =>
                adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) ⊢
            absProjShrOutputs γt S_sym projs_in⌝ := by
  intro vs τs hwt
  induction hwt with
  | nil =>
    intro _ _ _ _ _ fs f_pool llbcs hvs pls us hlf hll hlh hlp hlu hf_cov hf_pos
    cases fs with | cons => cases hlf | nil => ?_
    cases llbcs with | cons => cases hll | nil => ?_
    cases hvs with | cons => cases hlh | nil => ?_
    cases pls with | cons => cases hlp | nil => ?_
    cases us with | cons => cases hlu | nil => ?_
    iintro ⟨_, Hpool⟩
    iexists [], [], [], [], f_pool
    isplitl []
    · ipureintro
      refine ⟨.nil, .nil, List.Perm.nil,
        (fun acc => by simp [shrFoldNested, FracMap.add_empty]),
        (by simp [shrFoldNested, FracMap.empty_add]), hf_cov, hf_pos,
        ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi
        cases ps with | cons => cases hps | nil => ?_
        cases hpi
        exact ⟨.nil, rfl, (fun _ h => by cases h), rfl, .nil, .nil⟩
      · intro r ps_dir ps_nest projs_in pipe_in hpi ℓ
        cases hpi; simp
    isplitl []; · (dsimp only [List.zip_nil_left, bigSepL]; exact .rfl)
    isplitl []; · exact .rfl
    isplitl [Hpool]; · iexact Hpool
    isplitl []
    · ipureintro
      intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi ctx _ hvs_p hlen_p
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; cases hvs_p with | cons => cases hlen_p | nil => exact BI.Affine.affine
    isplitl []
    · ipureintro
      intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi hvs_p hlen_p
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; cases hvs_p with | cons => cases hlen_p | nil => exact BI.Affine.affine
    · ipureintro
      intro r ps_dir ps_nest projs_in pipe_in ps hps hpi
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; exact BI.Affine.affine
  | @cons v vs τ τs hhead htail ih =>
    intro hnsum hnoDeep hnoMix hclean hord fs f_pool llbcs hvs pls us hlf hll hlh hlp hlu hf_cov hf_pos
    cases fs with | nil => cases hlf | cons f0 fs1 => ?_
    cases llbcs with | nil => cases hll | cons l0 llbcs1 => ?_
    cases hvs with | nil => cases hlh | cons hv0 hvs1 => ?_
    cases pls with | nil => cases hlp | cons pl0 pls1 => ?_
    cases us with | nil => cases hlu | cons u0 us1 => ?_
    simp only [List.all_cons, Bool.and_eq_true] at hnsum hnoDeep
    have hnoMix0 : ∀ r ∈ regions, τ.nestedMutInnerDataTysAtDag r = [] ∨ τ.mayEmitDirectMutProjDag r = Bool.false := by
      intro r hr
      rcases hnoMix r hr with hm | hm
      · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm; exact .inl hm.1
      · simp only [List.all_cons, Bool.and_eq_true] at hm; exact .inr (by simpa using hm.1)
    have hnoMix1 : ∀ r ∈ regions, τs.flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] ∨
        τs.all (fun τ' => !τ'.mayEmitDirectMutProjDag r) = Bool.true := by
      intro r hr
      rcases hnoMix r hr with hm | hm
      · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm; exact .inl hm.2
      · simp only [List.all_cons, Bool.and_eq_true] at hm; exact .inr hm.2
    have hclean0 : ∀ r ∈ regions, τ.nestedParamInnerCleanDag r = Bool.true := fun r hr => by
      have := hclean r hr; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.1
    have hclean1 : ∀ r ∈ regions, τs.all (Ty.nestedParamInnerCleanDag r) = Bool.true := fun r hr => by
      have := hclean r hr; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.2
    have hord0 : ∀ r ∈ regions, nestedArgMutOrderAuxDag r v τ = Bool.true := fun r hr => by
      have := hord r hr; simp only [nestedArgMutOrderListAuxDag, Bool.and_eq_true] at this; exact this.1.1
    have hord1 : ∀ r ∈ regions, nestedArgMutOrderListAuxDag r vs τs = Bool.true := fun r hr => by
      have := hord r hr; simp only [nestedArgMutOrderListAuxDag, Bool.and_eq_true] at this; exact this.2
    dsimp only [List.zip_cons_cons, bigSepL]
    iintro ⟨⟨⟨Hconc0, Hanon0, Hsb0, ⟨%ρ0, Hov0⟩⟩, Hrest⟩, Hpool⟩
    icases (ownValFrac_peek_argFacts (τ := τ) (L := L) (S := S) (S_sym := S_sym)
        (f := f0) (v_llbc := l0) (hv := hv0)) $$ Hov0 with
      ⟨%hfacts0, Hov0⟩
    ihave H_ex := (ownValFrac_wellTypedArgDag_extract (f := f0) (f_pool := f_pool) (v_llbc := l0)
        (hv := hv0) hval hall huniq hls_nd hhead hnsum.1 hnoDeep.1 hf_cov hf_pos) $$
      [Hov0 Hsb0 Hpool]
    · isplitl [Hov0]; · iexact Hov0
      isplitl [Hsb0]; · iexact Hsb0
      iexact Hpool
    icases H_ex with ⟨%env0, %pool0, %sym0, %all0, %f_pool1,
      ⟨%hm0, %hsm0, %hp0, %hf0, %hfp0, %hcov1, %hpos1, %hin0, %hsym0, %hsr0, %hsh0⟩,
      Hraw0, Hpool1⟩
    icases (ih hnsum.2 hnoDeep.2 hnoMix1 hclean1 hord1
        (Nat.succ.inj hlf) (Nat.succ.inj hll) (Nat.succ.inj hlh)
        (Nat.succ.inj hlp) (Nat.succ.inj hlu) hcov1 hpos1) $$ [Hrest Hpool1] with
      ⟨%env1, %pool1, %sym1, %all1, %f_pool2,
        ⟨%hm1, %hsm1, %hp1, %hf1, %hfp1, %hcov2, %hpos2, %hreg1, %hsr1, %hin1, %hsym1⟩,
        Hlist1, Hraw1, Hpool2, %hconcMut1, %hprojMut1, %hprojShr1⟩
    · isplitl [Hrest]; · iexact Hrest
      iexact Hpool1
    iexists (env0 ++ env1), (pool0 ++ pool1), (sym0 ++ sym1), (all0 ++ all1), f_pool2
    isplitl []
    · ipureintro
      refine ⟨.cons hm0 hm1, ?_, ?_, fun acc => ?_, ?_, hcov2, hpos2, ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        simp only [llbcShrLeavesDag_eq_llbcShrLeaves] at hsm0 hsm1 ⊢
        exact ShrTokMatch.append hsm0 hsm1
      · refine (List.Perm.append hp0 hp1).trans ?_
        have hswap : List.Perm
            (((env0 ++ pool0).map (fun x => (x.1, L x.2.1, x.2.2)) ++ sym0) ++
              ((env1 ++ pool1).map (fun x => (x.1, L x.2.1, x.2.2)) ++ sym1))
            (((env0 ++ pool0) ++ (env1 ++ pool1)).map (fun x => (x.1, L x.2.1, x.2.2)) ++ (sym0 ++ sym1)) := by
          rw [List.map_append (l₁ := env0 ++ pool0), List.append_assoc, List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        refine hswap.trans (List.Perm.append_right _ (List.Perm.map _ ?_))
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm)
      · rw [List.foldl_cons, hf1 (FracMap.add acc f0), hf0, shrFoldNested_append, FracMap.add_assoc]
      · rw [hfp0, hfp1, shrFoldNested_append, FracMap.add_assoc]
      · intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi
        cases ps with | nil => cases hps | cons p0 ps1 => ?_
        simp only [List.map_cons, List.cons.injEq] at hps
        rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
        cases hpi with
        | cons hpi0 hpi1 =>
          rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
          obtain ⟨hkp_tl, hpend_tl, hpendm_tl, hsplit_tl, htf_c_tl, htf_s_tl⟩ :=
            hreg1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
          obtain ⟨hpend_hd, hpendm_hd⟩ :=
            projInputDag_pendingLoans_match hhead hfacts0 hnsum.1 hpi0
          have hkp_hd := projInputDag_borrowsOut_match hhead hfacts0 hnsum.1 hpi0
          obtain ⟨htf_c0, _, htf_s0, _⟩ := projInputDag_mutProj_match (GF := GF) (γt := γt)
            hhead hfacts0 hnsum.1 (hclean0 r hr) (hord0 r hr) (hnoMix0 r hr) hpi0
          have hsp0 := llbcDagParamMutSlots_split_of_wellTyped hhead hfacts0 hnsum.1
            (hclean0 r hr) (hord0 r hr)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [llbcBorrowsOutListAtNested]; rw [List.flatMap_append]
            exact hkp_hd.append hkp_tl
          · simp only [List.zip_cons_cons, List.flatMap_cons]
            rw [List.filterMap_append, hpend_hd, hpend_tl]
          · intro p hp
            rcases List.mem_append.mp hp with hp_a | hp_b
            · exact hpendm_hd p hp_a
            · exact hpendm_tl p hp_b
          · simp only [List.zip_cons_cons, List.flatMap_cons]
            rw [hsp0, hsplit_tl]
            have hord_r := hord r hr
            simp only [nestedArgMutOrderListAuxDag, Bool.and_eq_true, Bool.not_eq_true'] at hord_r
            rcases Bool.and_eq_false_iff.mp hord_r.1.2 with hsym0_f | hconc1_f
            · rw [llbcDagParamMutSlotsSym_eq_nil_of_valHasSym_false p0.2 v l0 hsym0_f]; simp
            · have hconc1_nil :=
                flatMap_llbcDagParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false
                  (r := r) (llbcs := llbcs1) hps1_eq hconc1_f
              rw [hconc1_nil]; simp
          · simp only [List.zip_cons_cons, List.flatMap_cons, List.flatMap_append, List.map_append]
            exact htf_c0.append htf_c_tl
          · simp only [List.filterMap_append, List.map_append]
            rcases hnoMix r hr with hm | hm
            · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm
              have hsy0 := llbcDagParamMutSlotsSym_eq_nil_of_tys_nil p0.2 v l0 hm.1
              have hsy1 := flatMap_llbcDagParamMutSlotsSym_eq_nil_of_tys_nil (r := r) (vs := vs) (llbcs := llbcs1) hps1_eq hm.2
              rw [hsy0, List.append_nil] at htf_s0
              rw [hsy1, List.append_nil] at htf_s_tl
              simp only [List.zip_cons_cons, List.flatMap_cons, hsy0, hsy1, List.map_nil, List.append_nil, List.map_append]
              exact htf_s0.append htf_s_tl
            · simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hm
              rw [mayEmitDirectMutProjDag_eq] at hm
              have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := l0) hm.1
              have hd1 := flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmitDag_false (r := r) (llbcs := llbcs1) hps1_eq hm.2
              rw [hd0, List.nil_append] at htf_s0
              rw [hd1, List.nil_append] at htf_s_tl
              simp only [List.zip_cons_cons, List.flatMap_cons, hd0, hd1, List.nil_append, List.map_append]
              exact htf_s0.append htf_s_tl
      · intro r ps_dir ps_nest projs_in pipe_in hpi ℓ
        cases hpi with
        | cons hpi0 hpi1 =>
          rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
          have h_split :
              (((dir0 ++ dir1) ++ (nest0 ++ nest1)).any (Val.containsBorrowShrRes ℓ) = Bool.true) ↔
              (((dir0 ++ nest0).any (Val.containsBorrowShrRes ℓ) = Bool.true) ∨
                ((dir1 ++ nest1).any (Val.containsBorrowShrRes ℓ) = Bool.true)) := by
            simp only [List.any_append, Bool.or_eq_true]
            refine ⟨?_, ?_⟩
            · rintro ((h | h) | (h | h))
              · exact .inl (.inl h)
              · exact .inr (.inl h)
              · exact .inl (.inr h)
              · exact .inr (.inr h)
            · rintro ((h | h) | (h | h))
              · exact .inl (.inl h)
              · exact .inr (.inl h)
              · exact .inl (.inr h)
              · exact .inr (.inr h)
          rw [h_split, projInputDag_any_containsBorrowShrRes_eq_valHasShrAtDag hpi0,
            hsr0 r ℓ, hsr1 r _ _ _ _ hpi1 ℓ]
          simp only [List.mem_append]
          constructor
          · rintro (⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩)
            · exact ⟨x, hx.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h)), h1, h2⟩
            · exact ⟨x, hx.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h)), h1, h2⟩
          · rintro ⟨x, (hx | hx) | (hx | hx), h1, h2⟩
            · exact .inl ⟨x, .inl hx, h1, h2⟩
            · exact .inr ⟨x, .inl hx, h1, h2⟩
            · exact .inl ⟨x, .inr hx, h1, h2⟩
            · exact .inr ⟨x, .inr hx, h1, h2⟩
      · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
        · rcases List.mem_append.mp hx0 with hx0' | hx0'
          · exact ⟨(hin0 x (List.mem_append.mpr (.inl hx0'))).1,
              (hin0 x (List.mem_append.mpr (.inl hx0'))).2.2⟩
          · exact hin1 x (List.mem_append.mpr (.inl hx0'))
        · rcases List.mem_append.mp hx1 with hx1' | hx1'
          · exact ⟨(hin0 x (List.mem_append.mpr (.inr hx1'))).1,
              (hin0 x (List.mem_append.mpr (.inr hx1'))).2.2⟩
          · exact hin1 x (List.mem_append.mpr (.inr hx1'))
      · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
        · exact hsym0 x hx0
        · exact hsym1 x hx1
    isplitl [Hconc0 Hanon0 Hlist1]
    · dsimp only [List.zip_cons_cons, bigSepL]; iframe Hconc0 Hanon0 Hlist1
    isplitl [Hraw0 Hraw1]
    · rw [List.map_append]; iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr; iframe Hraw0 Hraw1
    isplitl [Hpool2]; · iexact Hpool2
    isplitl []
    · ipureintro
      intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi ctx hres hvs_p hlen_p
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        obtain ⟨htf_c0, hc_0, _, _⟩ := projInputDag_mutProj_match (GF := GF) hhead hfacts0 hnsum.1
          (hclean0 r hr) (hord0 r hr) (hnoMix0 r hr) hpi0
        obtain ⟨_, _, _, _, htf_c_tl, _⟩ := hreg1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
        simp only [List.zip_cons_cons, List.flatMap_cons, List.flatMap_append] at hres hlen_p ⊢
        have hc0' := hc_0 ctx (fun p hp => hres p (List.mem_append_left _ hp))
        have hc1' := hconcMut1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1 ctx
          (fun p hp => hres p (List.mem_append_right _ hp))
        exact concreteProjMut_flatten_append_nest_dag (hm₀ := htf_c0) (hm₁ := htf_c_tl)
          hc0' hc1' hlen_p
    isplitl []
    · ipureintro
      intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi hvs_p hlen_p
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        obtain ⟨_, _, htf_s0, hpe_c0⟩ := projInputDag_mutProj_match (GF := GF) hhead hfacts0 hnsum.1
          (hclean0 r hr) (hord0 r hr) (hnoMix0 r hr) hpi0
        obtain ⟨_, _, _, _, _, htf_s_tl⟩ := hreg1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
        have hpe_tl := hprojMut1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
        rcases hnoMix r hr with hm | hm
        · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm
          have hsy0 := llbcDagParamMutSlotsSym_eq_nil_of_tys_nil p0.2 v l0 hm.1
          have hsy1 := flatMap_llbcDagParamMutSlotsSym_eq_nil_of_tys_nil (r := r) (vs := vs) (llbcs := llbcs1) hps1_eq hm.2
          rw [hsy0, List.append_nil] at htf_s0 hpe_c0
          rw [hsy1, List.append_nil] at htf_s_tl
          simp only [List.zip_cons_cons, List.flatMap_cons] at hlen_p ⊢
          rw [hsy0, hsy1, List.append_nil, List.append_nil] at hlen_p ⊢
          have hpe_tl' : ∀ hvs', hvs'.length = ((ps1.zip llbcs1).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
              concreteProjMut (GF := GF) γt r ((ps1.zip llbcs1).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs' ⊢
                absProjMutOutputs (GF := GF) γt S_sym projs1
                  (flattenDataValsToTys
                    (((ps1.zip llbcs1).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).map
                      fun q => giveBackDataTy [r] q.1)
                    ((projs1.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs') := fun hvs' hl' => by
            have := hpe_tl hvs' (by rw [hsy1, List.append_nil]; exact hl')
            rwa [hsy1, List.append_nil] at this
          exact concreteProjMut_flatten_append_sym_dag (hm₀ := htf_s0) (_hm₁ := htf_s_tl)
            hpe_c0 hpe_tl' hlen_p
        · simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hm
          rw [mayEmitDirectMutProjDag_eq] at hm
          have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := l0) hm.1
          have hd1 := flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmitDag_false (r := r) (llbcs := llbcs1) hps1_eq hm.2
          rw [hd0, List.nil_append] at htf_s0 hpe_c0
          rw [hd1, List.nil_append] at htf_s_tl
          simp only [List.zip_cons_cons, List.flatMap_cons] at hlen_p ⊢
          rw [hd0, hd1, List.nil_append, List.nil_append] at hlen_p ⊢
          have hpe_tl' : ∀ hvs', hvs'.length =
                ((ps1.zip (vs.zip llbcs1)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2).length →
              concreteProjMut (GF := GF) γt r
                ((ps1.zip (vs.zip llbcs1)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) hvs' ⊢
                absProjMutOutputs (GF := GF) γt S_sym projs1
                  (flattenDataValsToTys
                    (((ps1.zip (vs.zip llbcs1)).flatMap fun q =>
                      llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
                    ((projs1.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs') := fun hvs' hl' => by
            have := hpe_tl hvs' (by rw [hd1, List.nil_append]; exact hl')
            rwa [hd1, List.nil_append] at this
          exact concreteProjMut_flatten_append_sym_dag (hm₀ := htf_s0) (_hm₁ := htf_s_tl)
            hpe_c0 hpe_tl' hlen_p
    · ipureintro
      intro r ps_dir ps_nest projs_in pipe_in ps hps hpi
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        simp only [List.zip_cons_cons, List.flatMap_cons]
        rw [shrTokAt_append_ns]
        iintro ⟨Hshr, Hcp⟩
        icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hshr with ⟨Hs0, Hs1⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hcp with ⟨Hc0, Hc1⟩
        ihave Hp0 := hsh0 r dir0 nest0 projs0 pipe0 hpi0 $$ [Hs0 Hc0]
        · iframe Hs0 Hc0
        ihave Hp1 := hprojShr1 r dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1 $$ [Hs1 Hc1]
        · iframe Hs1 Hc1
        iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym))
        iframe Hp0 Hp1

end DagCallArgs
end LeanDev.LLBCSharp.IrisWP
