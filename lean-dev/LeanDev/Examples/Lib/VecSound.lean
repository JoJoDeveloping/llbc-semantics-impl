import LeanDev.Examples.Lib.Vec

/-!
# Soundness Proofs for Type-Parametric `Vec<τ>` (`LeanDev/Examples/Lib/VecSound.lean`)

Provides:
- **Section 1**: `ownVal` / `ownValCells` / `shrValCells` and element ownership bridges for `Vec<τ>`.
- **Section 2**: `ConcreteAbsInterpG` backward-closure lemmas (`vecMutOut_concreteAbsInterpG`,
  `vecIndexBack_concreteAbsInterpG`, `vecIndexMutBack_concreteAbsInterpG`).
- **Section 3**: Parametric `ExternFnBodySound` theorems for all 7 `Vec<τ>` operations
  (`vecNew_externFnBodySound`, `vecLen_externFnBodySound`, `vecPush_externFnBodySound`,
  `vecPop_externFnBodySound`, `vecIndex_externFnBodySound`, `vecIndexMut_externFnBodySound`,
  `vecFree_externFnBodySound`).
- **Section 4**: Stage 1b `LinkedProgNested` lift helpers and concrete/nested sanity checks
  (`.int`, `.bool`, `.pair .int .int`, `.sum .unit .int`, and `.adt (vecSpec .int)`).
-/

namespace LeanDev.LLBC.VecLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Ownership & Value Bridges for `Vec<τ>` -/

section OwnershipBridges

theorem ownPlainValTy_to_llbc {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal} :
    LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v hv ↔
      LLBC.OwnPlainValTyLLBC τ v hv := by
  rw [LLBCSharp.IrisWP.OwnPlainValTy.to_llbc, UnsafeAutomation.toLLBCTy_toSymbolicTy]

theorem shrPlainValTy_to_llbc {τ : LLBC.Ty} {u : LLBC.Val} {hv : LLBCSharp.DataVal} :
    LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ) u hv ↔
      LLBC.ShrPlainValTyLLBC τ u hv := by
  rw [LLBCSharp.IrisWP.ShrPlainValTy.to_llbc, UnsafeAutomation.toLLBCTy_toSymbolicTy]

theorem ownVal_length_of_plain {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v hv)
    {γt : LLBC.ThreadId} {vs : PL.PLVal} :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢
      ⌜vs.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal γt v vs := by
  unfold LLBC.Iris.ownVal
  iintro ⟨Hconcr, Hno⟩
  icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
  have hvsz : v.sizeof = τ.sizeof := by
    have h1 := hp.sizeof_eq
    rwa [UnsafeAutomation.sizeof_toSymbolicTy] at h1
  isplitl []; · ipureintro; rw [hlen, hvsz]
  · iframe Hconcr Hno

theorem ownVal_vec_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {xs : List (tyModel τ).LeanTy} {ptrs : List PL.BlockId}
    (hsp : vecStackProp xs ptrs) :
    vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs ⊢
      LLBC.Iris.ownVal (GF := GF) γt
        (.adt (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
          (LLBC.toModelVal (.list .nat) ptrs)
          [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))])
        [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))] := by
  iintro Hheap
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  isplitl []
  · ipureintro; exact ⟨rfl, rfl⟩
  · isplitl []; · ipureintro; rfl
    rw [hadt τ hτ]
    dsimp only [vecSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
    unfold vecAdtOwn
    simp only [LLBC.ofModelVal_toModelVal]
    iframe Hheap
    ipureintro
    exact ⟨hτ, fun hs => LLBC.Iris.evalTySem_send hs,
      fun hs => LLBC.Iris.evalTySem_sync hs, hsp, trivial⟩

theorem ownVal_vec_elim {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {v : LLBC.Val} {vs : PL.PLVal} {xs : List (tyModel τ).LeanTy}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt (vecSpec τ)) v
      (.adt "Vec" (LLBC.toModelVal (.list (tyModel τ)) xs))) :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢
      ∃ ptrs : List PL.BlockId,
        ⌜vecStackProp xs ptrs ∧
          vs = [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]⌝ ∗
        vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          γt xs ptrs := by
  obtain ⟨mv, ownAux, vs_adt, rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  rw [hadt τ hτ]
  dsimp only [vecSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecAdtOwn
  simp only [LLBC.ofModelVal_toModelVal]
  cases LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨⟨%hvs_eq, _⟩, _, ⟨_, _, _, %hsp, %hvs_adt⟩, Hheap⟩
    subst hvs_eq hvs_adt
    iexists ptrs; iframe Hheap; ipureintro; exact ⟨hsp, rfl⟩

theorem ownValCells_vec_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {a : PL.Addr} {xs : List (tyModel τ).LeanTy} {ptrs : List PL.BlockId}
    (hsp : vecStackProp xs ptrs) :
    ⊢@{IProp GF}
      (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs -∗
      LLBC.Iris.ownValCells γt a
        (.adt (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
          (LLBC.toModelVal (.list .nat) ptrs)
          [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) := by
  iintro Hsl Hheap
  rw [LLBC.Iris.ownValCells.eq_def]
  isplitl []; · ipureintro; rfl
  rw [hadt τ hτ]
  dsimp only [vecSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecAdtOwn
  simp only [LLBC.ofModelVal_toModelVal]
  iframe Hsl Hheap
  ipureintro
  exact ⟨hτ, fun hs => LLBC.Iris.evalTySem_send hs,
    fun hs => LLBC.Iris.evalTySem_sync hs, hsp, trivial⟩

theorem ownValCells_vec_elim {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {a : PL.Addr} {v : LLBC.Val} {xs : List (tyModel τ).LeanTy}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt (vecSpec τ)) v
      (.adt "Vec" (LLBC.toModelVal (.list (tyModel τ)) xs))) :
    LLBC.Iris.ownValCells (GF := GF) γt a v ⊢
      ∃ ptrs : List PL.BlockId,
        ⌜vecStackProp xs ptrs⌝ ∗
        (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) ∗
        vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          γt xs ptrs := by
  obtain ⟨mv, ownAux, vs_adt, rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  rw [LLBC.Iris.ownValCells.eq_def]; dsimp only
  rw [hadt τ hτ]
  dsimp only [vecSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecAdtOwn
  simp only [LLBC.ofModelVal_toModelVal]
  cases LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨_, Hsl, ⟨_, _, _, %hsp, %hvs_adt⟩, Hheap⟩
    subst hvs_adt
    iexists ptrs; iframe Hsl Hheap; ipureintro; exact hsp

theorem shrValCells_vec_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr}
    {xs : List (tyModel τ).LeanTy} {ptrs : List PL.BlockId} {auxs : List LLBC.ModelVal}
    (hsp : vecStackProp xs ptrs) :
    ⊢@{IProp GF}
      (a ↦slice{.own q} [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) -∗
      vecHeapShr τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt q xs ptrs auxs -∗
      LLBC.Iris.shrValCells γt q a
        (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
          (encodeVecShrAux ptrs auxs)) := by
  iintro Hsl Hheap
  rw [LLBC.Iris.shrValCells.eq_def]; dsimp only
  rw [hadt τ hτ]
  dsimp only [vecSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecAdtShr
  rw [LLBC.ofModelVal_toModelVal, decodeVecShrAux_encodeVecShrAux]
  dsimp only
  iframe Hsl Hheap
  ipureintro
  exact ⟨hτ, fun hs => LLBC.Iris.evalTySem_send hs,
    fun hs => LLBC.Iris.evalTySem_sync hs, hsp⟩

theorem shrValCells_vec_elim {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {u : LLBC.Val} {xs : List (tyModel τ).LeanTy}
    (hp : LLBCSharp.IrisWP.ShrPlainValTy (.adt (vecSpec τ)) u
      (.adt "Vec" (LLBC.toModelVal (.list (tyModel τ)) xs))) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢
      ∃ (ptrs : List PL.BlockId) (auxs : List LLBC.ModelVal),
        ⌜u = .adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux ptrs auxs) ∧
          vecStackProp xs ptrs⌝ ∗
        (a ↦slice{.own q}
          [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) ∗
        vecHeapShr τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          γt q xs ptrs auxs := by
  obtain ⟨mv, shrAux, rfl, heq, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  rw [LLBC.Iris.shrValCells.eq_def]; dsimp only
  rw [hadt τ hτ]
  dsimp only [vecSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecAdtShr
  rw [LLBC.ofModelVal_toModelVal]
  cases hdec : decodeVecShrAux shrAux with
  | none => iintro Hfalse; iexfalso; iexact Hfalse
  | some pa =>
    rcases pa with ⟨ptrs, auxs⟩
    have haux_eq : shrAux = encodeVecShrAux ptrs auxs :=
      decodeVecShrAux_eq_some_iff.mp hdec
    subst haux_eq
    iintro ⟨⟨_, _, _, %hsp⟩, Hsl, Hheap⟩
    iexists ptrs, auxs; iframe Hsl Hheap; ipureintro; exact ⟨rfl, hsp⟩

theorem ownVal_to_vecElemOwnAt {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {γt : LLBC.ThreadId} {bi : PL.BlockId} {off : Nat}
    {x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)} {v_x : LLBC.Val} {vs_x : PL.PLVal}
    (hp_x : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_x
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)) :
    ⊢@{IProp GF}
      (⟨bi, off⟩ ↦slice vs_x) -∗
      LLBC.Iris.ownVal γt v_x vs_x -∗
      vecElemOwnAt τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt bi off (elemToModel τ x) := by
  iintro Hsl Hown
  icases (ownVal_length_of_plain hp_x) $$ Hown with ⟨%hlen, Hown⟩
  have hp_llbc : LLBC.OwnPlainValTyLLBC τ v_x
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x) :=
    ownPlainValTy_to_llbc.mp hp_x
  icases (ownVal_to_canon hp_llbc) $$ Hown with ⟨%v_c, %hc, Hown_c⟩
  have hdv_eq : LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x =
      elemDataVal τ (elemToModel τ x) := by
    simp [elemDataVal, modelToElem_elemToModel hτ]
  rw [hdv_eq] at hc
  unfold vecElemOwnAt
  iexists v_c, vs_x
  isplitl []; · ipureintro; exact ⟨hc, hlen⟩
  iframe Hsl
  iapply (LLBC.Iris.evalTySem_own_iff_ownVal hc.to_ownPlainValTyLLBC).mpr $$ Hown_c

theorem vecElemOwnAt_to_ownVal {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} {γt : LLBC.ThreadId} {bi : PL.BlockId} {off : Nat}
    {y : (tyModel τ).LeanTy} :
    vecElemOwnAt τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt bi off y ⊢
      ∃ (v_y : LLBC.Val) (vs_y : PL.PLVal),
        ⌜OwnCanonValTy τ v_y (elemDataVal τ y) ∧ vs_y.length = τ.sizeof⌝ ∗
        (⟨bi, off⟩ ↦slice vs_y) ∗
        LLBC.Iris.ownVal γt v_y vs_y := by
  unfold vecElemOwnAt
  iintro ⟨%v_y, %vs_y, ⟨%hc, %hlen⟩, Hsl, HI⟩
  iexists v_y, vs_y
  isplitl []; · ipureintro; exact ⟨hc, hlen⟩
  iframe Hsl
  iapply (LLBC.Iris.evalTySem_own_iff_ownVal hc.to_ownPlainValTyLLBC).mp $$ HI

theorem ownVal_pop_left {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) :
    ⊢@{IProp GF}
      LLBC.Iris.ownVal γt (LLBC.Val.left (.lit .unit) τ)
        (.false :: .lit .unit :: List.replicate (τ.sizeof - 1) .bot) := by
  have hpos := τ.sizeof_pos
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  isplit
  · iexists [.lit .unit], List.replicate (τ.sizeof - 1) PL.Cell.bot
    isplitl []
    · ipureintro
      refine ⟨rfl, ?_⟩
      simp [LLBC.Val.sizeof]
    · ipureintro; rfl
  · ipureintro; trivial

theorem ownVal_pop_right {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {τ : LLBC.Ty} {v : LLBC.Val} {vs : PL.PLVal}
    (hv_sz : v.sizeof = τ.sizeof) :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢
      LLBC.Iris.ownVal γt (LLBC.Val.right v .unit) (.true :: vs) := by
  have hpos := τ.sizeof_pos
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  iintro ⟨Hc, Hno⟩
  iframe Hno
  iexists vs, []
  iframe Hc
  ipureintro
  refine ⟨by simp, ?_⟩
  simp [LLBC.Ty.sizeof, hv_sz]; omega

end OwnershipBridges

/-! ## Section 2: `ConcreteAbsInterpG` Backward-Closure Lemmas -/

section BackClosures

theorem vecMutOut_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {ℓ_pl : LLBC.Loan}
    (xs_out : List (tyModel τ).LeanTy) (ptrs_out : List PL.BlockId)
    (hsp : vecStackProp xs_out ptrs_out) {a : PL.Addr} :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice
        [vecStackCell0 ptrs_out, vecStackCell1 ptrs_out, .lit (.int (xs_out.length : Int))]) -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs_out ptrs_out -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [] [(ℓ_pl, LLBCSharp.Ty.adt (vecSpec τ))] [] []
        (LLBCSharp.wrapBackClosure []
          [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun _ => .ret xs_out))
        Bool.true := by
  iintro #Haddr Ha_sl Hheap
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iapply (concreteAbsInterpG_mut_out_only_framed γt E
    iprop((a ↦slice [vecStackCell0 ptrs_out, vecStackCell1 ptrs_out,
        .lit (.int (xs_out.length : Int))]) ∗ vecHeapOwn τ I_T γt xs_out ptrs_out)
    ℓ_pl (LLBCSharp.Ty.adt (vecSpec τ)) a _ fun Φ_fail Ψ => by
      iintro ⟨Ha_sl, Hheap⟩ #Haddr Hwp
      irevert Hwp
      dsimp only [wpMWithFail]
      rw [show ([] : List LLBCSharp.DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
        LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret, wpWithFail_ret]
      dsimp only [LLBCSharp.toDataTupleD, LLBCSharp.toDataValD]
      iintro HΨ; imod HΨ; imodintro
      iexists .adt "Vec" (LLBC.toModelVal (.list (tyModel τ)) xs_out),
        .adt (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs_out)
          (LLBC.toModelVal (.list .nat) ptrs_out)
          [vecStackCell0 ptrs_out, vecStackCell1 ptrs_out, .lit (.int (xs_out.length : Int))]
      isplitl []
      · ipureintro
        exact LLBCSharp.IrisWP.OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
      iframe HΨ
      iapply (ownValCells_vec_intro hτ hadt hsp) $$ Ha_sl Hheap)
    $$ [Ha_sl Hheap] Haddr
  iframe Ha_sl Hheap

theorem vecIndexBack_restore {hlc : HasLC}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {ℓ_pl ℓ_out : LLBC.Loan} {F : PosFrac} {q : Qp}
    {a : PL.Addr} {bi cap : PL.BlockId}
    {xs : List (tyModel τ).LeanTy} {auxs : List LLBC.ModelVal}
    {k : Nat} (hk : k < xs.length) {u_k : LLBC.Val}
    (hsh_k : LLBC.ShrPlainValTyLLBC τ u_k (elemDataVal τ (xs[k]'hk)))
    (hcap : 1 ≤ cap) (hlen : xs.length ≤ cap) :
    let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ;
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_pl q
          (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux [bi, cap] auxs)) -∗
        shrLoanTokFrac γt ℓ_pl F.toShrFrac
          (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux [bi, cap] auxs))) -∗
      (ℓ_out ↦addr ⟨bi, k * τ.sizeof⟩) -∗
      I_T.shr γt q.half ⟨bi, k * τ.sizeof⟩ u_k -∗
      (a ↦slice{.own q}
        [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      (bi ↦sz{.own q} (cap * τ.sizeof)) -∗
      (I_T.shr γt q ⟨bi, k * τ.sizeof⟩ u_k -∗
        vecElemsShrAt τ I_T γt q bi 0 xs auxs) -∗
      (∃ spare, ⌜spare.length = (cap - xs.length) * τ.sizeof⌝ ∗
        (⟨bi, xs.length * τ.sizeof⟩ ↦slice{.own q} spare)) -∗
      rawShrTokBag γt [(ℓ_out, (PosFrac.const q.half).toShrFrac, u_k)] -∗
      rawShrTokBag γt [(ℓ_pl, F.toShrFrac,
        .adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
          (encodeVecShrAux [bi, cap] auxs))] := by
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hrem #Haddr_out Hshr_2 Ha_sl Hbi_sz Hclose Hbi_spare Hshr_in
  irevert Hshr_in
  unfold rawShrTokBag rawShrTok
  iintro ⟨⟨%a_out, Htok_out, #Haddr_out'⟩, _⟩
  irevert Htok_out
  rw [PosFrac.const_toShrFrac, (shrLoanTokFrac_const_equiv γt ℓ_out q.half u_k).to_eq]
  unfold LLBC.Iris.shrLoanTok
  iintro ⟨%a_out2, #Haddr_out2, Hcells_out⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_out Haddr_out2 with %ha_eq; subst ha_eq
  icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hsh_k).mpr $$ Hcells_out with Hshr_1
  ihave Hshr_2half : I_T.shr γt (q.half + q.half) ⟨bi, k * τ.sizeof⟩ u_k $$ [Hshr_1 Hshr_2]
  · iapply (I_T.fractional_shr γt ⟨bi, k * τ.sizeof⟩ u_k).fractional q.half q.half |>.mpr
    iframe Hshr_1 Hshr_2
  ihave Hshr_q : I_T.shr γt q ⟨bi, k * τ.sizeof⟩ u_k $$ [Hshr_2half]
  · rw [Qp.half_add_half]; iexact Hshr_2half
  ihave Helems : vecElemsShrAt τ I_T γt q bi 0 xs auxs $$ [Hclose Hshr_q]
  · iapply Hclose $$ Hshr_q
  ihave Hheap : vecHeapShr τ I_T γt q xs [bi, cap] auxs $$ [Hbi_sz Helems Hbi_spare]
  · dsimp only [vecHeapShr]; iframe Hbi_sz Helems Hbi_spare; ipureintro; exact ⟨hcap, hlen⟩
  dsimp only [rawShrTokBag, rawShrTok]
  isplitl [Hrem Ha_sl Hheap]
  · iexists a
    isplitl [Hrem Ha_sl Hheap]
    · iapply Hrem; iexists a; iframe Haddr
      iapply (shrValCells_vec_intro hτ hadt (show vecStackProp xs [bi, cap] from ⟨hcap, hlen⟩))
        $$ Ha_sl Hheap
    · iexact Haddr
  · ipureintro; trivial

theorem vecIndexBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {ℓ_pl ℓ_out : LLBC.Loan} {F : PosFrac} {q : Qp}
    {a : PL.Addr} {bi cap : PL.BlockId}
    {xs : List (tyModel τ).LeanTy} {auxs : List LLBC.ModelVal}
    {k : Nat} (hk : k < xs.length) {u_k : LLBC.Val}
    (hsh_k : LLBC.ShrPlainValTyLLBC τ u_k (elemDataVal τ (xs[k]'hk)))
    (hcap : 1 ≤ cap) (hlen : xs.length ≤ cap) :
    let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ;
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_pl q
          (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux [bi, cap] auxs)) -∗
        shrLoanTokFrac γt ℓ_pl F.toShrFrac
          (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux [bi, cap] auxs))) -∗
      (ℓ_out ↦addr ⟨bi, k * τ.sizeof⟩) -∗
      I_T.shr γt q.half ⟨bi, k * τ.sizeof⟩ u_k -∗
      (a ↦slice{.own q}
        [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      (bi ↦sz{.own q} (cap * τ.sizeof)) -∗
      (I_T.shr γt q ⟨bi, k * τ.sizeof⟩ u_k -∗
        vecElemsShrAt τ I_T γt q bi 0 xs auxs) -∗
      (∃ spare, ⌜spare.length = (cap - xs.length) * τ.sizeof⌝ ∗
        (⟨bi, xs.length * τ.sizeof⟩ ↦slice{.own q} spare)) -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E [] []
        [(ℓ_out, (PosFrac.const q.half).toShrFrac, u_k)]
        [(ℓ_pl, F.toShrFrac,
          .adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux [bi, cap] auxs))]
        unitBackITree Bool.true := by
  iintro #Haddr Hrem #Haddr_out Hshr_2 Ha_sl Hbi_sz Hclose Hbi_spare
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hshr_in; imodintro
    iapply (vecIndexBack_restore hτ hadt hk hsh_k hcap hlen) $$
      Haddr Hrem Haddr_out Hshr_2 Ha_sl Hbi_sz Hclose Hbi_spare Hshr_in
  · iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp_b _ Hshr_in
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b; dsimp only [unitBackITree, wpMWithFail]; rw [wpWithFail_ret]; iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []; isplitl []; · ipureintro; rfl
    iframe Hwp_b
    isplitl []; · rw [absMutBorrowOutputs.eq_def]; dsimp only; ipureintro; trivial
    · iapply (vecIndexBack_restore hτ hadt hk hsh_k hcap hlen) $$
        Haddr Hrem Haddr_out Hshr_2 Ha_sl Hbi_sz Hclose Hbi_spare Hshr_in

theorem vecIndexMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {ℓ_pl ℓ_out : LLBC.Loan} {a : PL.Addr}
    {bi cap : PL.BlockId} (hcap : 1 ≤ cap)
    {xs : List (tyModel τ).LeanTy} {k : Nat} (hlen : xs.length ≤ cap) :
    let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ;
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_out ↦addr ⟨bi, k * τ.sizeof⟩) -∗
      (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      (bi ↦sz (cap * τ.sizeof)) -∗
      (∀ y' : (tyModel τ).LeanTy,
        vecElemOwnAt τ I_T γt bi (k * τ.sizeof) y' -∗
          vecElemsOwnAt τ I_T γt bi 0 (xs.set k y')) -∗
      (∃ spare, ⌜spare.length = (cap - xs.length) * τ.sizeof⌝ ∗
        (⟨bi, xs.length * τ.sizeof⟩ ↦slice spare)) -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [(ℓ_out, LLBCSharp.toSymbolicTy τ)] [(ℓ_pl, LLBCSharp.Ty.adt (vecSpec τ))] [] []
        (LLBCSharp.wrapBackClosure
          [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)]
          [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun z' => .ret (xs.set k (elemToModel τ (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z')))))
        Bool.true := by
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr #Haddr_out Ha_sl Hbi_sz Hclose Hbi_spare
  iapply (concreteAbsInterpG_mut_single_framed γt E
    iprop((a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
          .lit (.int (xs.length : Int))]) ∗
      (bi ↦sz (cap * τ.sizeof)) ∗
      (∀ y' : (tyModel τ).LeanTy,
        vecElemOwnAt τ I_T γt bi (k * τ.sizeof) y' -∗
          vecElemsOwnAt τ I_T γt bi 0 (xs.set k y')) ∗
      (∃ spare, ⌜spare.length = (cap - xs.length) * τ.sizeof⌝ ∗
        (⟨bi, xs.length * τ.sizeof⟩ ↦slice spare)))
    ℓ_out (LLBCSharp.toSymbolicTy τ) ⟨bi, k * τ.sizeof⟩
    ℓ_pl (LLBCSharp.Ty.adt (vecSpec τ)) a _ fun hv_in v_in Φ_fail Ψ hown_in => by
      iintro ⟨Ha_sl, Hbi_sz, Hclose, Hbi_spare⟩ #Haddr_r #Haddr_p Hcells_r Hwp
      obtain ⟨z', hz'⟩ := exists_of_dataValHasTy hown_in.valHasType
      have hhv_eq : hv_in =
          LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ)
            (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z') := by
        rw [toDataVal_dataToEraseTy, hz']
      have hown_in' : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_in
          (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ)
            (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z')) :=
        hhv_eq ▸ hown_in
      icases (ownValCells_extract_slice γt ⟨bi, k * τ.sizeof⟩ v_in
          hown_in.to_ownPlainVal.hasOuterLoan_false) $$ Hcells_r
        with ⟨%vs_in, _, Hsl_in, Hown_in⟩
      ihave Helem' : vecElemOwnAt τ I_T γt bi (k * τ.sizeof)
          (elemToModel τ (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z'))
          $$ [Hsl_in Hown_in]
      · iapply (ownVal_to_vecElemOwnAt hτ hown_in') $$ Hsl_in Hown_in
      let xs_out := xs.set k (elemToModel τ (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z'))
      ihave Helems' : vecElemsOwnAt τ I_T γt bi 0 xs_out $$ [Hclose Helem']
      · iapply Hclose $$ Helem'
      have hlen_set : xs_out.length = xs.length := List.length_set
      have hlen' : xs_out.length ≤ cap := by rw [hlen_set]; exact hlen
      ihave Hspare' : ∃ spare', ⌜spare'.length = (cap - xs_out.length) * τ.sizeof⌝ ∗
          (⟨bi, xs_out.length * τ.sizeof⟩ ↦slice spare') $$ [Hbi_spare]
      · rw [hlen_set]; iexact Hbi_spare
      have hsp_out : vecStackProp xs_out [bi, cap] := ⟨hcap, hlen'⟩
      ihave Hheap' : vecHeapOwn τ I_T γt xs_out [bi, cap] $$ [Hbi_sz Helems' Hspare']
      · dsimp only [vecHeapOwn]; iframe Hbi_sz Helems' Hspare'; ipureintro; exact ⟨hcap, hlen'⟩
      irevert Hwp
      rw [← hz']
      dsimp only [wpMWithFail]
      rw [show [LLBCSharp.toDataValD (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) z'] =
            LLBCSharp.toDataTupleD [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] z' from rfl,
          LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret, wpWithFail_ret]
      dsimp only [LLBCSharp.toDataTupleD, LLBCSharp.toDataValD]
      iintro HΨ; imod HΨ; imodintro
      iexists .adt "Vec" (LLBC.toModelVal (.list (tyModel τ)) xs_out),
        .adt (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs_out)
          (LLBC.toModelVal (.list .nat) [bi, cap])
          [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs_out.length : Int))]
      isplitl []
      · ipureintro
        exact LLBCSharp.IrisWP.OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
      iframe HΨ
      ihave Ha_sl' : (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
          .lit (.int (xs_out.length : Int))]) $$ [Ha_sl]
      · rw [hlen_set]; iexact Ha_sl
      iapply (ownValCells_vec_intro hτ hadt hsp_out) $$ Ha_sl' Hheap')
    $$ [Ha_sl Hbi_sz Hclose Hbi_spare] Haddr_out Haddr
  iframe Ha_sl Hbi_sz Hclose Hbi_spare

end BackClosures

/-! ## Section 3: Parametric `ExternFnBodySound` Theorems -/

section Soundness

private theorem cast_itree_ret {E : LeanDev.ITree.Effect} {A B : Type} (h : A = B) (a : A) :
    cast (congrArg (ITree E) h) (ITree.ret a) = ITree.ret (cast h a) := by
  subst h; rfl

private theorem cast_itree_unwind {E : LeanDev.ITree.Effect} {A B : Type} {h : A = B} :
    cast (congrArg (ITree (BaseE ⊕ₑ E)) h) ITree.unwind = ITree.unwind := by
  subst h; rfl

private theorem hasBorrows_adt_vecSpec {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    (LLBCSharp.Ty.adt (vecSpec τ)).hasBorrows = Bool.false :=
  ValidVecElem.hasBorrows_vecSpec hτ

private theorem hasBorrows_vecSpec_eq {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    (vecSpec τ).hasBorrows = Bool.false :=
  ValidVecElem.hasBorrows_vecSpec hτ

private theorem wrapReturnData_noRegions_any (fd : LLBCSharp.FunDecl) (hr : fd.regions = [])
    {h_ret : LLBCSharp.eraseTy fd.retTy = LLBCSharp.EraseReturn EmptyE fd}
    (x : LLBCSharp.eraseTy fd.retTy) :
    LLBCSharp.wrapReturnData (E := EmptyE) fd (cast h_ret x) =
      (LLBCSharp.toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [hr]
  unfold LLBCSharp.wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1; congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-! ### 1. `vec_new` Soundness -/

theorem vecNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (vecNewExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecNewExternOf τ name) := by
  refine externFnBodySound_nullary' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecNewExternOf τ name)
    (fLean := vecNewFnOf τ name) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd hi_pls hi_ll hi_hvs hi_shr
    calleeEnv localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  unpack_callee_frame
  iintro _ _ Hwp Hret_sz Hret_sl _
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_vecNew_pl_body (st := st) (E := E) (τ := τ) (name := name)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_ret
  dsimp only [vecNewPLDeclOf] at hbody
  iapply hbody $$ Hret_sz Hret_sl [Hwp]
  iintro !>
  let v_ret : LLBC.Val :=
    .adt (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) [])
      (LLBC.toModelVal (.list .nat) [])
      [vecStackCell0 [], vecStackCell1 [], .lit (.int 0)]
  ihave Hown_ret : LLBC.Iris.ownVal γt v_ret
      [.lit (.int 0), .lit (.int 0), .lit (.int 0)] $$ []
  · dsimp only [v_ret]
    rw [show [PL.Cell.lit (.int 0), PL.Cell.lit (.int 0), PL.Cell.lit (.int 0)] =
      [vecStackCell0 [], vecStackCell1 [],
       .lit (.int (([] : List (tyModel τ).LeanTy).length : Int))] from rfl]
    iapply (ownVal_vec_intro hτ hadt (γt := γt) (xs := []) (ptrs := []) rfl)
    dsimp only [vecHeapOwn]; ipureintro; rfl
  imodintro
  have hfn_new : ∀ h_arg,
      vecNewFnOf τ name (cast h_arg ()) =
        .ret (cast (UnsafeAutomation.eraseReturn_noRegions
          (fd := (vecNewSigOf τ name).toSymbolicStub) (E := EmptyE) rfl).symm
          ([] : List (tyModel τ).LeanTy)) :=
    fun _ => by dsimp only [vecNewFnOf, vecNewCore]; exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_new, wpWithFail_ret,
    wrapReturnData_noRegions_any (vecNewSigOf τ name).toSymbolicStub rfl
      ([] : List (tyModel τ).LeanTy)]
  simp only [vecNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal, vecSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model]
  iintro Hwp
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp only [vecNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      List.map, List.any, LLBCSharp.toSymbolicTy, Bool.false_or]
    exact vecSpec_hasMutBorrows_false hτ
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp only [vecNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, Bool.or_false]
    exact LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false
      (ValidVecElem.hasBorrows_vecSpec hτ)
  iapply (extern_post_plain' (i := i) v_ret
    (.adt "Vec" (LLBC.toModelVal (.list (tyModel τ)) []))
    (by rw [hi_fd]
        exact .plain (ValidVecElem.hasBorrows_vecSpec hτ)
          (.adt (LLBC.toModelVal_hasTy (.list (tyModel τ)) []) rfl))
    (hno_mut := hno_mut)
    (hlen_vs := by rw [hi_fd]; rfl)
    (hlen_v := by rw [hi_fd]; rfl)
    (hshr_empty := by simp [hi_fd, vecNewSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves]))
    $$ Hown_ret Hwp
  · rw [hno_proj]
    simp only [hi_fd, vecNewSigOf, LLBC.FunSig.toSymbolicStub, Bool.false_eq_true, ↓reduceIte,
      List.map, List.zip]
    exact BI.BigSepL.bigSepL_nil_intro

/-! ### 2. `vec_len` Soundness -/

private theorem vecLen_wrapReturnData {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String)
    {h : Int = LLBCSharp.EraseReturn EmptyE (vecLenSigOf τ name).toSymbolicStub} (n : Int) :
    LLBCSharp.wrapReturnData (E := EmptyE) (vecLenSigOf τ name).toSymbolicStub (cast h n) =
      (LLBCSharp.DataVal.lit (.int n), []) := by
  have hno_mut := UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
    (vecLenSig_noMut hτ name)
  unfold LLBCSharp.wrapReturnData
  have hcond : ((vecLenSigOf τ name).toSymbolicStub.hasNonStaticMutSignature &&
      !(vecLenSigOf τ name).toSymbolicStub.regions.isEmpty) = Bool.false := by
    simp [hno_mut]
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1; congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem vecLen_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (vecLenExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecLenExternOf τ name) := by
  refine externFnBodySound_unary_shr' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecLenExternOf τ name)
    (fLean := vecLenFnOf τ name) hfind
    (hnb_in := ValidVecElem.hasBorrows_vecSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs ℓ_pl F_in q v_in a
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (tyModel τ).LeanTy at xs
  unpack_callee_frame
  iintro _ _ #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbv_sz Hbv_sl _
  icases (shrValCells_vec_elim hτ hadt hp_in) $$ Hshr_cells
    with ⟨%ptrs, %auxs, ⟨%hv_in_eq, %hsp⟩, Ha_sl, Hheap⟩
  subst hv_in_eq
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_vecLen_pl_body (st := st) (E := E) (τ := τ) (name := name) (a := a) (q := q)
    (c₀ := vecStackCell0 ptrs) (c₁ := vecStackCell1 ptrs) (len_xs := xs.length)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_v h_ret
  dsimp only [vecLenPLDeclOf] at hbody
  iapply hbody $$
    Hret_sz Hret_sl [Hbv_sz Hbv_sl] Ha_sl
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbv_sz Hbv_sl
  iintro Ha_sl
  imodintro
  ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
      (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
        (encodeVecShrAux ptrs auxs))
      $$ [Hrem Ha_sl Hheap]
  · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
    iapply (shrValCells_vec_intro hτ hadt hsp) $$ Ha_sl Hheap
  have hfn_len : ∀ h_arg,
      vecLenFnOf τ name (cast h_arg xs) =
        .ret (cast (by rw [LLBCSharp.EraseReturn,
                           UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                             (vecLenSig_noMut hτ name)]
                       rfl) (xs.length : Int)) := by
    intro h_arg
    erw [cast_eq]
    dsimp only [vecLenFnOf, vecLenCore]
    simp only [hτ, ↓reduceDIte]
    exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_len, wpWithFail_ret, vecLen_wrapReturnData hτ name]
  iintro Hwp
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]; exact vecLenSig_noMut hτ name
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp only [vecLenSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.false_or, Bool.or_false]
    exact ValidVecElem.hasBorrows_vecSpec hτ
  iapply (extern_post_plain' (.lit (.int (xs.length : Int))) (.lit (.int (xs.length : Int)))
    (by rw [hi_fd]; exact .plain rfl (.int _))
    (hno_mut := hno_mut)
    (hlen_vs := by rw [hi_fd]; rfl)
    (hlen_v := by rw [hi_fd]; rfl)
    (hshr_empty := by rw [hi_fd]; rfl)) $$ [] [Hwp]
  · have hlit := ownVal_lit_intro (GF := GF) γt (.int (xs.length : Int))
    dsimp only [PL.compileLit] at hlit
    iapply hlit
  · iexact Hwp
  · rw [hno_proj]
    simp only [hi_fd, vecLenSigOf, LLBC.FunSig.toSymbolicStub, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left]
    rw [BI.BigSepL.bigSepL_singleton.to_eq]
    dsimp only
    simp_abs_interp
    iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in _) $$ Haddr Htok

/-! ### 3. `vec_free` Soundness -/

private theorem wp_vecFree_pl_dispatch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} {name : String} {γt : LLBC.ThreadId}
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock : PL.BlockId}
    {xs : List (tyModel τ).LeanTy} {ptrs : List PL.BlockId}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsp : vecStackProp xs ptrs)
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]),
         (b_cap, [.bot]), (b_buf, [.bot])] -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecFreePLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hown Hheap HΦ
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · dsimp only [vecStackProp] at hsp
    subst hsp
    irevert Hown; dsimp only [vecStackCell0, vecStackCell1, List.length]; iintro Hown
    iapply (wp_vecFree_pl_body_nil hv hcap hret) $$ Hret_sz Hret_sl Hown HΦ
  · cases hsp
  · dsimp only [vecStackProp] at hsp
    rcases hsp with ⟨hcap_pos, hlen_xs⟩
    irevert Hheap; unfold vecHeapOwn
    iintro ⟨_, Hbi_sz, Helems, %spare, %hspare, Hbi_spare⟩
    icases (vecElemsOwnAt_extract_slice τ _ γt bi xs 0) $$ Helems
      with ⟨%elem_cells, %hlen_elems, Hbi_elems, _⟩
    have hlen_buf : (elem_cells ++ spare).length = cap * τ.sizeof := by
      rw [List.length_append, hlen_elems, hspare, ← Nat.add_mul,
        Nat.add_sub_of_le hlen_xs]
    ihave Hbi_full : ⟨bi, 0⟩ ↦slice (elem_cells ++ spare) $$ [Hbi_elems Hbi_spare]
    · iapply (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1) elem_cells spare).mpr
      isplitl [Hbi_elems]; · iexact Hbi_elems
      · rw [show (⟨bi, 0⟩ : PL.Addr).shift elem_cells.length =
            ⟨bi, xs.length * τ.sizeof⟩ by simp [PL.Addr.shift, hlen_elems]]
        iexact Hbi_spare
    irevert Hown; dsimp only [vecStackCell0, vecStackCell1]; iintro Hown
    iapply (wp_vecFree_pl_body_buf hcap_pos hlen_buf hv hcap hbuf hret)
      $$ Hret_sz Hret_sl Hown Hbi_sz Hbi_full HΦ
  · cases hsp

theorem vecFree_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (vecFreeExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecFreeExternOf τ name) := by
  refine externFnBodySound_unary_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecFreeExternOf τ name)
    (fLean := vecFreeFnOf τ name) hfind
    (hnb := ValidVecElem.hasBorrows_vecSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs vs_v v_v
    hi_pls hi_ll hi_hvs hi_shr hp_v calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_cap, _ | ⟨b_buf, _ | _⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ Hown_v Hwp Hret_sz Hret_sl Hbv_sz Hbv_sl Hlocs
  icases (ownVal_vec_elim hτ hadt hp_v) $$ Hown_v with ⟨%ptrs, ⟨%hsp, %hvs_v⟩, Hheap⟩
  subst hvs_v
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]),
       (b_cap, [.bot]), (b_buf, [.bot])] $$
      [Hbv_sz Hbv_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons]
    iframe Hbv_sz Hbv_sl Hlocs
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_vecFree_pl_dispatch (st := st) (E := E) (τ := τ) (name := name) (γt := γt)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) hsp h_v h_cap h_buf h_ret
  dsimp only [vecFreePLDeclOf] at hbody
  iapply hbody $$
    Hret_sz Hret_sl Hown Hheap [Hwp]
  iintro !>
  imodintro
  have hfn_free : ∀ h_arg,
      vecFreeFnOf τ name (cast h_arg xs) =
        .ret (cast (UnsafeAutomation.eraseReturn_noRegions
          (fd := (vecFreeSigOf τ name).toSymbolicStub) (E := EmptyE) rfl).symm ()) :=
    fun _ => by dsimp only [vecFreeFnOf, vecFreeCore]; exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_free, wpWithFail_ret,
    wrapReturnData_noRegions_any (vecFreeSigOf τ name).toSymbolicStub rfl ()]
  simp only [vecFreeSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal]
  iintro Hwp
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp only [vecFreeSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      Bool.false_or, Bool.or_false]
    exact vecSpec_hasMutBorrows_false hτ
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp only [vecFreeSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.false_or, Bool.or_false]
    exact LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false
      (ValidVecElem.hasBorrows_vecSpec hτ)
  iapply (extern_post_plain' (.lit .unit) (.lit .unit)
    (by rw [hi_fd]; exact .plain rfl .unit)
    (hno_mut := hno_mut)
    (hlen_vs := by rw [hi_fd]; rfl)
    (hlen_v := by rw [hi_fd]; rfl)
    (hshr_empty := by rw [hi_fd]; rfl)) $$ [] Hwp
  · have hlit := ownVal_lit_intro (GF := GF) γt .unit
    dsimp only [PL.compileLit] at hlit
    iapply hlit
  · rw [hno_proj]
    simp only [hi_fd, vecFreeSigOf, LLBC.FunSig.toSymbolicStub, Bool.false_eq_true, ↓reduceIte,
      List.map, List.zip]
    exact BI.BigSepL.bigSepL_nil_intro

/-! ### Shared `wrapReturnData` Helpers for Single-Region Mutable Externs -/

private theorem prod_heq_fst_snd {A B A' B' : Type} (hA : A = A') (hB : B = B')
    {p : A × B} {q : A' × B'} (h : HEq p q) : HEq p.1 q.1 ∧ HEq p.2 q.2 := by
  subst hA hB
  cases eq_of_heq h
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem wrapBackTuple_singleton {E : LeanDev.ITree.Effect}
    (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hr : fd.regions = [ρ]) (b : LLBCSharp.EraseBackTuple E fd fd.regions)
    (b' : LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.backOutDataTysAt ρ))
    (hb : HEq b b') :
    LLBCSharp.wrapBackTuple fd fd.regions b = [LLBCSharp.wrapBackClosure _ _ b'] := by
  revert b hb
  rw [hr]
  intro b hb
  cases hb
  rfl

private theorem wrapReturnData_oneRegion_any (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ])
    {inTys outTys : List LLBCSharp.DataTy}
    (hin : fd.retTy.mutBorrowDataTysAt ρ = inTys)
    (hout : fd.backOutDataTysAt ρ = outTys)
    {h_ret : (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackClosure EmptyE inTys outTys) =
      LLBCSharp.EraseReturn EmptyE fd}
    (x : LLBCSharp.eraseTy fd.retTy) (b : LLBCSharp.EraseBackClosure EmptyE inTys outTys) :
    LLBCSharp.wrapReturnData (E := EmptyE) fd (cast h_ret (x, b)) =
      (LLBCSharp.toDataVal fd.retTy x, [LLBCSharp.wrapBackClosure inTys outTys b]) := by
  subst hin; subst hout
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true := by
    simp [hm, hr]
  unfold LLBCSharp.wrapReturnData
  simp only [hcond, ↓reduceDIte]
  have hpair :
      cast (show LLBCSharp.EraseReturn EmptyE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple EmptyE fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast h_ret (x, b)) ≍ (x, b) :=
    (cast_heq _ _).trans (cast_heq _ _)
  have hfst :
      (cast (show LLBCSharp.EraseReturn EmptyE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple EmptyE fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast h_ret (x, b))).1 = x :=
    eq_of_heq (prod_heq_fst_snd rfl (by rw [hr]) hpair).1
  have hsnd :
      HEq
        (cast (show LLBCSharp.EraseReturn EmptyE fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple EmptyE fd fd.regions) from
            by simp [LLBCSharp.EraseReturn, hcond])
          (cast h_ret (x, b))).2 b :=
    (prod_heq_fst_snd rfl (by rw [hr]) hpair).2
  rw [hfst]
  congr 1
  exact wrapBackTuple_singleton fd hr _ b hsnd

private theorem wrapPanicBackTuple_singleton {E : LeanDev.ITree.Effect}
    (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hr : fd.regions = [ρ]) (b : LLBCSharp.ErasePanicBackTuple E fd fd.regions)
    (b' : LLBCSharp.EraseBackClosure E [] (fd.backOutDataTysAt ρ))
    (hb : HEq b b') :
    LLBCSharp.wrapPanicBackTuple fd fd.regions b = [LLBCSharp.wrapBackClosure [] _ b'] := by
  revert b hb
  rw [hr]
  intro b hb
  cases hb
  rfl

private theorem wrapPanicReturnData_oneRegion_any (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ])
    {outTys : List LLBCSharp.DataTy}
    (hout : fd.backOutDataTysAt ρ = outTys)
    {h_ret : LLBCSharp.EraseBackClosure EmptyE [] outTys = LLBCSharp.ErasePanicReturn EmptyE fd}
    (b : LLBCSharp.EraseBackClosure EmptyE [] outTys) :
    LLBCSharp.wrapPanicReturnData (E := EmptyE) fd (cast h_ret b) =
      [LLBCSharp.wrapBackClosure [] outTys b] := by
  subst hout
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true := by
    simp [hm, hr]
  unfold LLBCSharp.wrapPanicReturnData
  simp only [hcond, ↓reduceDIte]
  exact wrapPanicBackTuple_singleton fd hr _ b ((cast_heq _ _).trans (cast_heq _ _))

/-! ### 4. `vec_pop` Soundness -/

private theorem list_dropLast_append_getLast {α : Type} :
    ∀ (xs : List α) (h : xs ≠ []), xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: zs, _ => by
    have ih := list_dropLast_append_getLast (y :: zs) (by simp)
    simpa [List.dropLast, List.getLast] using ih

private theorem vecPop_externFnBodySound_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (vecPopSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {ptrs : List PL.BlockId}
    (hsp : vecStackProp ([] : List (tyModel τ).LeanTy) ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_off b_buf b_elemPtr retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_off, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice
        [vecStackCell0 ptrs, vecStackCell1 ptrs,
         .lit (.int (([] : List (tyModel τ).LeanTy).length : Int))]) -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt [] ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inl (.lit .unit),
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun _ => .ret [])]))) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_off, b_buf, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (vecPopPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  have hpos := τ.sizeof_pos
  have hnb_τ := ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hnb_ret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, hnb_τ]
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [List.length]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecPop_pl_body_nil hv hlen hret) $$ Hret_sz Hret_sl Hown Ha_sl
  iintro Ha_sl
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simp only [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      LLBCSharp.Ty.hasBorrows, Bool.or_false, hnb_τ, hasBorrows_vecSpec_eq hτ]
  iapply (extern_post_mut_0' (ρ := 0) (LLBC.Val.left (.lit .unit) τ)
    (LLBCSharp.DataVal.inl (.lit .unit))
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
      (fun _ => .ret []))
    (by simp only [hfd, vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact .plain hnb_ret (.left .unit (UnsafeAutomation.sizeof_toSymbolicTy τ).symm))
    (hregs := by rw [hfd]; rfl)
    (hmut := by rw [hfd]; exact vecPopSig_hasNonStaticMut τ name)
    (hlen_vs := by
      rw [hfd]
      simp [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof]
      omega)
    (hlen_v := by
      rw [hfd]
      simp [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof, LLBC.Val.sizeof])
    (hshr_empty := by
      simp only [hfd, vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
      exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb_ret _ _)
    (hno_proj := hno_proj))
    $$ [] Hwp [Ha_sl Hheap]
  · iapply (ownVal_pop_left γt τ)
  · simp only [hfd, hv_eq, hshr_nil, vecPopSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
      beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    ihave Ha_sl' : (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs,
        .lit (.int (([] : List (tyModel τ).LeanTy).length : Int))]) $$ [Ha_sl]
    · dsimp only [List.length]; iexact Ha_sl
    iapply (vecMutOut_concreteAbsInterpG hτ hadt [] ptrs hsp) $$ Haddr Ha_sl' Hheap

private theorem vecPop_externFnBodySound_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (vecPopSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {xs : List (tyModel τ).LeanTy} (hne : xs ≠ []) {ptrs : List PL.BlockId}
    (hsp : vecStackProp xs ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_off b_buf b_elemPtr retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hnl : calleeEnv "new_len" = some b_newLen) (hoff : calleeEnv "off" = some b_off)
    (hbuf : calleeEnv "buf" = some b_buf) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_off, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inr (elemDataVal τ (xs.getLast hne)),
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun _ => .ret xs.dropLast)]))) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_off, b_buf, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (vecPopPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  have hpos := τ.sizeof_pos
  have hnb_τ := ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hnb_ret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, hnb_τ]
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · dsimp only [vecStackProp] at hsp; exact False.elim (hne hsp)
  · cases hsp
  · change Nat at cap
    dsimp only [vecStackProp] at hsp
    rcases hsp with ⟨hcap_pos, hlen_le⟩
    have hsplit : xs.dropLast ++ [xs.getLast hne] = xs := list_dropLast_append_getLast xs hne
    have hlen_eq : xs.length = xs.dropLast.length + 1 := by rw [← hsplit]; simp
    irevert Hheap; unfold vecHeapOwn
    iintro ⟨_, Hbi_sz, Helems, %spare, %hspare, Hbi_spare⟩
    ihave Helems : vecElemsOwnAt τ I_T γt bi 0 (xs.dropLast ++ [xs.getLast hne]) $$ [Helems]
    · rw [hsplit]; iexact Helems
    icases (vecElemsOwnAt_append τ I_T γt bi xs.dropLast [xs.getLast hne] 0).mp $$ Helems
      with ⟨Hprefix, Hlast_list⟩
    irevert Hlast_list; rw [Nat.zero_add]; dsimp only [vecElemsOwnAt]; iintro ⟨Hlast_el, _⟩
    icases vecElemOwnAt_to_ownVal $$ Hlast_el
      with ⟨%v_last, %vs_last, ⟨%hc_last, %hlen_last⟩, Hlast_sl, Hown_last⟩
    have hp_last_sym : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ)
        v_last (elemDataVal τ (xs.getLast hne)) :=
      ownPlainValTy_to_llbc.mpr hc_last.to_ownPlainValTyLLBC
    have hv_last_sz : v_last.sizeof = τ.sizeof := by
      have h1 := hp_last_sym.sizeof_eq
      rwa [UnsafeAutomation.sizeof_toSymbolicTy] at h1
    irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; rw [hlen_eq]; iintro Ha_sl
    iapply _root_.Iris.wp_fupd
    iapply (wp_vecPop_pl_body_cons hlen_last hv hlen hnl hoff hbuf helem hret)
      $$ Hret_sz Hret_sl Hown Ha_sl Hlast_sl
    iintro Ha_sl Hlast_sl
    ihave Hspare' : ∃ spare', ⌜spare'.length = (cap - xs.dropLast.length) * τ.sizeof⌝ ∗
        (⟨bi, xs.dropLast.length * τ.sizeof⟩ ↦slice spare')
        $$ [Hlast_sl Hbi_spare]
    · iexists (vs_last ++ spare)
      isplitl []
      · ipureintro
        rw [List.length_append, hlen_last, hspare, hlen_eq]
        have hsub_eq : cap - xs.dropLast.length = 1 + (cap - (xs.dropLast.length + 1)) := by omega
        rw [hsub_eq, Nat.add_mul, Nat.one_mul]
      · iapply (PL.Iris.pointsToSlice_append ⟨bi, xs.dropLast.length * τ.sizeof⟩ (.own 1)
          vs_last spare).mpr
        isplitl [Hlast_sl]; · iexact Hlast_sl
        · rw [show (⟨bi, xs.dropLast.length * τ.sizeof⟩ : PL.Addr).shift vs_last.length =
              ⟨bi, (xs.dropLast.length + 1) * τ.sizeof⟩ by
                simp only [PL.Addr.shift]
                rw [hlen_last, Nat.add_mul, Nat.one_mul]]
          iexact Hbi_spare
    have hsp_out : vecStackProp xs.dropLast [bi, cap] := ⟨hcap_pos, by omega⟩
    ihave Hheap' : vecHeapOwn τ I_T γt xs.dropLast [bi, cap] $$ [Hbi_sz Hprefix Hspare']
    · dsimp only [vecHeapOwn]; iframe Hbi_sz Hprefix Hspare'; ipureintro; exact hsp_out
    have hno_proj : i.fd.hasProjSig = Bool.false := by
      rw [hfd]
      simp only [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
        List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
        LLBCSharp.Ty.hasBorrows, Bool.or_false, hnb_τ, hasBorrows_vecSpec_eq hτ]
    iapply (extern_post_mut_0' (ρ := 0) (LLBC.Val.right v_last .unit)
      (LLBCSharp.DataVal.inr (elemDataVal τ (xs.getLast hne)))
      (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
        (fun _ => .ret xs.dropLast))
      (by simp only [hfd, vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
          exact .plain hnb_ret (.right hp_last_sym rfl))
      (hregs := by rw [hfd]; rfl)
      (hmut := by rw [hfd]; exact vecPopSig_hasNonStaticMut τ name)
      (hlen_vs := by
        rw [hfd]
        simp [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.sizeof, hlen_last, Nat.max_eq_right hpos]
        omega)
      (his_llbc := hp_last_sym.to_ownPlainVal.isLLBC)
      (hno_loan := hp_last_sym.to_ownPlainVal.hasOuterLoan_false)
      (hlen_v := by
        rw [hfd]
        simp [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, LLBC.Val.sizeof, hv_last_sz,
          Nat.max_eq_right hpos])
      (hshr_empty := by
        simp only [hfd, vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb_ret _ _)
      (hno_proj := hno_proj))
      $$ [Hown_last] Hwp [Ha_sl Hheap']
    · iapply (ownVal_pop_right hv_last_sz) $$ Hown_last
    · simp only [hfd, hv_eq, hshr_nil, vecPopSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
        beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
      ihave Ha_sl' : (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
          .lit (.int (xs.dropLast.length : Int))]) $$ [Ha_sl]
      · dsimp only [vecStackCell0, vecStackCell1]; iexact Ha_sl
      iapply (vecMutOut_concreteAbsInterpG hτ hadt xs.dropLast [bi, cap] hsp_out)
        $$ Haddr Ha_sl' Hheap'
  · cases hsp

theorem vecPop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (vecPopExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecPopExternOf τ name) := by
  refine externFnBodySound_unary_mut' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecPopExternOf τ name)
    (fLean := vecPopFnOf τ name) hfind
    (hnb_in := ValidVecElem.hasBorrows_vecSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs ℓ_pl v_in_llbc a
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_len, _ | ⟨b_newLen, _ | ⟨b_off, _ |
    ⟨b_buf, _ | ⟨b_elemPtr, _ | _⟩⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ #Haddr Hcells_v Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hlocs
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
       (b_off, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] $$
      [Hb_v_sz Hb_v_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons]
    iframe Hb_v_sz Hb_v_sl Hlocs
  icases (ownValCells_vec_elim hτ hadt hp_in) $$ Hcells_v with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  by_cases hnil : xs = []
  · subst hnil
    have hfn_nil : ∀ h_arg,
        vecPopFnOf τ name (cast h_arg ([] : List (tyModel τ).LeanTy)) =
          .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (vecPopSig_hasNonStaticMut τ name) rfl
            (vecPopSig_retMutDataTysAt hτ name)
            (vecPopSig_backOutDataTysAt hτ name)).symm
            ((Sum.inl () : Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
              fun _ : Unit => ITree.ret ([] : List (tyModel τ).LeanTy))) := by
      intro _
      erw [cast_eq]
      dsimp only [vecPopFnOf, vecPopCore]
      simp only [hτ, ↓reduceDIte]
      exact cast_itree_ret _ _
    irevert Hwp
    erw [hfn_nil, wpWithFail_ret,
      wrapReturnData_oneRegion_any (vecPopSigOf τ name).toSymbolicStub
        (vecPopSig_hasNonStaticMut τ name) rfl
        (vecPopSig_retMutDataTysAt hτ name) (vecPopSig_backOutDataTysAt hτ name)]
    dsimp only [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.toDataVal]
    iintro Hwp
    have hbody := vecPop_externFnBodySound_nil (st := st) (E := E) (γt := γt) (a := a)
      (b_newLen := b_newLen) (b_off := b_off) (b_buf := b_buf) (b_elemPtr := b_elemPtr)
      hτ hadt hfd hsp hv_eq hshr_nil h_v h_len h_ret
    dsimp only [vecPopPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  · have hfn_cons : ∀ h_arg,
        vecPopFnOf τ name (cast h_arg xs) =
          .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (vecPopSig_hasNonStaticMut τ name) rfl
            (vecPopSig_retMutDataTysAt hτ name)
            (vecPopSig_backOutDataTysAt hτ name)).symm
            (Sum.inr (modelToElem τ (xs.getLast hnil)),
              fun _ : Unit => ITree.ret xs.dropLast)) := by
      intro _
      erw [cast_eq]
      dsimp only [vecPopFnOf, vecPopCore]
      simp only [hτ, hnil, ↓reduceDIte]
      exact cast_itree_ret _ _
    irevert Hwp
    erw [hfn_cons, wpWithFail_ret,
      wrapReturnData_oneRegion_any (vecPopSigOf τ name).toSymbolicStub
        (vecPopSig_hasNonStaticMut τ name) rfl
        (vecPopSig_retMutDataTysAt hτ name) (vecPopSig_backOutDataTysAt hτ name)]
    dsimp only [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.toDataVal]
    rw [show LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) (modelToElem τ (xs.getLast hnil)) =
      elemDataVal τ (xs.getLast hnil) from rfl]
    iintro Hwp
    have hbody := vecPop_externFnBodySound_cons (st := st) (E := E) (γt := γt) (a := a)
      hτ hadt hfd hnil hsp hv_eq hshr_nil h_v h_len h_new_len h_off h_buf h_elem_ptr h_ret
    dsimp only [vecPopPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp

/-! ### 5. `vec_push` Soundness -/

private theorem vecPush_externFnBodySound_post {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (vecPushSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs_in : List (tyModel τ).LeanTy} {x_arg : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)}
    {v_in_llbc v_x_llbc : LLBC.Val} {ptrs_out : List PL.BlockId}
    (hsp_out : vecStackProp (xs_in ++ [elemToModel τ x_arg]) ptrs_out)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, v_x_llbc])
    (hshr_nil : i.shrArgs = []) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice [vecStackCell0 ptrs_out, vecStackCell1 ptrs_out,
        .lit (.int ((xs_in ++ [elemToModel τ x_arg]).length : Int))]) -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt (xs_in ++ [elemToModel τ x_arg]) ptrs_out -∗
      (|={E}=> i.Ψ_itree (.inl (.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun _ => .ret (xs_in ++ [elemToModel τ x_arg]))]))) ={E}=∗
      funSpecPost γt E i (.val [.lit .unit]) := by
  have hnb_τ := ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simp only [vecPushSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.or_false, hasBorrows_adt_vecSpec hτ,
      LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb_τ]
  iintro #Haddr Ha_sl Hheap Hwp
  iapply (extern_post_mut_0' (ρ := 0) (.lit .unit) (.lit .unit)
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
      (fun _ => .ret (xs_in ++ [elemToModel τ x_arg])))
    (by rw [hfd]; exact .plain rfl .unit)
    (hregs := by rw [hfd]; rfl)
    (hmut := by rw [hfd]; exact vecPushSig_hasNonStaticMut τ name)
    (hlen_vs := by rw [hfd]; rfl)
    (hlen_v := by rw [hfd]; rfl)
    (hshr_empty := by simp [hfd, vecPushSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves])
    (hno_proj := hno_proj))
    $$ [] Hwp [Ha_sl Hheap]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplit <;> ipureintro <;> trivial
  · simp only [hfd, hv_eq, hshr_nil, vecPushSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
      beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    rw [LLBCSharp.IrisWP.llbcLoansAt_eq_nil_of_hasBorrows_false hnb_τ]
    dsimp only [List.append]
    iapply (vecMutOut_concreteAbsInterpG hτ hadt (xs_in ++ [elemToModel τ x_arg]) ptrs_out hsp_out)
      $$ Haddr Ha_sl Hheap

private theorem vecPush_externFnBodySound_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (vecPushSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs : List (tyModel τ).LeanTy} {x_arg : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)}
    {v_in_llbc v_x : LLBC.Val} {vs_x : PL.PLVal}
    (hlen_x : vs_x.length = τ.sizeof)
    (hp_x : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_x
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_arg))
    (hsp : vecStackProp xs [])
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, v_x])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_allocSz b_newBuf b_i b_off
     b_srcPtr b_dstPtr b_elemPtr b_newLen retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hoff : calleeEnv "off" = some b_off)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_allocSz, [.bot]),
         (b_newBuf, [.bot]), (b_i, [.bot]), (b_off, [.bot]), (b_srcPtr, [.bot]),
         (b_dstPtr, [.bot]), (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      LLBC.Iris.ownVal γt v_x vs_x -∗
      (a ↦slice [vecStackCell0 [], vecStackCell1 [], .lit (.int (xs.length : Int))]) -∗
      (|={E}=> i.Ψ_itree (.inl (.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun _ => .ret (xs ++ [elemToModel τ x_arg]))]))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
           b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv (vecPushPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  rcases hsp with rfl
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hret_sz Hret_sl Hown Hown_x Ha_sl Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1, List.length]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecPush_pl_body_nil hlen_x hv hx hbuf hcap hlen hcond hnbuf hoff helem hnl hret)
    $$ Hret_sz Hret_sl Hown Ha_sl
  iintro %bi_new Hbi_new_sz Hslot Ha_back
  iapply _root_.Iris.BI.later_intro
  ihave Helem : vecElemOwnAt τ I_T γt bi_new 0 (elemToModel τ x_arg) $$ [Hslot Hown_x]
  · iapply (ownVal_to_vecElemOwnAt hτ hp_x) $$ Hslot Hown_x
  ihave Hbi_elems : vecElemsOwnAt τ I_T γt bi_new 0 ([] ++ [elemToModel τ x_arg]) $$ [Helem]
  · dsimp only [List.nil_append, vecElemsOwnAt]; iframe Helem
  ihave Hspare' : ∃ spare,
      ⌜spare.length = (1 - (([] : List (tyModel τ).LeanTy) ++ [elemToModel τ x_arg]).length) *
        τ.sizeof⌝ ∗
      (⟨bi_new, (([] : List (tyModel τ).LeanTy) ++ [elemToModel τ x_arg]).length * τ.sizeof⟩ ↦slice
        spare) $$ []
  · iexists []
    isplitl []; · ipureintro; simp
    · rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
  have hsp_out : vecStackProp ([] ++ [elemToModel τ x_arg]) [bi_new, 1] :=
    ⟨Nat.le_refl 1, by simp⟩
  ihave Hbi_new_sz' : bi_new ↦sz (1 * τ.sizeof) $$ [Hbi_new_sz]
  · rw [Nat.one_mul]; iexact Hbi_new_sz
  ihave Hheap' : vecHeapOwn τ I_T γt ([] ++ [elemToModel τ x_arg]) [bi_new, 1]
      $$ [Hbi_new_sz' Hbi_elems Hspare']
  · dsimp only [vecHeapOwn]; iframe Hbi_new_sz' Hbi_elems Hspare'; ipureintro; exact hsp_out
  ihave Ha_back' : (a ↦slice [vecStackCell0 [bi_new, 1], vecStackCell1 [bi_new, 1],
      .lit (.int ((([] : List (tyModel τ).LeanTy) ++ [elemToModel τ x_arg]).length : Int))])
      $$ [Ha_back]
  · dsimp only [vecStackCell0, vecStackCell1, List.nil_append, List.length]; iexact Ha_back
  iapply (vecPush_externFnBodySound_post hτ hadt hfd hsp_out hv_eq hshr_nil)
    $$ Haddr Ha_back' Hheap' Hwp

private theorem vecPush_externFnBodySound_buf {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (vecPushSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs : List (tyModel τ).LeanTy} {x_arg : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)}
    {bi cap : PL.BlockId} {v_in_llbc v_x : LLBC.Val} {vs_x : PL.PLVal}
    (hlen_x : vs_x.length = τ.sizeof)
    (hp_x : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_x
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x_arg))
    (hsp : vecStackProp xs [bi, cap])
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, v_x])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_allocSz b_newBuf b_i b_off
     b_srcPtr b_dstPtr b_elemPtr b_newLen retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnC : calleeEnv "new_cap" = some b_newCap) (hasz : calleeEnv "alloc_sz" = some b_allocSz)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hi : calleeEnv "i" = some b_i)
    (hoff : calleeEnv "off" = some b_off) (hsrc : calleeEnv "src_ptr" = some b_srcPtr)
    (hdst : calleeEnv "dst_ptr" = some b_dstPtr) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_allocSz, [.bot]),
         (b_newBuf, [.bot]), (b_i, [.bot]), (b_off, [.bot]), (b_srcPtr, [.bot]),
         (b_dstPtr, [.bot]), (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      LLBC.Iris.ownVal γt v_x vs_x -∗
      (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
        .lit (.int (xs.length : Int))]) -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs [bi, cap] -∗
      (|={E}=> i.Ψ_itree (.inl (.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun _ => .ret (xs ++ [elemToModel τ x_arg]))]))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
           b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv (vecPushPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  change Nat at cap
  rcases hsp with ⟨hcap_pos, hlen_le⟩
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hret_sz Hret_sl Hown Hown_x Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; iintro Ha_sl
  irevert Hheap; unfold vecHeapOwn
  iintro ⟨_, Hbi_sz, Helems, %spare, %hspare, Hbi_spare⟩
  by_cases heq : xs.length = cap
  · icases (vecElemsOwnAt_extract_slice τ I_T γt bi xs 0) $$ Helems
      with ⟨%old_cells, %hlen_old, Hbi_old_sl, Hreloc⟩
    rw [heq] at hlen_old
    irevert Ha_sl; rw [heq]; iintro Ha_sl
    iapply _root_.Iris.wp_fupd
    iapply (wp_vecPush_pl_body_grow hcap_pos hlen_x hlen_old hv hx hbuf hcap hlen hcond hnC
        hasz hnbuf hi hoff hsrc hdst helem hnl hret)
      $$ Hret_sz Hret_sl Hown Ha_sl Hbi_sz Hbi_old_sl
    iintro %bi_new Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare Ha_back
    iapply _root_.Iris.BI.later_intro
    ihave Helems_moved : vecElemsOwnAt τ I_T γt bi_new 0 xs $$ [Hreloc Hnew_pre]
    · iapply Hreloc $$ %bi_new %0 Hnew_pre
    ihave Helem_x : vecElemOwnAt τ I_T γt bi_new (xs.length * τ.sizeof) (elemToModel τ x_arg)
        $$ [Hnew_slot Hown_x]
    · rw [heq]; iapply (ownVal_to_vecElemOwnAt hτ hp_x) $$ Hnew_slot Hown_x
    ihave Helems' : vecElemsOwnAt τ I_T γt bi_new 0 (xs ++ [elemToModel τ x_arg])
        $$ [Helems_moved Helem_x]
    · iapply (vecElemsOwnAt_append τ I_T γt bi_new xs [elemToModel τ x_arg] 0).mpr
      isplitl [Helems_moved]; · iexact Helems_moved
      · rw [Nat.zero_add]; dsimp only [vecElemsOwnAt]; iframe Helem_x
    ihave Hspare' : ∃ spare',
        ⌜spare'.length = (2 * cap - (xs ++ [elemToModel τ x_arg]).length) * τ.sizeof⌝ ∗
        (⟨bi_new, (xs ++ [elemToModel τ x_arg]).length * τ.sizeof⟩ ↦slice spare')
        $$ [Hnew_spare]
    · iexists (List.replicate ((2 * cap - (cap + 1)) * τ.sizeof) PL.Cell.bot)
      have hlen_app : (xs ++ [elemToModel τ x_arg]).length = cap + 1 := by simp [heq]
      isplitl []
      · ipureintro; simp [hlen_app]
      · rw [hlen_app]; iexact Hnew_spare
    have hcap2 : 1 ≤ 2 * cap := by
      rw [Nat.two_mul]; exact Nat.le_add_right_of_le hcap_pos
    have hlen2 : (xs ++ [elemToModel τ x_arg]).length ≤ 2 * cap := by
      simp only [List.length_append, List.length_singleton, heq, Nat.two_mul]
      exact Nat.add_le_add_left hcap_pos cap
    have hsp_out : vecStackProp (xs ++ [elemToModel τ x_arg]) [bi_new, 2 * cap] :=
      ⟨hcap2, hlen2⟩
    ihave Hheap' : vecHeapOwn τ I_T γt (xs ++ [elemToModel τ x_arg]) [bi_new, 2 * cap]
        $$ [Hbi_new_sz Helems' Hspare']
    · dsimp only [vecHeapOwn]; iframe Hbi_new_sz Helems' Hspare'; ipureintro; exact hsp_out
    ihave Ha_back' : (a ↦slice [vecStackCell0 [bi_new, 2 * cap], vecStackCell1 [bi_new, 2 * cap],
        .lit (.int ((xs ++ [elemToModel τ x_arg]).length : Int))]) $$ [Ha_back]
    · dsimp only [vecStackCell0, vecStackCell1]
      rw [show (xs ++ [elemToModel τ x_arg]).length = cap + 1 by simp [heq]]
      iexact Ha_back
    iapply (vecPush_externFnBodySound_post hτ hadt hfd hsp_out hv_eq hshr_nil)
      $$ Haddr Ha_back' Hheap' Hwp
  · have hlt : xs.length < cap := Nat.lt_of_le_of_ne hlen_le heq
    let slot_vs := spare.take τ.sizeof
    let spare_rest := spare.drop τ.sizeof
    have hspare_split : spare = slot_vs ++ spare_rest := (List.take_append_drop τ.sizeof spare).symm
    have hsub_pos : 1 ≤ cap - xs.length := by omega
    have hspare_ge : τ.sizeof ≤ spare.length := by
      rw [hspare]
      exact Nat.le_mul_of_pos_left τ.sizeof hsub_pos
    have hlen_slot : slot_vs.length = τ.sizeof := by
      simp [slot_vs, Nat.min_eq_left hspare_ge]
    have hlen_rest : spare_rest.length = (cap - (xs.length + 1)) * τ.sizeof := by
      have h1 : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
      simp [spare_rest, hspare, h1, Nat.add_mul, Nat.one_mul]
    irevert Hbi_spare; rw [hspare_split]; iintro Hbi_spare
    icases (PL.Iris.pointsToSlice_append ⟨bi, xs.length * τ.sizeof⟩ (.own 1)
      slot_vs spare_rest).mp $$ Hbi_spare with ⟨Hslot, Hbi_spare'⟩
    iapply _root_.Iris.wp_fupd
    iapply (wp_vecPush_pl_body_spare hlt hlen_x hlen_slot hv hx hbuf hcap hlen hcond
        hoff helem hnl hret)
      $$ Hret_sz Hret_sl Hown Ha_sl Hslot
    iintro Hslot Ha_back
    iapply _root_.Iris.BI.later_intro
    ihave Helem_x : vecElemOwnAt τ I_T γt bi (xs.length * τ.sizeof) (elemToModel τ x_arg)
        $$ [Hslot Hown_x]
    · iapply (ownVal_to_vecElemOwnAt hτ hp_x) $$ Hslot Hown_x
    ihave Helems' : vecElemsOwnAt τ I_T γt bi 0 (xs ++ [elemToModel τ x_arg])
        $$ [Helems Helem_x]
    · iapply (vecElemsOwnAt_append τ I_T γt bi xs [elemToModel τ x_arg] 0).mpr
      isplitl [Helems]; · iexact Helems
      · rw [Nat.zero_add]; dsimp only [vecElemsOwnAt]; iframe Helem_x
    ihave Hspare' : ∃ spare'',
        ⌜spare''.length = (cap - (xs ++ [elemToModel τ x_arg]).length) * τ.sizeof⌝ ∗
        (⟨bi, (xs ++ [elemToModel τ x_arg]).length * τ.sizeof⟩ ↦slice spare'')
        $$ [Hbi_spare']
    · iexists spare_rest
      have hlen_app : (xs ++ [elemToModel τ x_arg]).length = xs.length + 1 := by simp
      isplitl []
      · ipureintro; rw [hlen_app, hlen_rest]
      · rw [hlen_app]
        irevert Hbi_spare'
        rw [show (⟨bi, xs.length * τ.sizeof⟩ : PL.Addr).shift slot_vs.length =
              ⟨bi, (xs.length + 1) * τ.sizeof⟩ by
                simp [PL.Addr.shift, hlen_slot, Nat.add_mul, Nat.one_mul]]
        iintro Hbi_spare'; iexact Hbi_spare'
    have hlen' : (xs ++ [elemToModel τ x_arg]).length ≤ cap := by simp; omega
    have hsp_out : vecStackProp (xs ++ [elemToModel τ x_arg]) [bi, cap] := ⟨hcap_pos, hlen'⟩
    ihave Hheap' : vecHeapOwn τ I_T γt (xs ++ [elemToModel τ x_arg]) [bi, cap]
        $$ [Hbi_sz Helems' Hspare']
    · dsimp only [vecHeapOwn]; iframe Hbi_sz Helems' Hspare'; ipureintro; exact hsp_out
    ihave Ha_back' : (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
        .lit (.int ((xs ++ [elemToModel τ x_arg]).length : Int))]) $$ [Ha_back]
    · dsimp only [vecStackCell0, vecStackCell1]
      rw [show (xs ++ [elemToModel τ x_arg]).length = xs.length + 1 by simp]
      iexact Ha_back
    iapply (vecPush_externFnBodySound_post hτ hadt hfd hsp_out hv_eq hshr_nil)
      $$ Haddr Ha_back' Hheap' Hwp

theorem vecPush_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (vecPushExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecPushExternOf τ name) := by
  refine externFnBodySound_binary_mut_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecPushExternOf τ name)
    (fLean := vecPushFnOf τ name) hfind
    (hnb₁ := ValidVecElem.hasBorrows_toSymbolicTy hτ)
    (hnb₀ := ValidVecElem.hasBorrows_vecSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs x_arg ℓ_pl v_in_llbc a vs_x v_x
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in hp_x
    calleeEnv b_v b_x localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_buf, _ | ⟨b_cap, _ | ⟨b_len, _ | ⟨b_cond, _ | ⟨b_newCap, _ |
    ⟨b_allocSz, _ | ⟨b_newBuf, _ | ⟨b_i, _ | ⟨b_off, _ | ⟨b_srcPtr, _ | ⟨b_dstPtr, _ |
      ⟨b_elemPtr, _ | ⟨b_newLen, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ #Haddr Hcells_v Hown_x Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs
  icases (ownVal_length_of_plain hp_x) $$ Hown_x with ⟨%hlen_x, Hown_x⟩
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.bot]), (b_cap, [.bot]),
       (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_allocSz, [.bot]),
       (b_newBuf, [.bot]), (b_i, [.bot]), (b_off, [.bot]), (b_srcPtr, [.bot]),
       (b_dstPtr, [.bot]), (b_elemPtr, [.bot]), (b_newLen, [.bot])] $$
      [Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons]
    iframe Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs
  have hfn_push : ∀ h_arg,
      vecPushFnOf τ name (cast h_arg (xs, x_arg)) =
        .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
          (vecPushSig_hasNonStaticMut τ name) rfl rfl
          (vecPushSig_backOutDataTysAt hτ name)).symm
          ((), fun _ : Unit => ITree.ret (xs ++ [elemToModel τ x_arg]))) := by
    intro _
    erw [cast_eq]
    dsimp only [vecPushFnOf, vecPushCore]
    simp only [hτ, ↓reduceDIte]
    exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_push, wpWithFail_ret,
    wrapReturnData_oneRegion_any (vecPushSigOf τ name).toSymbolicStub
      (vecPushSig_hasNonStaticMut τ name) rfl (inTys := []) rfl
      (vecPushSig_backOutDataTysAt hτ name)]
  dsimp only [vecPushSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal]
  iintro Hwp
  icases (ownValCells_vec_elim hτ hadt hp_in) $$ Hcells_v with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · have hbody := vecPush_externFnBodySound_nil (st := st) (E := E) (γt := γt) (a := a)
      (b_newCap := b_newCap) (b_allocSz := b_allocSz) (b_i := b_i)
      (b_srcPtr := b_srcPtr) (b_dstPtr := b_dstPtr)
      hτ hadt hfd hlen_x hp_x hsp hv_eq hshr_nil
      h_v h_x h_buf h_cap h_len h_cond h_new_buf h_off h_elem_ptr h_new_len h_ret
    dsimp only [vecPushPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Hown_x Ha_sl Hwp
  · cases hsp
  · have hbody := vecPush_externFnBodySound_buf (st := st) (E := E) (γt := γt) (a := a)
      hτ hadt hfd hlen_x hp_x hsp hv_eq hshr_nil
      h_v h_x h_buf h_cap h_len h_cond h_new_cap h_alloc_sz h_new_buf h_i h_off
      h_src_ptr h_dst_ptr h_elem_ptr h_new_len h_ret
    dsimp only [vecPushPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Hown_x Ha_sl Hheap Hwp
  · cases hsp

/-! ### 6. `vec_index` Soundness -/

private theorem vecIndex_wrapReturnData {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String)
    {h : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) =
      LLBCSharp.EraseReturn EmptyE (vecIndexSigOf τ name).toSymbolicStub}
    (r : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :
    LLBCSharp.wrapReturnData (E := EmptyE) (vecIndexSigOf τ name).toSymbolicStub (cast h r) =
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) r, []) := by
  have hno_mut := UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
    (vecIndexSig_noMut hτ name)
  unfold LLBCSharp.wrapReturnData
  have hcond : ((vecIndexSigOf τ name).toSymbolicStub.hasNonStaticMutSignature &&
      !(vecIndexSigOf τ name).toSymbolicStub.regions.isEmpty) = Bool.false := by
    simp [hno_mut]
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1; congr 1
  have hcast :
      cast (show LLBCSharp.EraseReturn EmptyE (vecIndexSigOf τ name).toSymbolicStub =
          LLBCSharp.eraseTy (.ref 0 (LLBCSharp.toSymbolicTy τ)) from
          by rw [LLBCSharp.EraseReturn, hno_mut]; rfl) (cast h r) = r :=
    eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  erw [hcast]

private theorem vecIndex_externFnBodySound_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (vecIndexSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {F : PosFrac} {q : Qp} {a : PL.Addr}
    {xs : List (tyModel τ).LeanTy} {auxs : List LLBC.ModelVal}
    {idx : Int} {bi cap : PL.BlockId}
    (hnonneg : 0 ≤ idx) (hlt : idx.toNat < xs.length)
    (hsp : vecStackProp xs [bi, cap])
    (hv_eq : i.arg_llbcs = [.borrowShr ℓ_pl, .lit (.int idx)])
    (hshr_eq : i.shrArgs =
      [(0, ℓ_pl, F, .adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
        (encodeVecShrAux [bi, cap] auxs))])
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_off b_buf retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len)
    (hoff : calleeEnv "off" = some b_off) (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_pl q
          (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux [bi, cap] auxs)) -∗
        shrLoanTokFrac γt ℓ_pl F.toShrFrac
          (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux [bi, cap] auxs))) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_off, [.bot]), (b_buf, [.bot])] -∗
      (a ↦slice{.own q}
        [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      vecHeapShr τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt q xs [bi, cap] auxs -∗
      (|={E}=> i.Ψ_itree (.inl (elemDataVal τ (xs[idx.toNat]'hlt), []))) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_off, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecIndexBodyPL τ)))
        @ st ; E {{ funSpecPost γt E i }} := by
  rcases hsp with ⟨hcap_pos, hlen_le⟩
  have hnb_τ := ValidVecElem.hasBorrows_toSymbolicTy hτ
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hrem Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; iintro Ha_sl
  icases (pointsToSlice_triple_elim a (.own q) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecIndexBody_ok hnonneg (by omega) hv hidx hcond hlen hoff hbuf hret)
    $$ Hret_sz Hret_sl Hown Ha0 Ha2
  iintro Ha0 Ha2
  ihave Ha_sl : a ↦slice{.own q}
      [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]
      $$ [Ha0 Ha1 Ha2]
  · dsimp only [vecStackCell0, vecStackCell1]
    iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  irevert Hheap; unfold vecHeapShr
  iintro ⟨_, Hbi_sz, Helems, Hbi_spare⟩
  icases (vecElemsShrAt_zipper τ I_T γt q bi xs auxs 0 idx.toNat hlt) $$ Helems
    with ⟨%aux_k, %u_k, %hmk, Hshr_q, Hclose⟩
  irevert Hshr_q Hclose; rw [Nat.zero_add]; iintro Hshr_q Hclose
  have hsh_llbc : LLBC.ShrPlainValTyLLBC τ u_k (elemDataVal τ (xs[idx.toNat]'hlt)) :=
    (mkShrVal_sound hmk).to_shrPlainValTyLLBC
  have hsh_sym : LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ)
      u_k (elemDataVal τ (xs[idx.toNat]'hlt)) :=
    shrPlainValTy_to_llbc.mpr hsh_llbc
  ihave Hshr_split : I_T.shr γt (q.half + q.half) ⟨bi, idx.toNat * τ.sizeof⟩ u_k $$ [Hshr_q]
  · rw [Qp.half_add_half]; iexact Hshr_q
  icases (I_T.fractional_shr γt ⟨bi, idx.toNat * τ.sizeof⟩ u_k).fractional q.half q.half |>.mp
    $$ Hshr_split with ⟨Hshr_1, Hshr_2⟩
  icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hsh_llbc).mp $$ Hshr_1 with Hcells_1
  imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, idx.toNat * τ.sizeof⟩) with ⟨%ℓ_out, #Haddr_out⟩
  imodintro
  have hno_mut : i.fd.hasNonStaticMutSignature = Bool.false := by
    rw [hfd]
    exact UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
      (vecIndexSig_noMut hτ name)
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simp only [vecIndexSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.or_false, hasBorrows_adt_vecSpec hτ, hnb_τ]
  have href_false : (LLBCSharp.toSymbolicTy τ).hasRef = Bool.false :=
    LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_τ
  unfold funSpecPost; rw [hno_mut, hno_proj]
  simp only [Bool.false_eq_true, ↓reduceIte]; rw [hfd]
  dsimp only [vecIndexSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
  iexists (.borrowShr ℓ_out), (elemDataVal τ (xs[idx.toNat]'hlt)), [],
    [(0, ℓ_out, PosFrac.const q.half, u_k)]
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, TyMatchesLLBC.shr hnb_τ, rfl, ?_⟩
    simp only [LLBCSharp.IrisWP.llbcShrLeaves]
    exact ShrTokMatch.cons_noNested href_false
      ⟨rfl, rfl, (by simp only [hnb_τ, Bool.false_eq_true, ↓reduceIte]; exact hsh_sym),
       hsh_sym.sizeof_eq⟩ ShrTokMatch.nil
  isplitl []
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨bi, idx.toNat * τ.sizeof⟩
      isplitl []; · iexact Haddr_out
      · ipureintro; rfl
    · ipureintro; trivial
  isplitl [Hcells_1]
  · dsimp only [List.map]; unfold rawShrTokBag rawShrTok
    isplitl [Hcells_1]
    · iexists ⟨bi, idx.toNat * τ.sizeof⟩
      isplitl [Hcells_1]
      · rw [PosFrac.const_toShrFrac, (shrLoanTokFrac_const_equiv γt ℓ_out q.half u_k).to_eq]
        unfold LLBC.Iris.shrLoanTok
        iexists ⟨bi, idx.toNat * τ.sizeof⟩
        isplitl []; · iexact Haddr_out
        · iexact Hcells_1
      · iexact Haddr_out
    · unfold rawShrTokBag; ipureintro; trivial
  iframe Hwp
  rw [hv_eq, hshr_eq]
  simp only [Bool.not_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  simp_abs_interp
  iapply (vecIndexBack_concreteAbsInterpG hτ hadt hlt hsh_llbc hcap_pos hlen_le)
    $$ Haddr Hrem Haddr_out Hshr_2 Ha_sl Hbi_sz Hclose Hbi_spare

theorem vecIndex_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (vecIndexExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecIndexExternOf τ name) := by
  refine externFnBodySound_binary_shr_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecIndexExternOf τ name)
    (fLean := vecIndexFnOf τ name) hfind
    (hnb₁ := rfl) (hnb₀ := ValidVecElem.hasBorrows_vecSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs idx ℓ_pl F_in q v_in a vs_idx v_idx
    hvs_eq hv_eq hhvs_eq hshr_eq hown_in hsz_in hp_idx
    calleeEnv b_v b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (tyModel τ).LeanTy at xs
  change Int at idx
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_off, _ | ⟨b_buf, _ | _⟩⟩⟩⟩ <;>
    try cases hlb
  unpack_callee_frame
  cases hp_idx
  iintro _ _ #Haddr Hshr_cells Hrem Hown_x Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  icases ownVal_lit_elim γt (.int idx) vs_idx $$ Hown_x with %hvs_x
  subst hvs_x
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
       (b_cond, [.bot]), (b_len, [.bot]), (b_off, [.bot]), (b_buf, [.bot])] $$
      [Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons, PL.compileLit]
    iframe Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  have hno_mut_i : i.fd.hasMutSignature = Bool.false := by
    rw [hfd]; exact vecIndexSig_noMut hτ name
  have hno_proj_i : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simp only [vecIndexSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.or_false, hasBorrows_adt_vecSpec hτ, ValidVecElem.hasBorrows_toSymbolicTy hτ]
  have hfail : ((vecIndexExternOf τ name).fnLeanFailPost i.Φ_fail i.Ψ_itree).onUnwind =
      i.Ψ_itree (.inr []) := by
    dsimp only [ExternFun.fnLeanFailPost, vecIndexExternOf, ExternFun.ofFnLean]
    rw [UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
      (vecIndexSig_noMut hτ name)]
    rfl
  have hret_eq : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) =
      LLBCSharp.EraseReturn EmptyE (vecIndexSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn,
      UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
        (vecIndexSig_noMut hτ name)]
    rfl
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx < 0
  · have hfn_neg : ∀ h_arg, vecIndexFnOf τ name (cast h_arg (xs, idx)) = ITree.unwind := by
      intro _
      erw [cast_eq]
      dsimp only [vecIndexFnOf, vecIndexCore]
      simp only [hτ, ↓reduceDIte, hneg, ↓reduceIte]
      exact cast_itree_unwind (h := hret_eq)
    irevert Hwp
    erw [hfn_neg, wpWithFail_unwind, hfail]
    iintro Hwp
    have hbody := wp_vecIndexBody_neg (st := st) (E := E) (τ := τ) (b_v := b_v)
      (b_len := b_len) (b_off := b_off) (b_buf := b_buf) (retBlock := retBlock) (a := a)
      (Φ := funSpecPost γt E i) hneg h_idx h_cond
    iapply hbody $$ Hret_sz Hret_sl Hown
    iintro !>
    ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v_in $$ [Hrem Hshr_cells]
    · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr Hshr_cells
    iapply (extern_post_panic_shr_0 (ρ := 0) (by rw [hfd]; rfl) hno_mut_i hno_proj_i) $$ Hwp
    simp only [hfd, hv_eq, hshr_eq, vecIndexSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap, List.flatten,
      List.filter, beq_self_eq_true, Bool.not_false, List.append]
    iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in v_in) $$ Haddr Htok
  · have hnonneg : 0 ≤ idx := by omega
    icases (shrValCells_vec_elim hτ hadt hown_in) $$ Hshr_cells
      with ⟨%ptrs, %auxs, ⟨%hv_in_eq, %hsp⟩, Ha_sl, Hheap⟩
    subst hv_in_eq
    by_cases hlt : idx.toNat < xs.length
    · rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
      · rcases hsp with rfl; cases hlt
      · cases hsp
      · have hfn_ok : ∀ h_arg,
            vecIndexFnOf τ name (cast h_arg (xs, idx)) =
              .ret (cast hret_eq (modelToElem τ (xs[idx.toNat]'hlt))) := by
          intro _
          erw [cast_eq]
          dsimp only [vecIndexFnOf, vecIndexCore]
          simp only [hτ, ↓reduceDIte, hneg, ↓reduceIte, List.getElem?_eq_getElem hlt]
          exact cast_itree_ret _ _
        irevert Hwp
        erw [hfn_ok, wpWithFail_ret, vecIndex_wrapReturnData hτ name]
        rw [show LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) (modelToElem τ (xs[idx.toNat]'hlt)) =
          elemDataVal τ (xs[idx.toNat]'hlt) from rfl]
        iintro Hwp
        have hbody := vecIndex_externFnBodySound_ok (st := st) (E := E) (γt := γt) (q := q) (a := a)
          hτ hadt hfd hnonneg hlt hsp hv_eq hshr_eq
          h_v h_idx h_cond h_len h_off h_buf h_ret
        iapply hbody $$ Haddr Hrem Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
      · cases hsp
    · have hoob : (xs.length : Int) ≤ idx := by omega
      have hoob_nat : xs.length ≤ idx.toNat := by omega
      have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none hoob_nat
      have hfn_oob : ∀ h_arg, vecIndexFnOf τ name (cast h_arg (xs, idx)) = ITree.unwind := by
        intro _
        erw [cast_eq]
        dsimp only [vecIndexFnOf, vecIndexCore]
        simp only [hτ, ↓reduceDIte, hneg, ↓reduceIte, hnone]
        exact cast_itree_unwind (h := hret_eq)
      irevert Hwp
      erw [hfn_oob, wpWithFail_unwind, hfail]
      iintro Hwp
      icases (pointsToSlice_triple_elim a (.own q) (vecStackCell0 ptrs) (vecStackCell1 ptrs)
        (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
      have hbody := wp_vecIndexBody_oob (st := st) (E := E) (τ := τ) (a := a) (q := q)
        (b_off := b_off) (b_buf := b_buf) (retBlock := retBlock)
        (Φ := funSpecPost γt E i) hnonneg hoob h_v h_idx h_cond h_len
      iapply hbody $$ Hret_sz Hret_sl Hown Ha2
      iintro !> Ha2
      ihave Ha_sl : a ↦slice{.own q}
          [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]
          $$ [Ha0 Ha1 Ha2]
      · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
      ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
          (.adtShr (vecSpec τ) (LLBC.toModelVal (.list (tyModel τ)) xs)
            (encodeVecShrAux ptrs auxs))
          $$ [Hrem Ha_sl Hheap]
      · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
        iapply (shrValCells_vec_intro hτ hadt hsp) $$ Ha_sl Hheap
      iapply (extern_post_panic_shr_0 (ρ := 0) (by rw [hfd]; rfl) hno_mut_i hno_proj_i) $$ Hwp
      simp only [hfd, hv_eq, hshr_eq, vecIndexSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap,
        List.flatten, List.filter, beq_self_eq_true, Bool.not_false, List.append]
      iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in _) $$ Haddr Htok

/-! ### 7. `vec_index_mut` Soundness (Tier-3 `FnLeanPanic`) -/

private theorem cast_sum_inl_same {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (h : (A ⊕ B) = (A' ⊕ B')) (a : A) :
    cast h (Sum.inl a) = Sum.inl (cast hA a) := by
  subst hA; subst hB; cases h; rfl

private theorem cast_sum_inr_same {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (h : (A ⊕ B) = (A' ⊕ B')) (b : B) :
    cast h (Sum.inr b) = Sum.inr (cast hB b) := by
  subst hA; subst hB; cases h; rfl

private theorem cast_fn_apply {A B R : Type} (h : A = B) (f : B → R) (a : A) :
    (cast (congrArg (fun X => X → R) h.symm) f) a = f (cast h a) := by
  subst h; rfl

private theorem cast_prod_snd {P A B : Type} (hB : A = B) (h : (P × B) = (P × A))
    (p : P) (b : B) :
    cast h (p, b) = (p, cast hB.symm b) := by
  subst hB; cases h; rfl

private theorem cast_prod_back_eq {τ : LLBC.Ty}
    {R : Type} (f : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) → R)
    (r : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (h : (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ×
          (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) → R)) =
        (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ×
          (LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) → R))) :
    cast h (r, f) =
      (r, fun z' => f (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z')) := by
  have heq_ty := eraseDataTy_eq_eraseTy (LLBCSharp.toSymbolicTy τ)
  rw [cast_prod_snd (congrArg (fun X => X → R) heq_ty) h r f]
  congr 1; funext z'
  rw [cast_fn_apply heq_ty f z', cast_eraseDataTy_eq_dataToEraseTy]

private theorem vecIndexMut_erasePanic_eq {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String) :
    (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy)) =
      LLBCSharp.ErasePanicReturn EmptyE (vecIndexMutSigOf τ name).toSymbolicStub := by
  rw [LLBCSharp.ErasePanicReturn, vecIndexMutSig_hasNonStaticMut τ name]
  change _ = (if Bool.true = Bool.true then
      LLBCSharp.EraseBackClosure EmptyE []
        ((vecIndexMutSigOf τ name).toSymbolicStub.backOutDataTysAt 0)
    else Unit)
  rw [ite_eq_left rfl, vecIndexMutSig_backOutDataTysAt hτ name]

private theorem vecIndexMut_eraseReturn_eq {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String) :
    (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ×
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) →
        ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) =
      LLBCSharp.EraseReturn EmptyE (vecIndexMutSigOf τ name).toSymbolicStub := by
  rw [UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
    (vecIndexMutSig_hasNonStaticMut τ name) rfl
    (vecIndexMutSig_retMutDataTysAt τ name)
    (vecIndexMutSig_backOutDataTysAt hτ name)]
  dsimp only [vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.eraseTy, LLBCSharp.EraseBackClosure, LLBCSharp.EraseTupleD,
    LLBCSharp.eraseDataTy, LLBC.ModelTy.LeanTy]
  rw [eraseDataTy_eq_eraseTy (LLBCSharp.toSymbolicTy τ)]

private theorem wrapPanicReturnData_vecIndexMut {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String) (xs : List (tyModel τ).LeanTy) :
    LLBCSharp.wrapPanicReturnData (E := EmptyE) (vecIndexMutSigOf τ name).toSymbolicStub
      (cast (vecIndexMut_erasePanic_eq hτ name) (fun _ => .ret xs)) =
      [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
        (fun _ => .ret xs)] :=
  wrapPanicReturnData_oneRegion_any (vecIndexMutSigOf τ name).toSymbolicStub
    (vecIndexMutSig_hasNonStaticMut τ name) rfl
    (vecIndexMutSig_backOutDataTysAt hτ name) (fun _ => .ret xs)

private theorem wrapReturnData_vecIndexMut {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String)
    (r : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (xs : List (tyModel τ).LeanTy) (k : Nat) :
    LLBCSharp.wrapReturnData (E := EmptyE) (vecIndexMutSigOf τ name).toSymbolicStub
      (cast (vecIndexMut_eraseReturn_eq hτ name)
        (r, fun x' => .ret (xs.set k (elemToModel τ x')))) =
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) r,
        [@LLBCSharp.wrapBackClosure EmptyE
          [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)]
          [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun z' => .ret (xs.set k
            (elemToModel τ (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z'))))]) := by
  have h1 : (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ×
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) →
        ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) =
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ×
        (LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)) →
          ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) := by
    rw [eraseDataTy_eq_eraseTy (LLBCSharp.toSymbolicTy τ)]
  have h2 := (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
    (vecIndexMutSig_hasNonStaticMut τ name) rfl
    (vecIndexMutSig_retMutDataTysAt τ name)
    (vecIndexMutSig_backOutDataTysAt hτ name)).symm
  have hcomb : cast (vecIndexMut_eraseReturn_eq hτ name)
      (r, fun x' => .ret (xs.set k (elemToModel τ x'))) =
      cast h2 (r, fun z' => .ret (xs.set k
        (elemToModel τ (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z')))) := by
    erw [← cast_prod_back_eq (fun x' => .ret (xs.set k (elemToModel τ x'))) r h1]
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
  rw [hcomb]
  erw [wrapReturnData_oneRegion_any (vecIndexMutSigOf τ name).toSymbolicStub
    (vecIndexMutSig_hasNonStaticMut τ name) rfl
    (vecIndexMutSig_retMutDataTysAt τ name)
    (vecIndexMutSig_backOutDataTysAt hτ name)]
  rfl

private theorem vecIndexMut_externFnBodySound_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (vecIndexMutSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs : List (tyModel τ).LeanTy} {idx : Int} {bi cap : PL.BlockId} {v_in_llbc : LLBC.Val}
    (hnonneg : 0 ≤ idx) (hlt : idx.toNat < xs.length)
    (hsp : vecStackProp xs [bi, cap])
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int idx)])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_off b_buf retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len)
    (hoff : calleeEnv "off" = some b_off) (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_off, [.bot]), (b_buf, [.bot])] -∗
      (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      vecHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs [bi, cap] -∗
      (|={E}=> i.Ψ_itree (.inl (elemDataVal τ (xs[idx.toNat]'hlt),
        [@LLBCSharp.wrapBackClosure EmptyE
          [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)]
          [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun z' => .ret (xs.set idx.toNat
            (elemToModel τ (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z'))))]))) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_off, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecIndexBodyPL τ)))
        @ st ; E {{ funSpecPost γt E i }} := by
  rcases hsp with ⟨hcap_pos, hlen_le⟩
  have hnb_τ := ValidVecElem.hasBorrows_toSymbolicTy hτ
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; iintro Ha_sl
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecIndexBody_ok hnonneg (by omega) hv hidx hcond hlen hoff hbuf hret)
    $$ Hret_sz Hret_sl Hown Ha0 Ha2
  iintro Ha0 Ha2
  ihave Ha_sl : a ↦slice
      [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]
      $$ [Ha0 Ha1 Ha2]
  · dsimp only [vecStackCell0, vecStackCell1]
    iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  irevert Hheap; unfold vecHeapOwn
  iintro ⟨_, Hbi_sz, Helems, Hbi_spare⟩
  icases (vecElemsOwnAt_zipper τ I_T γt bi xs 0 idx.toNat hlt) $$ Helems with ⟨Helem_k, Hclose⟩
  irevert Helem_k Hclose; rw [Nat.zero_add]; iintro Helem_k Hclose
  icases vecElemOwnAt_to_ownVal $$ Helem_k
    with ⟨%v_k, %vs_k, ⟨%hc_k, _⟩, Hsl_k, Hown_k⟩
  have hp_k_sym : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ)
      v_k (elemDataVal τ (xs[idx.toNat]'hlt)) :=
    ownPlainValTy_to_llbc.mpr hc_k.to_ownPlainValTyLLBC
  ihave Hcells_k : LLBC.Iris.ownValCells γt ⟨bi, idx.toNat * τ.sizeof⟩ v_k $$ [Hsl_k Hown_k]
  · iapply (LLBC.Iris.ownValCells_iff_ownVal hp_k_sym.to_ownPlainVal.hasOuterLoan_false).mpr
    iexists vs_k; iframe Hsl_k Hown_k
  imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, idx.toNat * τ.sizeof⟩) with ⟨%ℓ_out, #Haddr_out⟩
  imodintro
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simp only [vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.or_false, hasBorrows_adt_vecSpec hτ, hnb_τ]
  iapply (extern_post_mut_0' (ρ := 0)
    (.borrowMut ℓ_out v_k)
    (elemDataVal τ (xs[idx.toNat]'hlt))
    (LLBCSharp.wrapBackClosure
      [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)]
      [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
      (fun z' => .ret (xs.set idx.toNat
        (elemToModel τ (dataToEraseTy (LLBCSharp.toSymbolicTy τ) z')))))
    (by rw [hfd]; exact .«mut» hnb_τ hp_k_sym)
    (hregs := by rw [hfd]; rfl)
    (hmut := by rw [hfd]; exact vecIndexMutSig_hasNonStaticMut τ name)
    (hlen_vs := by rw [hfd]; rfl)
    (his_llbc := hp_k_sym.to_ownPlainVal.isLLBC)
    (hlen_v := by rw [hfd]; rfl)
    (hshr_empty := by
      simp only [hfd, vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves, LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_τ,
        Bool.false_eq_true, ↓reduceIte])
    (hno_proj := hno_proj))
    $$ [Hcells_k] Hwp [Ha_sl Hbi_sz Hclose Hbi_spare]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨bi, idx.toNat * τ.sizeof⟩
      isplitl []; · iexact Haddr_out
      · ipureintro; rfl
    · iexists ⟨bi, idx.toNat * τ.sizeof⟩
      isplitl []; · iexact Haddr_out
      · iexact Hcells_k
  · simp only [hfd, hv_eq, hshr_nil, vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
      beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    iapply (vecIndexMutBack_concreteAbsInterpG hτ hadt hcap_pos hlen_le)
      $$ Haddr Haddr_out Ha_sl Hbi_sz Hclose Hbi_spare

theorem vecIndexMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (vecIndexMutExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecIndexMutExternOf τ name) := by
  refine externFnBodySound_of_fnLeanPanic_2 (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecIndexMutExternOf τ name)
    (fLean := vecIndexMutFnOf τ name) hfind rfl rfl rfl (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs idx vs_v vs_idx v_v_llbc v_idx
    hvs_eq hv_eq hhvs_eq htm_v htm_idx hshr
    calleeEnv b_v b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (tyModel τ).LeanTy at xs
  change Int at idx
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_off, _ | ⟨b_buf, _ | _⟩⟩⟩⟩ <;>
    try cases hlb
  unpack_callee_frame
  obtain ⟨ℓ_pl, v_in_llbc, rfl, hp_in⟩ :=
    LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain (ValidVecElem.hasBorrows_vecSpec hτ) htm_v
  have hp_idx := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain rfl htm_idx
  cases hp_idx
  have href_vec : (LLBCSharp.Ty.adt (vecSpec τ)).hasRef = Bool.false :=
    LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false (ValidVecElem.hasBorrows_vecSpec hτ)
  have hshr_nil : i.shrArgs = [] := by
    cases h : i.shrArgs with
    | nil => rfl
    | cons _ _ =>
      rw [h] at hshr
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves, href_vec] at hshr
  have hno_proj_i : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simp only [vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.or_false, hasBorrows_adt_vecSpec hτ, ValidVecElem.hasBorrows_toSymbolicTy hτ]
  iintro _ _ ⟨_, Hown_v⟩ ⟨_, Hown_x⟩ _ Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  icases ownVal_borrowMut_elim γt ℓ_pl v_in_llbc vs_v $$ Hown_v
    with ⟨%a, #Haddr, %hvs_v, Hcells_v⟩
  subst hvs_v
  icases ownVal_lit_elim γt (.int idx) vs_idx $$ Hown_x with %hvs_x
  subst hvs_x
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
       (b_cond, [.bot]), (b_len, [.bot]), (b_off, [.bot]), (b_buf, [.bot])] $$
      [Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons, PL.compileLit, List.length]
    iframe Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  icases (ownValCells_vec_elim hτ hadt hp_in) $$ Hcells_v
    with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx < 0
  · have hfn_neg : ∀ h_arg,
        vecIndexMutFnOf τ name (cast h_arg (xs, idx)) =
          .ret (.inr (cast (vecIndexMut_erasePanic_eq hτ name) (fun _ => .ret xs))) := by
      intro _
      erw [cast_eq]
      dsimp only [vecIndexMutFnOf, vecIndexMutCore]
      simp only [hτ, ↓reduceDIte, hneg, ↓reduceIte]
      rw [cast_itree_ret (vecIndexMut_retSum_eq hτ name),
        cast_sum_inr_same (vecIndexMut_eraseReturn_eq hτ name)
          (vecIndexMut_erasePanic_eq hτ name) (vecIndexMut_retSum_eq hτ name)]
    irevert Hwp
    erw [hfn_neg, wpWithFail_ret]
    dsimp only
    rw [wrapPanicReturnData_vecIndexMut hτ name xs]
    iintro Hwp
    have hbody := wp_vecIndexBody_neg (st := st) (E := E) (τ := τ) (b_v := b_v)
      (b_len := b_len) (b_off := b_off) (b_buf := b_buf) (retBlock := retBlock) (a := a)
      (Φ := funSpecPost γt E i) hneg h_idx h_cond
    iapply hbody $$ Hret_sz Hret_sl Hown
    iintro !>
    iapply (extern_post_panic_mut_0 (ρ := 0)
        (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
          (fun _ => .ret xs))
        (by rw [hfd]; rfl) (by rw [hfd]; exact vecIndexMutSig_hasNonStaticMut τ name)
        hno_proj_i) $$ Hwp
    simp only [hfd, hv_eq, hshr_nil, vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap, List.flatten,
      List.filter, beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    iapply (vecMutOut_concreteAbsInterpG hτ hadt xs ptrs hsp) $$ Haddr Ha_sl Hheap
  · have hnonneg : 0 ≤ idx := by omega
    by_cases hlt : idx.toNat < xs.length
    · rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
      · rcases hsp with rfl; cases hlt
      · cases hsp
      · have hfn_ok : ∀ h_arg,
            vecIndexMutFnOf τ name (cast h_arg (xs, idx)) =
              .ret (.inl (cast (vecIndexMut_eraseReturn_eq hτ name)
                (modelToElem τ (xs[idx.toNat]'hlt),
                  fun x' => .ret (xs.set idx.toNat (elemToModel τ x'))))) := by
          intro _
          erw [cast_eq]
          dsimp only [vecIndexMutFnOf, vecIndexMutCore]
          simp only [hτ, ↓reduceDIte, hneg, ↓reduceIte, List.getElem?_eq_getElem hlt]
          rw [cast_itree_ret (vecIndexMut_retSum_eq hτ name),
            cast_sum_inl_same (vecIndexMut_eraseReturn_eq hτ name)
              (vecIndexMut_erasePanic_eq hτ name) (vecIndexMut_retSum_eq hτ name)]
        irevert Hwp
        erw [hfn_ok, wpWithFail_ret]
        dsimp only
        rw [wrapReturnData_vecIndexMut hτ name (modelToElem τ (xs[idx.toNat]'hlt)) xs idx.toNat]
        rw [show LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) (modelToElem τ (xs[idx.toNat]'hlt)) =
          elemDataVal τ (xs[idx.toNat]'hlt) from rfl]
        iintro Hwp
        have hbody := vecIndexMut_externFnBodySound_ok (st := st) (E := E) (γt := γt) (a := a)
          hτ hadt hfd hnonneg hlt hsp hv_eq hshr_nil
          h_v h_idx h_cond h_len h_off h_buf h_ret
        iapply hbody $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
      · cases hsp
    · have hoob : (xs.length : Int) ≤ idx := by omega
      have hoob_nat : xs.length ≤ idx.toNat := by omega
      have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none hoob_nat
      have hfn_oob : ∀ h_arg,
          vecIndexMutFnOf τ name (cast h_arg (xs, idx)) =
            .ret (.inr (cast (vecIndexMut_erasePanic_eq hτ name) (fun _ => .ret xs))) := by
        intro _
        erw [cast_eq]
        dsimp only [vecIndexMutFnOf, vecIndexMutCore]
        simp only [hτ, ↓reduceDIte, hneg, ↓reduceIte, hnone]
        rw [cast_itree_ret (vecIndexMut_retSum_eq hτ name),
          cast_sum_inr_same (vecIndexMut_eraseReturn_eq hτ name)
            (vecIndexMut_erasePanic_eq hτ name) (vecIndexMut_retSum_eq hτ name)]
      irevert Hwp
      erw [hfn_oob, wpWithFail_ret]
      dsimp only
      rw [wrapPanicReturnData_vecIndexMut hτ name xs]
      iintro Hwp
      icases (pointsToSlice_triple_elim a (.own 1) (vecStackCell0 ptrs) (vecStackCell1 ptrs)
        (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
      have hbody := wp_vecIndexBody_oob (st := st) (E := E) (τ := τ) (a := a) (q := 1)
        (b_off := b_off) (b_buf := b_buf) (retBlock := retBlock)
        (Φ := funSpecPost γt E i) hnonneg hoob h_v h_idx h_cond h_len
      iapply hbody $$ Hret_sz Hret_sl Hown Ha2
      iintro !> Ha2
      ihave Ha_sl : a ↦slice
          [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]
          $$ [Ha0 Ha1 Ha2]
      · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
      iapply (extern_post_panic_mut_0 (ρ := 0)
          (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "Vec" (.list (tyModel τ))]
            (fun _ => .ret xs))
          (by rw [hfd]; rfl) (by rw [hfd]; exact vecIndexMutSig_hasNonStaticMut τ name)
          hno_proj_i) $$ Hwp
      simp only [hfd, hv_eq, hshr_nil, vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap,
        List.flatten, List.filter, beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
      iapply (vecMutOut_concreteAbsInterpG hτ hadt xs ptrs hsp) $$ Haddr Ha_sl Hheap

end Soundness

/-! ## Section 4: Stage 1b `LinkedProgNested` Lift Helpers & Concrete/Nested Sanity Checks -/

section NestedAndSanityChecks

private theorem ty_allRegions_of_hasBorrows_false :
    ∀ {σ : LLBCSharp.Ty}, σ.hasBorrows = Bool.false → σ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, ty_allRegions_of_hasBorrows_false h.1,
      ty_allRegions_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simpa [LLBCSharp.Ty.allRegions] using ty_allRegions_of_hasBorrows_false h
  | .adt s, h => by
    dsimp only [LLBCSharp.Ty.hasBorrows] at h
    have hadt : ∀ (τ_l : LLBC.Ty), τ_l.hasBorrows = Bool.false → τ_l.allRegions = [] := fun τ_l =>
      @LLBC.Ty.rec
        (motive_1 := fun τs => τs.hasBorrows = Bool.false → τs.allRegions = [])
        (motive_2 := fun s' => s'.hasBorrows = Bool.false → s'.allRegions = [])
        (motive_3 := fun τ' => τ'.hasBorrows = Bool.false → τ'.allRegions = [])
        (fun _ => rfl)
        (fun _ _ ih_hd ih_tl hm => by
          simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hm
          simp [LLBC.TyList.allRegions, ih_hd hm.1, ih_tl hm.2])
        (fun _ _ _ _ _ _ _ ih_args hm => by
          simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
            List.isEmpty_iff] at hm
          simp [LLBC.AdtSpec.allRegions, hm.1, ih_args hm.2])
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ ih₀ ih₁ hm => by
          simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hm
          simp [LLBC.Ty.allRegions, ih₀ hm.1, ih₁ hm.2])
        (fun _ _ ih₀ ih₁ hm => by
          simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hm
          simp [LLBC.Ty.allRegions, ih₀ hm.1, ih₁ hm.2])
        (fun _ _ _ hm => by simp [LLBC.Ty.hasBorrows] at hm)
        (fun _ _ _ hm => by simp [LLBC.Ty.hasBorrows] at hm)
        (fun _ _ _ => rfl)
        (fun _ ih hm => by simpa [LLBC.Ty.allRegions] using ih hm)
        (fun _ ih hm => by simpa [LLBC.Ty.allRegions] using ih hm) τ_l
    exact hadt (.adt s) h

private theorem ty_nonStaticRegions_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : σ.nonStaticRegions = [] := by
  simp [LLBCSharp.Ty.nonStaticRegions, ty_allRegions_of_hasBorrows_false h]

private theorem ty_hasSelfNestedMut_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : σ.hasSelfNestedMut = Bool.false := by
  induction σ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ _ _ | refMut _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih₀ h.1, ih₁ h.2]

private theorem ty_collectNestedOuterRegions_of_hasBorrows_false (ρ : LLBC.RegionVar)
    {σ : LLBCSharp.Ty} (h : σ.hasBorrows = Bool.false) :
    σ.collectNestedOuterRegions ρ = [] := by
  induction σ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ _ _ | refMut _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]

private theorem ref0_staticShapeOk_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : (LLBCSharp.Ty.ref 0 σ).staticShapeOk = Bool.true := by
  simp [LLBCSharp.Ty.staticShapeOk, LLBCSharp.staticRegion,
    LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false _ h,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false h]

private theorem ref0_nonStaticRegions_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : (LLBCSharp.Ty.ref 0 σ).nonStaticRegions = [0] := by
  simp [LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Ty.allRegions,
    ty_allRegions_of_hasBorrows_false h, LLBCSharp.staticRegion]

private theorem ref0_hasSelfNestedMut_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : (LLBCSharp.Ty.ref 0 σ).hasSelfNestedMut = Bool.false :=
  ty_hasSelfNestedMut_of_hasBorrows_false (σ := σ) h

private theorem ref0_collectNestedOuterRegions_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) :
    (LLBCSharp.Ty.ref 0 σ).collectNestedOuterRegions 0 = [] :=
  ty_collectNestedOuterRegions_of_hasBorrows_false 0 (σ := σ) h

private theorem refMut0_staticShapeOk_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : (LLBCSharp.Ty.refMut 0 σ).staticShapeOk = Bool.true := by
  simp [LLBCSharp.Ty.staticShapeOk, LLBCSharp.staticRegion,
    LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false _ h,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false h]

private theorem refMut0_nonStaticRegions_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : (LLBCSharp.Ty.refMut 0 σ).nonStaticRegions = [0] := by
  simp [LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Ty.allRegions,
    ty_allRegions_of_hasBorrows_false h, LLBCSharp.staticRegion]

private theorem refMut0_hasSelfNestedMut_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : (LLBCSharp.Ty.refMut 0 σ).hasSelfNestedMut = Bool.false := by
  simp [LLBCSharp.Ty.hasSelfNestedMut, h, ty_hasSelfNestedMut_of_hasBorrows_false h]

private theorem refMut0_collectNestedOuterRegions_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) :
    (LLBCSharp.Ty.refMut 0 σ).collectNestedOuterRegions 0 = [] := by
  simp [LLBCSharp.Ty.collectNestedOuterRegions, h,
    ty_collectNestedOuterRegions_of_hasBorrows_false 0 h]

theorem vecNew_isFlatWF {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_new") : (vecNewExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecSpec hτ
  dsimp only [ExternFun.isFlatWF, vecNewExternOf, ExternFun.ofFnLean, vecNewSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk, LLBCSharp.toSymbolicTy]
  simp [LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hv,
    ty_nonStaticRegions_of_hasBorrows_false hv,
    ty_hasSelfNestedMut_of_hasBorrows_false hv]

theorem vecLen_isFlatWF {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_len") : (vecLenExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecSpec hτ
  have hi : LLBCSharp.Ty.int.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, vecLenExternOf, ExternFun.ofFnLean, vecLenSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [ref0_staticShapeOk_of_hasBorrows_false hv,
    ref0_nonStaticRegions_of_hasBorrows_false hv,
    ref0_hasSelfNestedMut_of_hasBorrows_false hv,
    ref0_collectNestedOuterRegions_of_hasBorrows_false hv,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hi,
    ty_nonStaticRegions_of_hasBorrows_false hi,
    ty_hasSelfNestedMut_of_hasBorrows_false hi,
    ty_collectNestedOuterRegions_of_hasBorrows_false 0 hi]

theorem vecPush_isFlatWF {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_push") : (vecPushExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecSpec hτ
  have he := ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hu : LLBCSharp.Ty.unit.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, vecPushExternOf, ExternFun.ofFnLean, vecPushSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [refMut0_staticShapeOk_of_hasBorrows_false hv,
    refMut0_nonStaticRegions_of_hasBorrows_false hv,
    refMut0_hasSelfNestedMut_of_hasBorrows_false hv,
    refMut0_collectNestedOuterRegions_of_hasBorrows_false hv,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false he,
    ty_nonStaticRegions_of_hasBorrows_false he,
    ty_hasSelfNestedMut_of_hasBorrows_false he,
    ty_collectNestedOuterRegions_of_hasBorrows_false 0 he,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hu,
    ty_nonStaticRegions_of_hasBorrows_false hu,
    ty_hasSelfNestedMut_of_hasBorrows_false hu,
    ty_collectNestedOuterRegions_of_hasBorrows_false 0 hu]

theorem vecPop_isFlatWF {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_pop") : (vecPopExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecSpec hτ
  have hret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, ValidVecElem.hasBorrows_toSymbolicTy hτ]
  dsimp only [ExternFun.isFlatWF, vecPopExternOf, ExternFun.ofFnLean, vecPopSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [refMut0_staticShapeOk_of_hasBorrows_false hv,
    refMut0_nonStaticRegions_of_hasBorrows_false hv,
    refMut0_hasSelfNestedMut_of_hasBorrows_false hv,
    refMut0_collectNestedOuterRegions_of_hasBorrows_false hv,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hret,
    ty_nonStaticRegions_of_hasBorrows_false hret,
    ty_hasSelfNestedMut_of_hasBorrows_false hret,
    ty_collectNestedOuterRegions_of_hasBorrows_false 0 hret]

theorem vecIndex_isFlatWF {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_index") : (vecIndexExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecSpec hτ
  have he := ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hi : LLBCSharp.Ty.int.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, vecIndexExternOf, ExternFun.ofFnLean, vecIndexSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [ref0_staticShapeOk_of_hasBorrows_false hv,
    ref0_nonStaticRegions_of_hasBorrows_false hv,
    ref0_hasSelfNestedMut_of_hasBorrows_false hv,
    ref0_collectNestedOuterRegions_of_hasBorrows_false hv,
    ref0_staticShapeOk_of_hasBorrows_false he,
    ref0_nonStaticRegions_of_hasBorrows_false he,
    ref0_hasSelfNestedMut_of_hasBorrows_false he,
    ref0_collectNestedOuterRegions_of_hasBorrows_false he,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hi,
    ty_nonStaticRegions_of_hasBorrows_false hi,
    ty_hasSelfNestedMut_of_hasBorrows_false hi,
    ty_collectNestedOuterRegions_of_hasBorrows_false 0 hi]

theorem vecIndexMut_isFlatWF {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_index_mut") : (vecIndexMutExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecSpec hτ
  have he := ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hi : LLBCSharp.Ty.int.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, vecIndexMutExternOf, ExternFun.ofFnLeanPanic, vecIndexMutSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [refMut0_staticShapeOk_of_hasBorrows_false hv,
    refMut0_nonStaticRegions_of_hasBorrows_false hv,
    refMut0_hasSelfNestedMut_of_hasBorrows_false hv,
    refMut0_collectNestedOuterRegions_of_hasBorrows_false hv,
    refMut0_staticShapeOk_of_hasBorrows_false he,
    refMut0_nonStaticRegions_of_hasBorrows_false he,
    refMut0_hasSelfNestedMut_of_hasBorrows_false he,
    refMut0_collectNestedOuterRegions_of_hasBorrows_false he,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hi,
    ty_nonStaticRegions_of_hasBorrows_false hi,
    ty_hasSelfNestedMut_of_hasBorrows_false hi,
    ty_collectNestedOuterRegions_of_hasBorrows_false 0 hi]

theorem vecFree_isFlatWF {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_free") : (vecFreeExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecSpec hτ
  have hu : LLBCSharp.Ty.unit.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, vecFreeExternOf, ExternFun.ofFnLean, vecFreeSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hv,
    ty_nonStaticRegions_of_hasBorrows_false hv,
    ty_hasSelfNestedMut_of_hasBorrows_false hv,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hu,
    ty_nonStaticRegions_of_hasBorrows_false hu,
    ty_hasSelfNestedMut_of_hasBorrows_false hu]

theorem vecNew_toNested_wellFormed {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_new") : (vecNewExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (vecNew_wellFormed τ name) (vecNew_isFlatWF hτ name)

theorem vecLen_toNested_wellFormed {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_len") : (vecLenExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (vecLen_wellFormed τ name) (vecLen_isFlatWF hτ name)

theorem vecPush_toNested_wellFormed {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_push") : (vecPushExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (vecPush_wellFormed τ name) (vecPush_isFlatWF hτ name)

theorem vecPop_toNested_wellFormed {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_pop") : (vecPopExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (vecPop_wellFormed τ name) (vecPop_isFlatWF hτ name)

theorem vecIndex_toNested_wellFormed {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_index") : (vecIndexExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (vecIndex_wellFormed τ name) (vecIndex_isFlatWF hτ name)

theorem vecIndexMut_toNested_wellFormed {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_index_mut") : (vecIndexMutExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (vecIndexMut_wellFormed τ name) (vecIndexMut_isFlatWF hτ name)

theorem vecFree_toNested_wellFormed {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String := "vec_free") : (vecFreeExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (vecFree_wellFormed τ name) (vecFree_isFlatWF hτ name)

theorem vecNew_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (vecNewExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecNewExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (vecNew_isFlatWF hτ name) hnodup hmem
    (vecNew_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, vecNewSigOf]))

theorem vecLen_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (vecLenExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecLenExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (vecLen_isFlatWF hτ name) hnodup hmem
    (vecLen_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, vecLenSigOf]))

theorem vecPush_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (vecPushExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecPushExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (vecPush_isFlatWF hτ name) hnodup hmem
    (vecPush_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, vecPushSigOf]))

theorem vecPop_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (vecPopExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecPopExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (vecPop_isFlatWF hτ name) hnodup hmem
    (vecPop_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, vecPopSigOf]))

theorem vecIndex_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (vecIndexExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecIndexExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (vecIndex_isFlatWF hτ name) hnodup hmem
    (vecIndex_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, vecIndexSigOf]))

theorem vecIndexMut_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (vecIndexMutExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecIndexMutExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (vecIndexMut_isFlatWF hτ name) hnodup hmem
    (vecIndexMut_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, vecIndexMutSigOf]))

theorem vecFree_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty) (hτ : ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (vecFreeExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (vecFreeExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (vecFree_isFlatWF hτ name) hnodup hmem
    (vecFree_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, vecFreeSigOf]))

/-! ### Concrete & Nested `ValidVecElem` / Definitional `LeanTy` Sanity Checks -/

theorem validVecElem_int_check : ValidVecElem .int = Bool.true := rfl
theorem validVecElem_bool_check : ValidVecElem .bool = Bool.true := rfl
theorem validVecElem_pair_int_int_check : ValidVecElem (.pair .int .int) = Bool.true := rfl
theorem validVecElem_sum_unit_int_check : ValidVecElem (.sum .unit .int) = Bool.true := rfl
theorem validVecElem_nested_vec_int_check :
    ValidVecElem (.adt (vecSpec .int)) = Bool.true := rfl
theorem validVecElem_doubly_nested_vec_check :
    ValidVecElem (.adt (vecSpec (.adt (vecSpec (.pair .int .bool))))) = Bool.true := rfl

theorem eraseTy_vec_int_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (vecSpec .int))) = List Int := rfl

theorem eraseTy_vec_bool_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (vecSpec .bool))) = List Bool := rfl

theorem eraseTy_vec_pair_int_int_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (vecSpec (.pair .int .int)))) =
      List (Int × Int) := rfl

theorem eraseTy_nested_vec_int_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (vecSpec (.adt (vecSpec .int))))) =
      List (List Int) := rfl

end NestedAndSanityChecks

end LeanDev.LLBC.VecLib
