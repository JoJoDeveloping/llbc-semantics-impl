import LeanDev.Examples.Lib.VecDeque

/-!
# Soundness Proofs for Type-Parametric `VecDeque<τ>` (`LeanDev/Examples/Lib/VecDequeSound.lean`)

Provides:
- **Section 1**: `ownVal` / `ownValCells` / `shrValCells` ownership bridges for `VecDeque<τ>`,
  `dequeMutOut_concreteAbsInterpG`, and factored `TWP`/`WP` lemmas for `dequeGrowBranchPL`,
  `dequeEnsureSparePL`, `dequePushBackTailPL`, and `dequePushFrontTailPL`.
- **Section 2**: Parametric `ExternFnBodySound` theorems for all 10 `VecDeque<τ>` operations
  (`dequeNew_externFnBodySound`, `dequeLen_externFnBodySound`, `dequeIsEmpty_externFnBodySound`,
  `dequePushBack_externFnBodySound`, `dequePushFront_externFnBodySound`,
  `dequePopFront_externFnBodySound`, `dequePopBack_externFnBodySound`,
  `dequeClear_externFnBodySound`, `dequeFree_externFnBodySound`, and
  `dequeSwap_externFnBodySound`).
- **Section 3**: High-level `@[simp]` / rewriting unfolding lemmas for all `*FnOf` and
  `elemToModel`/`modelToElem`, Stage 1b `LinkedProgNested` lift helpers, and concrete/nested
  smoke checks (`.int`, `.pair .int (.pair .int .int)`, `Vec<VecDeque<Int>>`, and
  `VecDeque<Vec<Int>>` under `vecAndDequeAdtEnv`).
-/

namespace LeanDev.LLBC.VecDequeLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Ownership Bridges, Backward Closures, & Shared Push `PL` WPs -/

section OwnershipAndPushWPs

theorem deque_ownPlainValTy_to_llbc {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal} :
    LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v hv ↔
      LLBC.OwnPlainValTyLLBC τ v hv := by
  rw [LLBCSharp.IrisWP.OwnPlainValTy.to_llbc, UnsafeAutomation.toLLBCTy_toSymbolicTy]

theorem deque_ownVal_length_of_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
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

theorem ownVal_deque_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {xs : List (VecLib.tyModel τ).LeanTy} {ptrs : List Nat}
    (hsp : dequeStackProp xs ptrs) :
    dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs ⊢
      LLBC.Iris.ownVal (GF := GF) γt
        (.adt (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs)
          (LLBC.toModelVal (.list .nat) ptrs)
          (dequeStackCells ptrs xs.length))
        (dequeStackCells ptrs xs.length) := by
  iintro Hheap
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  isplitl []
  · ipureintro; exact ⟨rfl, rfl⟩
  · isplitl []; · ipureintro; rfl
    rw [hadt τ hτ]
    dsimp only [vecDequeSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
    unfold vecDequeAdtOwn
    simp only [LLBC.ofModelVal_toModelVal]
    iframe Hheap
    ipureintro
    exact ⟨hτ, fun hs => LLBC.Iris.evalTySem_send hs,
      fun hs => LLBC.Iris.evalTySem_sync hs, hsp, trivial⟩

theorem ownVal_deque_elim {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {v : LLBC.Val} {vs : PL.PLVal} {xs : List (VecLib.tyModel τ).LeanTy}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt (vecDequeSpec τ)) v
      (.adt "VecDeque" (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs))) :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢
      ∃ ptrs : List Nat,
        ⌜dequeStackProp xs ptrs ∧ vs = dequeStackCells ptrs xs.length⌝ ∗
        dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          γt xs ptrs := by
  obtain ⟨mv, ownAux, vs_adt, rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  rw [hadt τ hτ]
  dsimp only [vecDequeSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecDequeAdtOwn
  simp only [LLBC.ofModelVal_toModelVal]
  cases LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨⟨%hvs_eq, _⟩, _, ⟨_, _, _, %hsp, %hvs_adt⟩, Hheap⟩
    subst hvs_eq hvs_adt
    iexists ptrs; iframe Hheap; ipureintro; exact ⟨hsp, rfl⟩

theorem ownValCells_deque_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {a : PL.Addr} {xs : List (VecLib.tyModel τ).LeanTy} {ptrs : List Nat}
    (hsp : dequeStackProp xs ptrs) :
    ⊢@{IProp GF}
      (a ↦slice dequeStackCells ptrs xs.length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs -∗
      LLBC.Iris.ownValCells γt a
        (.adt (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs)
          (LLBC.toModelVal (.list .nat) ptrs)
          (dequeStackCells ptrs xs.length)) := by
  iintro Hsl Hheap
  rw [LLBC.Iris.ownValCells.eq_def]
  isplitl []; · ipureintro; rfl
  rw [hadt τ hτ]
  dsimp only [vecDequeSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecDequeAdtOwn
  simp only [LLBC.ofModelVal_toModelVal]
  iframe Hsl Hheap
  ipureintro
  exact ⟨hτ, fun hs => LLBC.Iris.evalTySem_send hs,
    fun hs => LLBC.Iris.evalTySem_sync hs, hsp, trivial⟩

theorem ownValCells_deque_elim {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {a : PL.Addr} {v : LLBC.Val} {xs : List (VecLib.tyModel τ).LeanTy}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt (vecDequeSpec τ)) v
      (.adt "VecDeque" (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs))) :
    LLBC.Iris.ownValCells (GF := GF) γt a v ⊢
      ∃ ptrs : List Nat,
        ⌜dequeStackProp xs ptrs⌝ ∗
        (a ↦slice dequeStackCells ptrs xs.length) ∗
        dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          γt xs ptrs := by
  obtain ⟨mv, ownAux, vs_adt, rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  rw [LLBC.Iris.ownValCells.eq_def]; dsimp only
  rw [hadt τ hτ]
  dsimp only [vecDequeSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecDequeAdtOwn
  simp only [LLBC.ofModelVal_toModelVal]
  cases LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨_, Hsl, ⟨_, _, _, %hsp, %hvs_adt⟩, Hheap⟩
    subst hvs_adt
    iexists ptrs; iframe Hsl Hheap; ipureintro; exact hsp

theorem shrValCells_deque_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr}
    {xs : List (VecLib.tyModel τ).LeanTy} {ptrs : List Nat} {auxs : List LLBC.ModelVal}
    (hsp : dequeStackProp xs ptrs) :
    ⊢@{IProp GF}
      (a ↦slice{.own q} dequeStackCells ptrs xs.length) -∗
      dequeHeapShr τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt q xs ptrs auxs -∗
      LLBC.Iris.shrValCells γt q a
        (.adtShr (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs)
          (VecLib.encodeVecShrAux ptrs auxs)) := by
  iintro Hsl Hheap
  rw [LLBC.Iris.shrValCells.eq_def]; dsimp only
  rw [hadt τ hτ]
  dsimp only [vecDequeSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecDequeAdtShr
  rw [LLBC.ofModelVal_toModelVal, VecLib.decodeVecShrAux_encodeVecShrAux]
  dsimp only
  iframe Hsl Hheap
  ipureintro
  exact ⟨hτ, fun hs => LLBC.Iris.evalTySem_send hs,
    fun hs => LLBC.Iris.evalTySem_sync hs, hsp⟩

theorem shrValCells_deque_elim {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {u : LLBC.Val}
    {xs : List (VecLib.tyModel τ).LeanTy}
    (hp : LLBCSharp.IrisWP.ShrPlainValTy (.adt (vecDequeSpec τ)) u
      (.adt "VecDeque" (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs))) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢
      ∃ (ptrs : List Nat) (auxs : List LLBC.ModelVal),
        ⌜u = .adtShr (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs)
            (VecLib.encodeVecShrAux ptrs auxs) ∧
          dequeStackProp xs ptrs⌝ ∗
        (a ↦slice{.own q} dequeStackCells ptrs xs.length) ∗
        dequeHeapShr τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          γt q xs ptrs auxs := by
  obtain ⟨mv, shrAux, rfl, heq, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  rw [LLBC.Iris.shrValCells.eq_def]; dsimp only
  rw [hadt τ hτ]
  dsimp only [vecDequeSemAdtEntry, UnsafeAutomation.mkSimpleAdtEntry]
  unfold vecDequeAdtShr
  rw [LLBC.ofModelVal_toModelVal]
  cases hdec : VecLib.decodeVecShrAux shrAux with
  | none => iintro Hfalse; iexfalso; iexact Hfalse
  | some pa =>
    rcases pa with ⟨ptrs, auxs⟩
    have haux_eq : shrAux = VecLib.encodeVecShrAux ptrs auxs :=
      VecLib.decodeVecShrAux_eq_some_iff.mp hdec
    subst haux_eq
    iintro ⟨⟨_, _, _, %hsp⟩, Hsl, Hheap⟩
    iexists ptrs, auxs; iframe Hsl Hheap; ipureintro; exact ⟨rfl, hsp⟩

theorem deque_ownVal_to_vecElemOwnAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {γt : LLBC.ThreadId} {bi : PL.BlockId} {off : Nat}
    {x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)} {v_x : LLBC.Val} {vs_x : PL.PLVal}
    (hp_x : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_x
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x)) :
    ⊢@{IProp GF}
      (⟨bi, off⟩ ↦slice vs_x) -∗
      LLBC.Iris.ownVal γt v_x vs_x -∗
      VecLib.vecElemOwnAt τ
        (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt bi off (VecLib.elemToModel τ x) := by
  iintro Hsl Hown
  icases (deque_ownVal_length_of_plain hp_x) $$ Hown with ⟨%hlen, Hown⟩
  have hp_llbc : LLBC.OwnPlainValTyLLBC τ v_x
      (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x) :=
    deque_ownPlainValTy_to_llbc.mp hp_x
  icases (VecLib.ownVal_to_canon hp_llbc) $$ Hown with ⟨%v_c, %hc, Hown_c⟩
  have hdv_eq : LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x =
      VecLib.elemDataVal τ (VecLib.elemToModel τ x) := by
    simp [VecLib.elemDataVal, VecLib.modelToElem_elemToModel hτ]
  rw [hdv_eq] at hc
  unfold VecLib.vecElemOwnAt
  iexists v_c, vs_x
  isplitl []; · ipureintro; exact ⟨hc, hlen⟩
  iframe Hsl
  iapply (LLBC.Iris.evalTySem_own_iff_ownVal hc.to_ownPlainValTyLLBC).mpr $$ Hown_c

theorem deque_vecElemOwnAt_to_ownVal {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} {γt : LLBC.ThreadId} {bi : PL.BlockId} {off : Nat}
    {y : (VecLib.tyModel τ).LeanTy} :
    VecLib.vecElemOwnAt τ
        (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt bi off y ⊢
      ∃ (v_y : LLBC.Val) (vs_y : PL.PLVal),
        ⌜VecLib.OwnCanonValTy τ v_y (VecLib.elemDataVal τ y) ∧ vs_y.length = τ.sizeof⌝ ∗
        (⟨bi, off⟩ ↦slice vs_y) ∗
        LLBC.Iris.ownVal γt v_y vs_y := by
  unfold VecLib.vecElemOwnAt
  iintro ⟨%v_y, %vs_y, ⟨%hc, %hlen⟩, Hsl, HI⟩
  iexists v_y, vs_y
  isplitl []; · ipureintro; exact ⟨hc, hlen⟩
  iframe Hsl
  iapply (LLBC.Iris.evalTySem_own_iff_ownVal hc.to_ownPlainValTyLLBC).mp $$ HI

theorem deque_ownVal_pop_left {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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

theorem deque_ownVal_pop_right {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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

theorem dequeMutOut_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {ℓ_pl : LLBC.Loan}
    (xs_out : List (VecLib.tyModel τ).LeanTy) (ptrs_out : List Nat)
    (hsp : dequeStackProp xs_out ptrs_out) {a : PL.Addr} :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice dequeStackCells ptrs_out xs_out.length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs_out ptrs_out -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [] [(ℓ_pl, LLBCSharp.Ty.adt (vecDequeSpec τ))] [] []
        (LLBCSharp.wrapBackClosure []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
          (fun _ => .ret xs_out))
        Bool.true := by
  iintro #Haddr Ha_sl Hheap
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iapply (concreteAbsInterpG_mut_out_only_framed γt E
    iprop((a ↦slice dequeStackCells ptrs_out xs_out.length) ∗
      dequeHeapOwn τ I_T γt xs_out ptrs_out)
    ℓ_pl (LLBCSharp.Ty.adt (vecDequeSpec τ)) a _ fun Φ_fail Ψ => by
      iintro ⟨Ha_sl, Hheap⟩ #Haddr Hwp
      irevert Hwp
      dsimp only [wpMWithFail]
      rw [show ([] : List LLBCSharp.DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
        LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret, wpWithFail_ret]
      dsimp only [LLBCSharp.toDataTupleD, LLBCSharp.toDataValD]
      iintro HΨ; imod HΨ; imodintro
      iexists .adt "VecDeque" (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs_out),
        .adt (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs_out)
          (LLBC.toModelVal (.list .nat) ptrs_out)
          (dequeStackCells ptrs_out xs_out.length)
      isplitl []
      · ipureintro
        exact LLBCSharp.IrisWP.OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
      iframe HΨ
      iapply (ownValCells_deque_intro hτ hadt hsp) $$ Ha_sl Hheap)
    $$ [Ha_sl Hheap] Haddr
  iframe Ha_sl Hheap

/-! ### Factored `TWP` Lemmas for `dequeGrowBranchPL`, `dequeEnsureSparePL`, & Push Tails -/

/-- Bundled ownership of the 12 scratch local cells used internally by `dequeEnsureSparePL`
    (`cond`, `new_cap`, `alloc_sz`, `new_buf`, `n1`, `src_base`, `dst_base`, `cnt`, `i`, `off`,
    `src_ptr`, `dst_ptr`). Keeping these bundled avoids quadratic 35-argument `iapply` chains. -/
def dequeScratchCells {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
     b_cnt b_i b_off b_srcPtr b_dstPtr : PL.BlockId) : IProp GF :=
  iprop(
    (∃ c, ⟨b_cond, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_newCap, 0⟩ ↦cell c) ∗
    (∃ c, ⟨b_allocSz, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_newBuf, 0⟩ ↦cell c) ∗
    (∃ c, ⟨b_n1, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_srcBase, 0⟩ ↦cell c) ∗
    (∃ c, ⟨b_dstBase, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_cnt, 0⟩ ↦cell c) ∗
    (∃ c, ⟨b_i, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_off, 0⟩ ↦cell c) ∗
    (∃ c, ⟨b_srcPtr, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_dstPtr, 0⟩ ↦cell c))

theorem dequeScratchCells_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
     b_cnt b_i b_off b_srcPtr b_dstPtr : PL.BlockId}
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : PL.Cell} :
    ⊢@{IProp GF}
      (⟨b_cond, 0⟩ ↦cell c1) -∗ (⟨b_newCap, 0⟩ ↦cell c2) -∗
      (⟨b_allocSz, 0⟩ ↦cell c3) -∗ (⟨b_newBuf, 0⟩ ↦cell c4) -∗
      (⟨b_n1, 0⟩ ↦cell c5) -∗ (⟨b_srcBase, 0⟩ ↦cell c6) -∗
      (⟨b_dstBase, 0⟩ ↦cell c7) -∗ (⟨b_cnt, 0⟩ ↦cell c8) -∗
      (⟨b_i, 0⟩ ↦cell c9) -∗ (⟨b_off, 0⟩ ↦cell c10) -∗
      (⟨b_srcPtr, 0⟩ ↦cell c11) -∗ (⟨b_dstPtr, 0⟩ ↦cell c12) -∗
      dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
        b_cnt b_i b_off b_srcPtr b_dstPtr := by
  iintro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12; unfold dequeScratchCells
  isplitl [H1]; · iexists c1; iexact H1
  isplitl [H2]; · iexists c2; iexact H2
  isplitl [H3]; · iexists c3; iexact H3
  isplitl [H4]; · iexists c4; iexact H4
  isplitl [H5]; · iexists c5; iexact H5
  isplitl [H6]; · iexists c6; iexact H6
  isplitl [H7]; · iexists c7; iexact H7
  isplitl [H8]; · iexists c8; iexact H8
  isplitl [H9]; · iexists c9; iexact H9
  isplitl [H10]; · iexists c10; iexact H10
  isplitl [H11]; · iexists c11; iexact H11
  iexists c12; iexact H12

theorem dequeScratchCells_elim {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
     b_cnt b_i b_off b_srcPtr b_dstPtr : PL.BlockId} :
    dequeScratchCells (GF := GF) b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
        b_cnt b_i b_off b_srcPtr b_dstPtr ⊢
      (∃ c, ⟨b_cond, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_newCap, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_allocSz, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_newBuf, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_n1, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_srcBase, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_dstBase, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_cnt, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_i, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_off, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_srcPtr, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_dstPtr, 0⟩ ↦cell c) := by
  unfold dequeScratchCells; iintro H; iexact H

private theorem twp_dequeGrowAlloc {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {calleeEnv : PL.Iris.VarEnv}
    {b_cap b_newCap b_allocSz b_newBuf : PL.BlockId} {cap : Nat}
    {c_nc c_asz c_nb : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hcap : calleeEnv "cap" = some b_cap) (hnC : calleeEnv "new_cap" = some b_newCap)
    (hasz : calleeEnv "alloc_sz" = some b_allocSz) (hnbuf : calleeEnv "new_buf" = some b_newBuf) :
    ⊢@{IProp GF}
      (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_newCap, 0⟩ ↦cell c_nc) -∗ (⟨b_allocSz, 0⟩ ↦cell c_asz) -∗
      (⟨b_newBuf, 0⟩ ↦cell c_nb) -∗
      (∀ bi_new : PL.BlockId,
        (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_newCap, 0⟩ ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (⟨b_allocSz, 0⟩ ↦cell .lit (.int ((2 * cap * τ.sizeof : Nat) : Int))) -∗
        (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (bi_new ↦sz (2 * cap * τ.sizeof)) -∗
        (⟨bi_new, 0⟩ ↦slice List.replicate (2 * cap * τ.sizeof) .bot) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequeGrowAllocPL τ)) @ st ; E [{ Φ }] := by
  iintro Hbcap HbnC Hbasz Hbnb HΦ
  dsimp only [dequeGrowAllocPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hcap, hnC, hasz, hnbuf]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (cap : Int) * 2 = ((2 * cap : Nat) : Int) by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show ((2 * cap : Nat) : Int) * (τ.sizeof : Int) = ((2 * cap * τ.sizeof : Nat) : Int) by
      exact (Int.natCast_mul (2 * cap) τ.sizeof).symm]
  dsimp only [PL.PLVal.int]
  pl_steps
  iintro %bi_new Hnew_sz Hnew_sl
  rw [Int.toNat_natCast]
  pl_steps
  iapply HΦ $$ %bi_new Hbcap HbnC Hbasz Hbnb Hnew_sz Hnew_sl

private theorem twp_dequeGrowCopy1 {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {calleeEnv : PL.Iris.VarEnv}
    {b_buf b_cap b_head b_cond b_newBuf b_n1 b_srcBase b_dstBase b_cnt b_i
     b_off b_srcPtr b_dstPtr : PL.BlockId}
    {bi bi_new : PL.BlockId} {cap head : Nat} {cells₁ : PL.PLVal}
    (hhead_lt : head < cap) (hl₁ : cells₁.length = (cap - head) * τ.sizeof)
    {c_cond c_n1 c_sb c_db c_cnt c_i c_off c_sp c_dp : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hhead : calleeEnv "head" = some b_head) (hcond : calleeEnv "cond" = some b_cond)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hn1 : calleeEnv "n1" = some b_n1)
    (hsb : calleeEnv "src_base" = some b_srcBase) (hdb : calleeEnv "dst_base" = some b_dstBase)
    (hcnt : calleeEnv "cnt" = some b_cnt) (hi : calleeEnv "i" = some b_i)
    (hoff : calleeEnv "off" = some b_off) (hsp : calleeEnv "src_ptr" = some b_srcPtr)
    (hdp : calleeEnv "dst_ptr" = some b_dstPtr) :
    ⊢@{IProp GF}
      (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗ (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗ (⟨b_n1, 0⟩ ↦cell c_n1) -∗
      (⟨b_srcBase, 0⟩ ↦cell c_sb) -∗ (⟨b_dstBase, 0⟩ ↦cell c_db) -∗
      (⟨b_cnt, 0⟩ ↦cell c_cnt) -∗ (⟨b_i, 0⟩ ↦cell c_i) -∗
      (⟨b_off, 0⟩ ↦cell c_off) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_sp) -∗
      (⟨b_dstPtr, 0⟩ ↦cell c_dp) -∗
      (⟨bi, head * τ.sizeof⟩ ↦slice cells₁) -∗
      (⟨bi_new, 0⟩ ↦slice List.replicate ((cap - head) * τ.sizeof) .bot) -∗
      (∀ c_off1 c_sp1 c_dp1,
        (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗ (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
        (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_n1, 0⟩ ↦cell .lit (.int ((cap - head : Nat) : Int))) -∗
        (⟨b_srcBase, 0⟩ ↦cell .ptr ⟨bi, head * τ.sizeof⟩) -∗
        (⟨b_dstBase, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_cnt, 0⟩ ↦cell .lit (.int ((cap - head : Nat) : Int))) -∗
        (⟨b_i, 0⟩ ↦cell .lit (.int ((cap - head : Nat) : Int))) -∗
        (⟨b_off, 0⟩ ↦cell c_off1) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_sp1) -∗
        (⟨b_dstPtr, 0⟩ ↦cell c_dp1) -∗
        (⟨bi, head * τ.sizeof⟩ ↦slice cells₁) -∗
        (⟨bi_new, 0⟩ ↦slice cells₁) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequeGrowCopy1PL τ)) @ st ; E [{ Φ }] := by
  iintro Hbbuf Hbcap Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₁ Hdst₁ HΦ
  unfold dequeGrowCopy1PL
  generalize hloopS : dequeCopyLoopStmt τ = loopStmt
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  generalize hloopE : PL.Iris.toRuntimeStmt calleeEnv loopStmt = loopExpr
  rw [hbuf, hcap, hhead, hnbuf, hn1, hsb, hdb, hcnt, hi, hoff]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (cap : Int) - (head : Int) = ((cap - head : Nat) : Int) by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (head : Int) * (τ.sizeof : Int) = ((head * τ.sizeof : Nat) : Int) by
      exact (Int.natCast_mul head τ.sizeof).symm]
  dsimp only [PL.PLVal.int]
  pl_steps
  simp only [Int.toNat_natCast]
  try rw [show (⟨bi, 0⟩ : PL.Addr).shift (head * τ.sizeof) =
      ⟨bi, head * τ.sizeof⟩ by simp [PL.Addr.shift]]
  pl_steps
  rw [← hloopE, ← hloopS]
  ihave Hbi0 : ⟨b_i, 0⟩ ↦cell .lit (.int ((0 : Nat) : Int)) $$ [Hbi]
  · iexact Hbi
  ihave Hsl₁_0 : ⟨bi, head * τ.sizeof + 0 * τ.sizeof⟩ ↦slice cells₁ $$ [Hsl₁]
  · rw [Nat.zero_mul, Nat.add_zero]; iexact Hsl₁
  ihave Hdst₁_0 : ⟨bi_new, 0 + 0 * τ.sizeof⟩ ↦slice
      List.replicate ((cap - head) * τ.sizeof) .bot $$ [Hdst₁]
  · rw [Nat.zero_mul, Nat.add_zero]; iexact Hdst₁
  iapply (twp_deque_copy_loop hcond hi hcnt hoff hsb hsp hdb hdp
      (cap - head) 0 (cap - head) cells₁ (by omega) hl₁
      c_cond (.lit (.int ((head * τ.sizeof : Nat) : Int))) c_sp c_dp)
    $$ Hbcond Hbi0 Hbcnt Hboff Hbsb Hbsp Hbdb Hbdp Hsl₁_0 Hdst₁_0
  iintro %c_off1 %c_sp1 %c_dp1 Hbcond Hbi Hbcnt Hboff Hbsb Hbsp Hbdb Hbdp Hsl₁_0 Hdst₁_0
  irevert Hsl₁_0 Hdst₁_0; rw [Nat.zero_mul, Nat.add_zero]; iintro Hsl₁ Hdst₁
  iapply HΦ $$ %c_off1 %c_sp1 %c_dp1
    Hbbuf Hbcap Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₁ Hdst₁

private theorem twp_dequeGrowCopy2 {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {calleeEnv : PL.Iris.VarEnv}
    {b_buf b_head b_cond b_newBuf b_n1 b_srcBase b_dstBase b_cnt b_i
     b_off b_srcPtr b_dstPtr : PL.BlockId}
    {bi bi_new : PL.BlockId} {n₁ head : Nat} {cells₂ : PL.PLVal}
    (hl₂ : cells₂.length = head * τ.sizeof)
    {c_cond c_sb c_db c_cnt c_i c_off c_sp c_dp : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hbuf : calleeEnv "buf" = some b_buf) (hhead : calleeEnv "head" = some b_head)
    (hcond : calleeEnv "cond" = some b_cond) (hnbuf : calleeEnv "new_buf" = some b_newBuf)
    (hn1 : calleeEnv "n1" = some b_n1) (hsb : calleeEnv "src_base" = some b_srcBase)
    (hdb : calleeEnv "dst_base" = some b_dstBase) (hcnt : calleeEnv "cnt" = some b_cnt)
    (hi : calleeEnv "i" = some b_i) (hoff : calleeEnv "off" = some b_off)
    (hsp : calleeEnv "src_ptr" = some b_srcPtr) (hdp : calleeEnv "dst_ptr" = some b_dstPtr) :
    ⊢@{IProp GF}
      (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
      (⟨b_n1, 0⟩ ↦cell .lit (.int (n₁ : Int))) -∗
      (⟨b_srcBase, 0⟩ ↦cell c_sb) -∗ (⟨b_dstBase, 0⟩ ↦cell c_db) -∗
      (⟨b_cnt, 0⟩ ↦cell c_cnt) -∗ (⟨b_i, 0⟩ ↦cell c_i) -∗
      (⟨b_off, 0⟩ ↦cell c_off) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_sp) -∗
      (⟨b_dstPtr, 0⟩ ↦cell c_dp) -∗
      (⟨bi, 0⟩ ↦slice cells₂) -∗
      (⟨bi_new, n₁ * τ.sizeof⟩ ↦slice List.replicate (head * τ.sizeof) .bot) -∗
      (∀ c_off2 c_sp2 c_dp2,
        (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_n1, 0⟩ ↦cell .lit (.int (n₁ : Int))) -∗
        (⟨b_srcBase, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
        (⟨b_dstBase, 0⟩ ↦cell .ptr ⟨bi_new, n₁ * τ.sizeof⟩) -∗
        (⟨b_cnt, 0⟩ ↦cell .lit (.int (head : Int))) -∗
        (⟨b_i, 0⟩ ↦cell .lit (.int (head : Int))) -∗
        (⟨b_off, 0⟩ ↦cell c_off2) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_sp2) -∗
        (⟨b_dstPtr, 0⟩ ↦cell c_dp2) -∗
        (⟨bi, 0⟩ ↦slice cells₂) -∗
        (⟨bi_new, n₁ * τ.sizeof⟩ ↦slice cells₂) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequeGrowCopy2PL τ)) @ st ; E [{ Φ }] := by
  iintro Hbbuf Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₂ Hdst₂ HΦ
  unfold dequeGrowCopy2PL
  generalize hloopS : dequeCopyLoopStmt τ = loopStmt
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  generalize hloopE : PL.Iris.toRuntimeStmt calleeEnv loopStmt = loopExpr
  rw [hbuf, hhead, hnbuf, hn1, hsb, hdb, hcnt, hi, hoff]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (n₁ : Int) * (τ.sizeof : Int) = ((n₁ * τ.sizeof : Nat) : Int) by
      exact (Int.natCast_mul n₁ τ.sizeof).symm]
  dsimp only [PL.PLVal.int]
  pl_steps
  simp only [Int.toNat_natCast]
  try rw [show (⟨bi_new, 0⟩ : PL.Addr).shift (n₁ * τ.sizeof) =
      ⟨bi_new, n₁ * τ.sizeof⟩ by simp [PL.Addr.shift]]
  pl_steps
  rw [← hloopE, ← hloopS]
  ihave Hbi0 : ⟨b_i, 0⟩ ↦cell .lit (.int ((0 : Nat) : Int)) $$ [Hbi]
  · iexact Hbi
  ihave Hsl₂_0 : ⟨bi, 0 + 0 * τ.sizeof⟩ ↦slice cells₂ $$ [Hsl₂]
  · rw [Nat.zero_mul, Nat.add_zero]; iexact Hsl₂
  ihave Hdst₂_0 : ⟨bi_new, n₁ * τ.sizeof + 0 * τ.sizeof⟩ ↦slice
      List.replicate (head * τ.sizeof) .bot $$ [Hdst₂]
  · rw [Nat.zero_mul, Nat.add_zero]; iexact Hdst₂
  iapply (twp_deque_copy_loop hcond hi hcnt hoff hsb hsp hdb hdp
      head 0 head cells₂ (by omega) hl₂
      c_cond (.lit (.int ((n₁ * τ.sizeof : Nat) : Int))) c_sp c_dp)
    $$ Hbcond Hbi0 Hbcnt Hboff Hbsb Hbsp Hbdb Hbdp Hsl₂_0 Hdst₂_0
  iintro %c_off2 %c_sp2 %c_dp2 Hbcond Hbi Hbcnt Hboff Hbsb Hbsp Hbdb Hbdp Hsl₂_0 Hdst₂_0
  irevert Hsl₂_0 Hdst₂_0; rw [Nat.zero_mul, Nat.add_zero]; iintro Hsl₂ Hdst₂
  iapply HΦ $$ %c_off2 %c_sp2 %c_dp2
    Hbbuf Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₂ Hdst₂

private theorem twp_dequeGrowFinish {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_buf b_cap b_head b_newCap b_newBuf : PL.BlockId}
    {bi bi_new : PL.BlockId} {a : PL.Addr} {old_sz : Nat} {old_cells : PL.PLVal}
    (hold_len : old_cells.length = old_sz)
    {c_cap c_head c_nc c₀ c₁ c₂ : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hbuf : calleeEnv "buf" = some b_buf)
    (hcap : calleeEnv "cap" = some b_cap) (hhead : calleeEnv "head" = some b_head)
    (hnC : calleeEnv "new_cap" = some b_newCap) (hnbuf : calleeEnv "new_buf" = some b_newBuf) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
      (⟨b_cap, 0⟩ ↦cell c_cap) -∗ (⟨b_head, 0⟩ ↦cell c_head) -∗
      (⟨b_newCap, 0⟩ ↦cell c_nc) -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
      (a ↦cell c₀) -∗ (a.shift 1 ↦cell c₁) -∗ (a.shift 2 ↦cell c₂) -∗
      (bi ↦sz old_sz) -∗ (⟨bi, 0⟩ ↦slice old_cells) -∗
      ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_cap, 0⟩ ↦cell c_nc) -∗ (⟨b_head, 0⟩ ↦cell .lit (.int 0)) -∗
        (⟨b_newCap, 0⟩ ↦cell c_nc) -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (a ↦cell .ptr ⟨bi_new, 0⟩) -∗ (a.shift 1 ↦cell c_nc) -∗
        (a.shift 2 ↦cell .lit (.int 0)) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv dequeGrowFinishPL) @ st ; E [{ Φ }] := by
  iintro Hbv Hbbuf Hbcap Hbhead HbnC Hbnb Ha0 Ha1 Ha2 Hbi_sz Hbi_sl HΦ
  dsimp only [dequeGrowFinishPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hhead, hnC, hnbuf]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  iapply HΦ $$ Hbv Hbbuf Hbcap Hbhead HbnC Hbnb Ha0 Ha1 Ha2

private theorem twp_dequeGrowBranch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF} {γt : LLBC.ThreadId}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_buf b_cap b_head b_cond b_newCap b_allocSz b_newBuf b_n1
     b_srcBase b_dstBase b_cnt b_i b_off b_srcPtr b_dstPtr : PL.BlockId}
    {a : PL.Addr} {bi cap head : Nat} {xs : List (VecLib.tyModel τ).LeanTy}
    (hfull : xs.length = cap)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hbuf : calleeEnv "buf" = some b_buf)
    (hcap : calleeEnv "cap" = some b_cap) (hhead : calleeEnv "head" = some b_head)
    (hcond : calleeEnv "cond" = some b_cond) (hnC : calleeEnv "new_cap" = some b_newCap)
    (hasz : calleeEnv "alloc_sz" = some b_allocSz) (hnbuf : calleeEnv "new_buf" = some b_newBuf)
    (hn1 : calleeEnv "n1" = some b_n1) (hsb : calleeEnv "src_base" = some b_srcBase)
    (hdb : calleeEnv "dst_base" = some b_dstBase) (hcnt : calleeEnv "cnt" = some b_cnt)
    (hi : calleeEnv "i" = some b_i) (hoff : calleeEnv "off" = some b_off)
    (hsp : calleeEnv "src_ptr" = some b_srcPtr) (hdp : calleeEnv "dst_ptr" = some b_dstPtr) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
      (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗
      dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
        b_cnt b_i b_off b_srcPtr b_dstPtr -∗
      (a ↦cell .ptr ⟨bi, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int (cap : Int))) -∗
      (a.shift 2 ↦cell .lit (.int (head : Int))) -∗
      dequeHeapOwn τ I_T γt xs [bi, cap, head] -∗
      (∀ (bi_new : Nat) (_hbounds' : 1 ≤ 2 * cap ∧ xs.length < 2 * cap),
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_cap, 0⟩ ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (⟨b_head, 0⟩ ↦cell .lit (.int ((0 : Nat) : Int))) -∗
        dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
          b_cnt b_i b_off b_srcPtr b_dstPtr -∗
        (a ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (a.shift 1 ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (a.shift 2 ↦cell .lit (.int ((0 : Nat) : Int))) -∗
        dequeHeapOwn τ I_T γt xs [bi_new, 2 * cap, 0] -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequeGrowBranchPL τ)) @ st ; E [{ Φ }] := by
  iintro Hbv Hbbuf Hbcap Hbhead Hscratch Ha0 Ha1 Ha2 Hheap HΦ
  icases dequeScratchCells_elim $$ Hscratch with
    ⟨⟨%c_cond, Hbcond⟩, ⟨%c_nc, HbnC⟩, ⟨%c_asz, Hbasz⟩, ⟨%c_nb, Hbnb⟩,
     ⟨%c_n1, Hbn1⟩, ⟨%c_sb, Hbsb⟩, ⟨%c_db, Hbdb⟩, ⟨%c_cnt, Hbcnt⟩,
     ⟨%c_i, Hbi⟩, ⟨%c_off, Hboff⟩, ⟨%c_sp, Hbsp⟩, ⟨%c_dp, Hbdp⟩⟩
  icases (dequeHeapOwn_full_extract τ I_T γt hfull) $$ Hheap
    with ⟨%hbounds, Hbi_sz, %cells₁, %cells₂, %hlens, Hsl₂, Hsl₁, Hrel⟩
  rcases hbounds with ⟨hcap_pos, hhead_lt⟩
  rcases hlens with ⟨hl₁, hl₂⟩
  rw [show PL.Iris.toRuntimeStmt calleeEnv (dequeGrowBranchPL τ) =
      .seq (PL.Iris.toRuntimeStmt calleeEnv (dequeGrowAllocPL τ))
        (.seq (PL.Iris.toRuntimeStmt calleeEnv (dequeGrowCopy1PL τ))
          (.seq (PL.Iris.toRuntimeStmt calleeEnv (dequeGrowCopy2PL τ))
            (PL.Iris.toRuntimeStmt calleeEnv dequeGrowFinishPL))) from rfl]
  iapply PL.Iris.twp_seq
  iapply (twp_dequeGrowAlloc hcap hnC hasz hnbuf) $$ Hbcap HbnC Hbasz Hbnb
  iintro %bi_new Hbcap HbnC Hbasz Hbnb Hnew_sz Hnew_sl
  have hcap_split : 2 * cap * τ.sizeof =
      (cap - head) * τ.sizeof + (head * τ.sizeof + cap * τ.sizeof) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact congrArg (· * τ.sizeof) (by omega)
  have hrep_eq : List.replicate (2 * cap * τ.sizeof) PL.Cell.bot =
      List.replicate ((cap - head) * τ.sizeof) .bot ++
        (List.replicate (head * τ.sizeof) .bot ++
          List.replicate (cap * τ.sizeof) .bot) := by
    rw [hcap_split, deque_replicate_add, deque_replicate_add]
  irevert Hnew_sl; rw [hrep_eq]; iintro Hnew_sl
  icases (PL.Iris.pointsToSlice_append ⟨bi_new, 0⟩ (.own 1)
    (List.replicate ((cap - head) * τ.sizeof) .bot)
    (List.replicate (head * τ.sizeof) .bot ++
      List.replicate (cap * τ.sizeof) .bot)).mp $$ Hnew_sl
    with ⟨Hdst₁, Hnew_rest⟩
  irevert Hnew_rest
  rw [List.length_replicate,
      show (⟨bi_new, 0⟩ : PL.Addr).shift ((cap - head) * τ.sizeof) =
        ⟨bi_new, (cap - head) * τ.sizeof⟩ by simp [PL.Addr.shift]]
  iintro Hnew_rest
  icases (PL.Iris.pointsToSlice_append ⟨bi_new, (cap - head) * τ.sizeof⟩ (.own 1)
    (List.replicate (head * τ.sizeof) .bot)
    (List.replicate (cap * τ.sizeof) .bot)).mp $$ Hnew_rest
    with ⟨Hdst₂, Hnew_spare⟩
  irevert Hnew_spare
  rw [List.length_replicate,
      show (⟨bi_new, (cap - head) * τ.sizeof⟩ : PL.Addr).shift (head * τ.sizeof) =
        ⟨bi_new, cap * τ.sizeof⟩ by
        simp only [PL.Addr.shift]
        congr 1
        rw [← Nat.add_mul]
        exact congrArg (· * τ.sizeof) (by omega)]
  iintro Hnew_spare
  iapply PL.Iris.twp_seq
  iapply (twp_dequeGrowCopy1 hhead_lt hl₁ hbuf hcap hhead hcond hnbuf hn1 hsb hdb
      hcnt hi hoff hsp hdp)
    $$ Hbbuf Hbcap Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₁ Hdst₁
  iintro %c_off1 %c_sp1 %c_dp1
    Hbbuf Hbcap Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₁ Hdst₁
  iapply PL.Iris.twp_seq
  iapply (twp_dequeGrowCopy2 hl₂ hbuf hhead hcond hnbuf hn1 hsb hdb hcnt hi hoff hsp hdp)
    $$ Hbbuf Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₂ Hdst₂
  iintro %c_off2 %c_sp2 %c_dp2
    Hbbuf Hbhead Hbcond Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp Hsl₂ Hdst₂
  ihave Hold_full : ⟨bi, 0⟩ ↦slice (cells₂ ++ cells₁) $$ [Hsl₂ Hsl₁]
  · iapply (deque_slice_join (by rw [Nat.zero_add, hl₂])) $$ Hsl₂ Hsl₁
  have hold_len : (cells₂ ++ cells₁).length = cap * τ.sizeof := by
    rw [List.length_append, hl₂, hl₁, ← Nat.add_mul]
    exact congrArg (· * τ.sizeof) (by omega)
  iapply (twp_dequeGrowFinish hold_len hv hbuf hcap hhead hnC hnbuf)
    $$ Hbv Hbbuf Hbcap Hbhead HbnC Hbnb Ha0 Ha1 Ha2 Hbi_sz Hold_full
  iintro Hbv Hbbuf Hbcap Hbhead HbnC Hbnb Ha0 Ha1 Ha2
  ihave Hel_new : VecLib.vecElemsOwnAt τ I_T γt bi_new 0 xs $$ [Hrel Hdst₁ Hdst₂]
  · iapply Hrel $$ %bi_new Hdst₁ Hdst₂
  ihave Hheap_new : dequeHeapOwn τ I_T γt xs [bi_new, 2 * cap, 0]
      $$ [Hnew_sz Hel_new Hnew_spare]
  · dsimp only [dequeHeapOwn]
    have hw_new : 0 + xs.length ≤ 2 * cap := by omega
    rw [ite_eq_left hw_new]
    isplitl []; · ipureintro; exact ⟨by omega, by omega, by omega⟩
    iframe Hnew_sz
    simp only [Nat.zero_mul, Nat.zero_add]
    isplitl []
    · iexists []; isplitl []; · ipureintro; rfl
      rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
    iframe Hel_new
    iexists (List.replicate (cap * τ.sizeof) PL.Cell.bot)
    rw [hfull]
    iframe Hnew_spare
    ipureintro
    rw [List.length_replicate, show 2 * cap - cap = cap by omega]
  ihave Hscratch' : dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
      b_cnt b_i b_off b_srcPtr b_dstPtr
      $$ [Hbcond HbnC Hbasz Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp]
  · iapply dequeScratchCells_intro
      $$ Hbcond HbnC Hbasz Hbnb Hbn1 Hbsb Hbdb Hbcnt Hbi Hboff Hbsp Hbdp
  have hb' : 1 ≤ 2 * cap ∧ xs.length < 2 * cap := ⟨by omega, by omega⟩
  iapply HΦ $$ %bi_new %hb' Hbv Hbbuf Hbcap Hbhead Hscratch' Ha0 Ha1 Ha2 Hheap_new

theorem twp_dequeEnsureSpare {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF} {γt : LLBC.ThreadId}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_buf b_cap b_head b_len b_cond b_newCap b_allocSz b_newBuf b_n1
     b_srcBase b_dstBase b_cnt b_i b_off b_srcPtr b_dstPtr : PL.BlockId}
    {a : PL.Addr} {xs : List (VecLib.tyModel τ).LeanTy} {ptrs : List Nat}
    (hsp_in : dequeStackProp xs ptrs)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hbuf : calleeEnv "buf" = some b_buf)
    (hcap : calleeEnv "cap" = some b_cap) (hhead : calleeEnv "head" = some b_head)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnC : calleeEnv "new_cap" = some b_newCap) (hasz : calleeEnv "alloc_sz" = some b_allocSz)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hn1 : calleeEnv "n1" = some b_n1)
    (hsb : calleeEnv "src_base" = some b_srcBase) (hdb : calleeEnv "dst_base" = some b_dstBase)
    (hcnt : calleeEnv "cnt" = some b_cnt) (hi : calleeEnv "i" = some b_i)
    (hoff : calleeEnv "off" = some b_off) (hsp : calleeEnv "src_ptr" = some b_srcPtr)
    (hdp : calleeEnv "dst_ptr" = some b_dstPtr) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .bot) -∗
      (⟨b_cap, 0⟩ ↦cell .bot) -∗ (⟨b_head, 0⟩ ↦cell .bot) -∗
      (⟨b_len, 0⟩ ↦cell .bot) -∗
      dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
        b_cnt b_i b_off b_srcPtr b_dstPtr -∗
      (a ↦slice dequeStackCells ptrs xs.length) -∗
      dequeHeapOwn τ I_T γt xs ptrs -∗
      (∀ (bi' cap' head' : Nat) (_hb : 1 ≤ cap' ∧ head' < cap' ∧ xs.length < cap'),
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi', 0⟩) -∗
        (⟨b_cap, 0⟩ ↦cell .lit (.int (cap' : Int))) -∗
        (⟨b_head, 0⟩ ↦cell .lit (.int (head' : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (xs.length : Int))) -∗
        dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
          b_cnt b_i b_off b_srcPtr b_dstPtr -∗
        (a ↦slice dequeStackCells [bi', cap', head'] xs.length) -∗
        dequeHeapOwn τ I_T γt xs [bi', cap', head'] -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequeEnsureSparePL τ)) @ st ; E [{ Φ }] := by
  iintro Hbv Hbbuf Hbcap Hbhead Hblen Hscratch Ha_sl Hheap HΦ
  unfold dequeEnsureSparePL
  generalize hgrowS : dequeGrowBranchPL τ = growStmt
  generalize halloc1S : dequeAllocOneBranchPL τ = alloc1Stmt
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  generalize hgrowE : PL.Iris.toRuntimeStmt calleeEnv growStmt = growExpr
  generalize halloc1E : PL.Iris.toRuntimeStmt calleeEnv alloc1Stmt = alloc1Expr
  rw [hv, hbuf, hcap, hhead, hlen, hcond]; dsimp only
  icases dequeScratchCells_elim $$ Hscratch with
    ⟨⟨%c_cond, Hbcond⟩, H2, H3, ⟨%c_nb, Hbnb⟩, H5, H6, H7, H8, H9, H10, H11, H12⟩
  ihave Hrest10 :
      (∃ c, ⟨b_newCap, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_allocSz, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_n1, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_srcBase, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_dstBase, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_cnt, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_i, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_off, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_srcPtr, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_dstPtr, 0⟩ ↦cell c)
      $$ [H2 H3 H5 H6 H7 H8 H9 H10 H11 H12]
  · iframe H2 H3 H5 H6 H7 H8 H9 H10 H11 H12
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · dsimp only [dequeStackProp] at hsp_in
    subst hsp_in
    dsimp only [dequeStackCells, dequeStackCell0, dequeStackCell1, dequeStackCell2, List.length]
    icases (pointsToSlice_quad_elim a (.own 1) (.lit (.int 0)) (.lit (.int 0))
      (.lit (.int 0)) (.lit (.int 0))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2, Ha3⟩
    pl_steps
    try rw [PL.Addr.shift_zero]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    simp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    rw [← halloc1E, ← halloc1S]
    iapply (twp_dequeAllocOneBranch hv hbuf hcap hhead hnbuf)
      $$ Hbv Hbbuf Hbcap Hbhead Hbnb Ha0 Ha1 Ha2
    iintro %bi_new Hbv Hbbuf Hbcap Hbhead Hbnb Ha0 Ha1 Ha2 Hbi_sz Hbi_sl
    ihave Ha_new : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int 1), .lit (.int 0), .lit (.int 0)]
        $$ [Ha0 Ha1 Ha2 Ha3]
    · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    ihave Hheap_new : dequeHeapOwn τ I_T γt [] [bi_new, 1, 0] $$ [Hbi_sz Hbi_sl]
    · dsimp only [dequeHeapOwn, List.length]
      simp only [Nat.zero_add, Nat.zero_le, ↓reduceIte, Nat.zero_mul, Nat.sub_zero, Nat.one_mul]
      isplitl []; · ipureintro; exact ⟨by omega, by omega, trivial⟩
      iframe Hbi_sz
      isplitl []
      · iexists []; isplitl []; · ipureintro; rfl
        rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
      isplitl []
      · dsimp only [VecLib.vecElemsOwnAt]; ipureintro; trivial
      · iexists (List.replicate τ.sizeof PL.Cell.bot)
        iframe Hbi_sl; ipureintro; exact List.length_replicate
    ihave Hscratch' : dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
        b_cnt b_i b_off b_srcPtr b_dstPtr $$ [Hbcond Hbnb Hrest10]
    · icases Hrest10 with ⟨H2, H3, H5, H6, H7, H8, H9, H10, H11, H12⟩
      unfold dequeScratchCells
      isplitl [Hbcond]; · iexists _; iexact Hbcond
      iframe H2 H3
      isplitl [Hbnb]; · iexists _; iexact Hbnb
      iframe H5 H6 H7 H8 H9 H10 H11 H12
    have hb : 1 ≤ 1 ∧ 0 < 1 ∧ ([] : List (VecLib.tyModel τ).LeanTy).length < 1 :=
      ⟨by omega, by omega, by simp⟩
    iapply HΦ $$ %bi_new %1 %0 %hb Hbv Hbbuf Hbcap Hbhead Hblen Hscratch' Ha_new Hheap_new
  · cases hsp_in
  · cases hsp_in
  · rcases hsp_in with ⟨hcap_pos, hhead_lt, hlen_le⟩
    dsimp only [dequeStackCells, dequeStackCell0, dequeStackCell1, dequeStackCell2]
    icases (pointsToSlice_quad_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
      (.lit (.int (head : Int))) (.lit (.int (xs.length : Int)))) $$ Ha_sl
      with ⟨Ha0, Ha1, Ha2, Ha3⟩
    pl_steps
    try rw [PL.Addr.shift_zero]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    by_cases hfull : xs.length = cap
    · have heq_int : (xs.length : Int) = (cap : Int) := by omega
      simp only [heq_int, PL.PLVal.int, ↓reduceIte]
      pl_steps
      rw [← hgrowE, ← hgrowS]
      ihave Hscratch : dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
          b_cnt b_i b_off b_srcPtr b_dstPtr $$ [Hbcond Hbnb Hrest10]
      · icases Hrest10 with ⟨H2, H3, H5, H6, H7, H8, H9, H10, H11, H12⟩
        unfold dequeScratchCells
        isplitl [Hbcond]; · iexists _; iexact Hbcond
        iframe H2 H3
        isplitl [Hbnb]; · iexists _; iexact Hbnb
        iframe H5 H6 H7 H8 H9 H10 H11 H12
      iapply (twp_dequeGrowBranch hfull hv hbuf hcap hhead hcond hnC hasz hnbuf
          hn1 hsb hdb hcnt hi hoff hsp hdp)
        $$ Hbv Hbbuf Hbcap Hbhead Hscratch Ha0 Ha1 Ha2 Hheap
      iintro %bi_new %hbounds' Hbv Hbbuf Hbcap Hbhead Hscratch' Ha0 Ha1 Ha2 Hheap_new
      ihave Ha_new : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int ((2 * cap : Nat) : Int)),
          .lit (.int 0), .lit (.int (cap : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
      · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
      have hb : 1 ≤ 2 * cap ∧ 0 < 2 * cap ∧ xs.length < 2 * cap :=
        ⟨hbounds'.1, by omega, hbounds'.2⟩
      iapply HΦ $$ %bi_new %(2 * cap) %0 %hb Hbv Hbbuf Hbcap Hbhead Hblen Hscratch' Ha_new Hheap_new
    · have hne_int : (xs.length : Int) ≠ (cap : Int) := by omega
      simp only [hne_int, PL.PLVal.int, ↓reduceIte]
      pl_steps
      ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)),
          .lit (.int (head : Int)), .lit (.int (xs.length : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
      · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
      ihave Hscratch' : dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
          b_cnt b_i b_off b_srcPtr b_dstPtr $$ [Hbcond Hbnb Hrest10]
      · icases Hrest10 with ⟨H2, H3, H5, H6, H7, H8, H9, H10, H11, H12⟩
        unfold dequeScratchCells
        isplitl [Hbcond]; · iexists _; iexact Hbcond
        iframe H2 H3
        isplitl [Hbnb]; · iexists _; iexact Hbnb
        iframe H5 H6 H7 H8 H9 H10 H11 H12
      have hb : 1 ≤ cap ∧ head < cap ∧ xs.length < cap := ⟨hcap_pos, hhead_lt, by omega⟩
      iapply HΦ $$ %bi %cap %head %hb Hbv Hbbuf Hbcap Hbhead Hblen Hscratch' Ha_new Hheap
  · cases hsp_in

theorem twp_dequePushBackTail {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_head b_len b_cond b_off b_sum b_slot b_elemPtr b_newLen
     retBlock bi : PL.BlockId}
    {a : PL.Addr} {cap head len_xs : Nat} {vs_x slot_vs : PL.PLVal}
    (hlen_x : vs_x.length = τ.sizeof) (hlen_slot : slot_vs.length = τ.sizeof)
    {c_cond c_off c_sum c_slot c_ep c_nl : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hhead : calleeEnv "head" = some b_head) (hlen : calleeEnv "len" = some b_len)
    (hcond : calleeEnv "cond" = some b_cond) (hoff : calleeEnv "off" = some b_off)
    (hsum : calleeEnv "sum" = some b_sum) (hslot : calleeEnv "slot" = some b_slot)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
      (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗ (⟨b_off, 0⟩ ↦cell c_off) -∗
      (⟨b_sum, 0⟩ ↦cell c_sum) -∗ (⟨b_slot, 0⟩ ↦cell c_slot) -∗
      (⟨b_elemPtr, 0⟩ ↦cell c_ep) -∗ (⟨b_newLen, 0⟩ ↦cell c_nl) -∗
      (⟨retBlock, 0⟩ ↦cell .bot) -∗
      (a ↦slice dequeStackCells [bi, cap, head] len_xs) -∗
      (⟨bi, dequePushBackSlot cap head len_xs * τ.sizeof⟩ ↦slice slot_vs) -∗
      (∀ c_cond' c_off' c_sum' c_slot' c_ep' c_nl',
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
        (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
        (⟨b_cond, 0⟩ ↦cell c_cond') -∗ (⟨b_off, 0⟩ ↦cell c_off') -∗
        (⟨b_sum, 0⟩ ↦cell c_sum') -∗ (⟨b_slot, 0⟩ ↦cell c_slot') -∗
        (⟨b_elemPtr, 0⟩ ↦cell c_ep') -∗ (⟨b_newLen, 0⟩ ↦cell c_nl') -∗
        (⟨retBlock, 0⟩ ↦cell .lit .unit) -∗
        (a ↦slice dequeStackCells [bi, cap, head] (len_xs + 1)) -∗
        (⟨bi, dequePushBackSlot cap head len_xs * τ.sizeof⟩ ↦slice vs_x) -∗
        Φ (.eff .ret)) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequePushBackTailPL τ)) @ st ; E [{ Φ }] := by
  have hpos := τ.sizeof_pos
  have hne_x : vs_x ≠ [] := by intro h; subst h; simp at hlen_x; omega
  have hne_slot : slot_vs ≠ [] := by intro h; subst h; simp at hlen_slot; omega
  iintro Hbv Hbx Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbsum Hbslot Hbep Hbnl Hret Ha_sl Hslot HΦ
  dsimp only [dequeStackCells, dequeStackCell0, dequeStackCell1, dequeStackCell2]
  icases (pointsToSlice_quad_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (head : Int))) (.lit (.int (len_xs : Int)))) $$ Ha_sl
    with ⟨Ha0, Ha1, Ha2, Ha3⟩
  dsimp only [dequePushBackTailPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hx, hbuf, hcap, hhead, hlen, hcond, hoff, hsum, hslot, helem, hnl, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (head : Int) + (len_xs : Int) = ((head + len_xs : Nat) : Int) by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  by_cases hle : cap ≤ head + len_xs
  · have hle_int : (cap : Int) ≤ ((head + len_xs : Nat) : Int) := by omega
    have hslot_eq : dequePushBackSlot cap head len_xs = head + len_xs - cap := by
      simp [dequePushBackSlot, hle]
    rw [hslot_eq]
    simp only [hle_int, PL.PLVal.int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((head + len_xs : Nat) : Int) - (cap : Int) =
        ((head + len_xs - cap : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((head + len_xs - cap : Nat) : Int) * (τ.sizeof : Int) =
        (((head + len_xs - cap) * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul (head + len_xs - cap) τ.sizeof).symm]
    dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi, 0⟩ : PL.Addr).shift ((head + len_xs - cap) * τ.sizeof) =
        ⟨bi, (head + len_xs - cap) * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (len_xs : Int) + 1 = ((len_xs + 1 : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (head : Int)),
        .lit (.int ((len_xs + 1 : Nat) : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ %(.lit (.int 1)) %(.lit (.int (((head + len_xs - cap) * τ.sizeof : Nat) : Int)))
      %(.lit (.int ((head + len_xs : Nat) : Int)))
      %(.lit (.int ((head + len_xs - cap : Nat) : Int)))
      %(.ptr ⟨bi, (head + len_xs - cap) * τ.sizeof⟩)
      %(.lit (.int ((len_xs + 1 : Nat) : Int)))
      Hbv Hbx Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbsum Hbslot Hbep Hbnl Hret Ha_new Hslot
  · have hnle_int : ¬((cap : Int) ≤ ((head + len_xs : Nat) : Int)) := by omega
    have hslot_eq : dequePushBackSlot cap head len_xs = head + len_xs := by
      simp [dequePushBackSlot, hle]
    rw [hslot_eq]
    simp only [hnle_int, PL.PLVal.int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((head + len_xs : Nat) : Int) * (τ.sizeof : Int) =
        (((head + len_xs) * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul (head + len_xs) τ.sizeof).symm]
    dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi, 0⟩ : PL.Addr).shift ((head + len_xs) * τ.sizeof) =
        ⟨bi, (head + len_xs) * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (len_xs : Int) + 1 = ((len_xs + 1 : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (head : Int)),
        .lit (.int ((len_xs + 1 : Nat) : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ %(.lit (.int 0)) %(.lit (.int (((head + len_xs) * τ.sizeof : Nat) : Int)))
      %(.lit (.int ((head + len_xs : Nat) : Int)))
      %(.lit (.int ((head + len_xs : Nat) : Int)))
      %(.ptr ⟨bi, (head + len_xs) * τ.sizeof⟩)
      %(.lit (.int ((len_xs + 1 : Nat) : Int)))
      Hbv Hbx Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbsum Hbslot Hbep Hbnl Hret Ha_new Hslot

theorem twp_dequePushFrontTail {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_head b_len b_cond b_off b_newHead b_elemPtr b_newLen
     retBlock bi : PL.BlockId}
    {a : PL.Addr} {cap head len_xs : Nat} {vs_x slot_vs : PL.PLVal}
    (hcap_pos : 1 ≤ cap) (hlen_x : vs_x.length = τ.sizeof) (hlen_slot : slot_vs.length = τ.sizeof)
    {c_cond c_off c_nh c_ep c_nl : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hhead : calleeEnv "head" = some b_head) (hlen : calleeEnv "len" = some b_len)
    (hcond : calleeEnv "cond" = some b_cond) (hoff : calleeEnv "off" = some b_off)
    (hnh : calleeEnv "new_head" = some b_newHead)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
      (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗ (⟨b_off, 0⟩ ↦cell c_off) -∗
      (⟨b_newHead, 0⟩ ↦cell c_nh) -∗ (⟨b_elemPtr, 0⟩ ↦cell c_ep) -∗
      (⟨b_newLen, 0⟩ ↦cell c_nl) -∗ (⟨retBlock, 0⟩ ↦cell .bot) -∗
      (a ↦slice dequeStackCells [bi, cap, head] len_xs) -∗
      (⟨bi, dequePushFrontHead cap head * τ.sizeof⟩ ↦slice slot_vs) -∗
      (∀ c_cond' c_off' c_nh' c_ep' c_nl',
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
        (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_head, 0⟩ ↦cell .lit (.int (head : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
        (⟨b_cond, 0⟩ ↦cell c_cond') -∗ (⟨b_off, 0⟩ ↦cell c_off') -∗
        (⟨b_newHead, 0⟩ ↦cell c_nh') -∗ (⟨b_elemPtr, 0⟩ ↦cell c_ep') -∗
        (⟨b_newLen, 0⟩ ↦cell c_nl') -∗ (⟨retBlock, 0⟩ ↦cell .lit .unit) -∗
        (a ↦slice dequeStackCells [bi, cap, dequePushFrontHead cap head] (len_xs + 1)) -∗
        (⟨bi, dequePushFrontHead cap head * τ.sizeof⟩ ↦slice vs_x) -∗
        Φ (.eff .ret)) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequePushFrontTailPL τ)) @ st ; E [{ Φ }] := by
  have hpos := τ.sizeof_pos
  have hne_x : vs_x ≠ [] := by intro h; subst h; simp at hlen_x; omega
  have hne_slot : slot_vs ≠ [] := by intro h; subst h; simp at hlen_slot; omega
  iintro Hbv Hbx Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbnh Hbep Hbnl Hret Ha_sl Hslot HΦ
  dsimp only [dequeStackCells, dequeStackCell0, dequeStackCell1, dequeStackCell2]
  icases (pointsToSlice_quad_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (head : Int))) (.lit (.int (len_xs : Int)))) $$ Ha_sl
    with ⟨Ha0, Ha1, Ha2, Ha3⟩
  dsimp only [dequePushFrontTailPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hx, hbuf, hcap, hhead, hlen, hcond, hoff, hnh, helem, hnl, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  by_cases h0 : head = 0
  · have h0_int : (head : Int) = 0 := by omega
    have hnh_eq : dequePushFrontHead cap head = cap - 1 := by simp [dequePushFrontHead, h0]
    rw [hnh_eq]
    simp only [h0_int, PL.PLVal.int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (cap : Int) - 1 = ((cap - 1 : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((cap - 1 : Nat) : Int) * (τ.sizeof : Int) =
        (((cap - 1) * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul (cap - 1) τ.sizeof).symm]
    dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi, 0⟩ : PL.Addr).shift ((cap - 1) * τ.sizeof) =
        ⟨bi, (cap - 1) * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (len_xs : Int) + 1 = ((len_xs + 1 : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)),
        .lit (.int ((cap - 1 : Nat) : Int)),
        .lit (.int ((len_xs + 1 : Nat) : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ %(.lit (.int 1)) %(.lit (.int (((cap - 1) * τ.sizeof : Nat) : Int)))
      %(.lit (.int ((cap - 1 : Nat) : Int)))
      %(.ptr ⟨bi, (cap - 1) * τ.sizeof⟩)
      %(.lit (.int ((len_xs + 1 : Nat) : Int)))
      Hbv Hbx Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbnh Hbep Hbnl Hret Ha_new Hslot
  · have hn0_int : (head : Int) ≠ 0 := by omega
    have hnh_eq : dequePushFrontHead cap head = head - 1 := by simp [dequePushFrontHead, h0]
    rw [hnh_eq]
    simp only [hn0_int, PL.PLVal.int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (head : Int) - 1 = ((head - 1 : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((head - 1 : Nat) : Int) * (τ.sizeof : Int) =
        (((head - 1) * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul (head - 1) τ.sizeof).symm]
    dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi, 0⟩ : PL.Addr).shift ((head - 1) * τ.sizeof) =
        ⟨bi, (head - 1) * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (len_xs : Int) + 1 = ((len_xs + 1 : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)),
        .lit (.int ((head - 1 : Nat) : Int)),
        .lit (.int ((len_xs + 1 : Nat) : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ %(.lit (.int 0)) %(.lit (.int (((head - 1) * τ.sizeof : Nat) : Int)))
      %(.lit (.int ((head - 1 : Nat) : Int)))
      %(.ptr ⟨bi, (head - 1) * τ.sizeof⟩)
      %(.lit (.int ((len_xs + 1 : Nat) : Int)))
      Hbv Hbx Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbnh Hbep Hbnl Hret Ha_new Hslot

end OwnershipAndPushWPs

/-! ## Section 2: Parametric `ExternFnBodySound` Theorems for All 10 `VecDeque<τ>` Operations -/

section Soundness

private theorem cast_itree_ret {E : LeanDev.ITree.Effect} {A B : Type} (h : A = B) (a : A) :
    cast (congrArg (ITree E) h) (ITree.ret a) = ITree.ret (cast h a) := by
  subst h; rfl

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

/-! ### 1. `deque_new` Soundness -/

theorem dequeNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequeNewExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeNewExternOf τ name) := by
  refine externFnBodySound_nullary' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequeNewExternOf τ name)
    (fLean := dequeNewFnOf τ name) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd hi_pls hi_ll hi_hvs hi_shr
    calleeEnv localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  unpack_callee_frame
  iintro _ _ Hwp Hret_sz Hret_sl _
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_dequeNew_pl_body (st := st) (E := E) (τ := τ) (name := name)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_ret
  dsimp only [dequeNewPLDeclOf] at hbody
  iapply hbody $$ Hret_sz Hret_sl [Hwp]
  iintro !>
  let v_ret : LLBC.Val :=
    .adt (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) [])
      (LLBC.toModelVal (.list .nat) ([] : List Nat))
      (dequeStackCells [] 0)
  ihave Hown_ret : LLBC.Iris.ownVal γt v_ret
      [.lit (.int 0), .lit (.int 0), .lit (.int 0), .lit (.int 0)] $$ []
  · dsimp only [v_ret]
    rw [show [PL.Cell.lit (.int 0), PL.Cell.lit (.int 0),
              PL.Cell.lit (.int 0), PL.Cell.lit (.int 0)] =
      dequeStackCells ([] : List Nat) ([] : List (VecLib.tyModel τ).LeanTy).length from rfl]
    iapply (ownVal_deque_intro hτ hadt (γt := γt) (xs := []) (ptrs := []) rfl)
    dsimp only [dequeHeapOwn]; ipureintro; rfl
  imodintro
  have hfn_new : ∀ h_arg,
      dequeNewFnOf τ name (cast h_arg ()) =
        .ret (cast (UnsafeAutomation.eraseReturn_noRegions
          (fd := (dequeNewSigOf τ name).toSymbolicStub) (E := EmptyE) rfl).symm
          ([] : List (VecLib.tyModel τ).LeanTy)) :=
    fun _ => by dsimp only [dequeNewFnOf, dequeNewCore]; exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_new, wpWithFail_ret,
    wrapReturnData_noRegions_any (dequeNewSigOf τ name).toSymbolicStub rfl
      ([] : List (VecLib.tyModel τ).LeanTy)]
  simp only [dequeNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal, vecDequeSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model]
  iintro Hwp
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp only [dequeNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      List.map, List.any, LLBCSharp.toSymbolicTy, Bool.false_or]
    exact vecDequeSpec_hasMutBorrows_false hτ
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp only [dequeNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, Bool.or_false]
    exact LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false
      (ValidVecElem.hasBorrows_vecDequeSpec hτ)
  iapply (extern_post_plain' (i := i) v_ret
    (.adt "VecDeque" (LLBC.toModelVal (.list (VecLib.tyModel τ)) []))
    (by rw [hi_fd]
        exact .plain (ValidVecElem.hasBorrows_vecDequeSpec hτ)
          (.adt (LLBC.toModelVal_hasTy (.list (VecLib.tyModel τ)) []) rfl))
    (hno_mut := hno_mut)
    (hlen_vs := by rw [hi_fd]; rfl)
    (hlen_v := by rw [hi_fd]; rfl)
    (hshr_empty := by simp [hi_fd, dequeNewSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves]))
    $$ Hown_ret Hwp
  · rw [hno_proj]
    simp only [hi_fd, dequeNewSigOf, LLBC.FunSig.toSymbolicStub, Bool.false_eq_true, ↓reduceIte,
      List.map, List.zip]
    exact BI.BigSepL.bigSepL_nil_intro

/-! ### 2. `deque_len` Soundness -/

private theorem dequeLen_wrapReturnData {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String)
    {h : Int = LLBCSharp.EraseReturn EmptyE (dequeLenSigOf τ name).toSymbolicStub} (n : Int) :
    LLBCSharp.wrapReturnData (E := EmptyE) (dequeLenSigOf τ name).toSymbolicStub (cast h n) =
      (LLBCSharp.DataVal.lit (.int n), []) := by
  have hno_mut := UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
    (dequeLenSig_noMut hτ name)
  unfold LLBCSharp.wrapReturnData
  have hcond : ((dequeLenSigOf τ name).toSymbolicStub.hasNonStaticMutSignature &&
      !(dequeLenSigOf τ name).toSymbolicStub.regions.isEmpty) = Bool.false := by
    simp [hno_mut]
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1; congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem dequeLen_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequeLenExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeLenExternOf τ name) := by
  refine externFnBodySound_unary_shr' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequeLenExternOf τ name)
    (fLean := dequeLenFnOf τ name) hfind
    (hnb_in := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs ℓ_pl F_in q v_in a
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (VecLib.tyModel τ).LeanTy at xs
  unpack_callee_frame
  iintro _ _ #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbv_sz Hbv_sl _
  icases (shrValCells_deque_elim hτ hadt hp_in) $$ Hshr_cells
    with ⟨%ptrs, %auxs, ⟨%hv_in_eq, %hsp⟩, Ha_sl, Hheap⟩
  subst hv_in_eq
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_dequeLen_pl_body (st := st) (E := E) (τ := τ) (name := name) (a := a) (q := q)
    (c₀ := dequeStackCell0 ptrs) (c₁ := dequeStackCell1 ptrs) (c₂ := dequeStackCell2 ptrs)
    (len_xs := xs.length)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_v h_ret
  dsimp only [dequeLenPLDeclOf] at hbody
  irevert Ha_sl; unfold dequeStackCells; iintro Ha_sl
  iapply hbody $$ Hret_sz Hret_sl [Hbv_sz Hbv_sl] Ha_sl
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbv_sz Hbv_sl
  iintro Ha_sl
  imodintro
  ihave Ha_sl : a ↦slice{.own q} dequeStackCells ptrs xs.length $$ [Ha_sl]
  · unfold dequeStackCells; iexact Ha_sl
  ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
      (.adtShr (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs)
        (VecLib.encodeVecShrAux ptrs auxs))
      $$ [Hrem Ha_sl Hheap]
  · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
    iapply (shrValCells_deque_intro hτ hadt hsp) $$ Ha_sl Hheap
  have hfn_len : ∀ h_arg,
      dequeLenFnOf τ name (cast h_arg xs) =
        .ret (cast (by rw [LLBCSharp.EraseReturn,
                           UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                             (dequeLenSig_noMut hτ name)]
                       rfl) (xs.length : Int)) := by
    intro _
    erw [cast_eq]
    dsimp only [dequeLenFnOf, dequeLenCore]
    simp only [hτ, ↓reduceDIte]
    exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_len, wpWithFail_ret, dequeLen_wrapReturnData hτ name]
  iintro Hwp
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]; exact dequeLenSig_noMut hτ name
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp only [dequeLenSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.false_or, Bool.or_false]
    exact ValidVecElem.hasBorrows_vecDequeSpec hτ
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
    simp only [hi_fd, dequeLenSigOf, LLBC.FunSig.toSymbolicStub, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left]
    rw [BI.BigSepL.bigSepL_singleton.to_eq]
    dsimp only
    simp_abs_interp
    iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in _) $$ Haddr Htok

/-! ### 3. `deque_is_empty` Soundness -/

private theorem dequeIsEmpty_wrapReturnData {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) (name : String)
    {h : Bool = LLBCSharp.EraseReturn EmptyE (dequeIsEmptySigOf τ name).toSymbolicStub} (b : Bool) :
    LLBCSharp.wrapReturnData (E := EmptyE) (dequeIsEmptySigOf τ name).toSymbolicStub (cast h b) =
      (LLBCSharp.DataVal.lit (.bool b), []) := by
  have hno_mut := UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
    (dequeIsEmptySig_noMut hτ name)
  unfold LLBCSharp.wrapReturnData
  have hcond : ((dequeIsEmptySigOf τ name).toSymbolicStub.hasNonStaticMutSignature &&
      !(dequeIsEmptySigOf τ name).toSymbolicStub.regions.isEmpty) = Bool.false := by
    simp [hno_mut]
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1; congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem dequeIsEmpty_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequeIsEmptyExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeIsEmptyExternOf τ name) := by
  refine externFnBodySound_unary_shr' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequeIsEmptyExternOf τ name)
    (fLean := dequeIsEmptyFnOf τ name) hfind
    (hnb_in := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs ℓ_pl F_in q v_in a
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (VecLib.tyModel τ).LeanTy at xs
  unpack_callee_frame
  iintro _ _ #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbv_sz Hbv_sl _
  icases (shrValCells_deque_elim hτ hadt hp_in) $$ Hshr_cells
    with ⟨%ptrs, %auxs, ⟨%hv_in_eq, %hsp⟩, Ha_sl, Hheap⟩
  subst hv_in_eq
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_dequeIsEmpty_pl_body (st := st) (E := E) (τ := τ) (name := name)
    (a := a) (q := q) (c₀ := dequeStackCell0 ptrs) (c₁ := dequeStackCell1 ptrs)
    (c₂ := dequeStackCell2 ptrs) (len_xs := xs.length)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_v h_ret
  dsimp only [dequeIsEmptyPLDeclOf] at hbody
  irevert Ha_sl; unfold dequeStackCells; iintro Ha_sl
  iapply hbody $$ Hret_sz Hret_sl [Hbv_sz Hbv_sl] Ha_sl
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbv_sz Hbv_sl
  iintro Ha_sl
  imodintro
  ihave Ha_sl : a ↦slice{.own q} dequeStackCells ptrs xs.length $$ [Ha_sl]
  · unfold dequeStackCells; iexact Ha_sl
  ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
      (.adtShr (vecDequeSpec τ) (LLBC.toModelVal (.list (VecLib.tyModel τ)) xs)
        (VecLib.encodeVecShrAux ptrs auxs))
      $$ [Hrem Ha_sl Hheap]
  · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
    iapply (shrValCells_deque_intro hτ hadt hsp) $$ Ha_sl Hheap
  have hfn_emp : ∀ h_arg,
      dequeIsEmptyFnOf τ name (cast h_arg xs) =
        .ret (cast (by rw [LLBCSharp.EraseReturn,
                           UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                             (dequeIsEmptySig_noMut hτ name)]
                       rfl) xs.isEmpty) := by
    intro _
    erw [cast_eq]
    dsimp only [dequeIsEmptyFnOf, dequeIsEmptyCore]
    simp only [hτ, ↓reduceDIte]
    exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_emp, wpWithFail_ret, dequeIsEmpty_wrapReturnData hτ name]
  iintro Hwp
  have hbool_cell :
      (if (xs.length : Int) = 0 then (1 : Int) else 0) =
        (if xs.isEmpty then 1 else 0) := by
    cases xs with
    | nil => simp
    | cons _ tl =>
      dsimp only [List.length, List.isEmpty]
      rw [ite_eq_right (by omega)]
      rfl
  rw [hbool_cell]
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]; exact dequeIsEmptySig_noMut hτ name
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp only [dequeIsEmptySigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.false_or, Bool.or_false]
    exact ValidVecElem.hasBorrows_vecDequeSpec hτ
  iapply (extern_post_plain' (.lit (.bool xs.isEmpty)) (.lit (.bool xs.isEmpty))
    (by rw [hi_fd]; exact .plain rfl (.bool _))
    (hno_mut := hno_mut)
    (hlen_vs := by rw [hi_fd]; rfl)
    (hlen_v := by rw [hi_fd]; rfl)
    (hshr_empty := by rw [hi_fd]; rfl)) $$ [] [Hwp]
  · have hlit := ownVal_lit_intro (GF := GF) γt (.bool xs.isEmpty)
    dsimp only [PL.compileLit] at hlit
    iapply hlit
  · iexact Hwp
  · rw [hno_proj]
    simp only [hi_fd, dequeIsEmptySigOf, LLBC.FunSig.toSymbolicStub, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left]
    rw [BI.BigSepL.bigSepL_singleton.to_eq]
    dsimp only
    simp_abs_interp
    iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in _) $$ Haddr Htok

/-! ### 4. `deque_free` Soundness -/

private theorem wp_dequeFree_pl_dispatch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} {name : String} {γt : LLBC.ThreadId}
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock : PL.BlockId}
    {xs : List (VecLib.tyModel τ).LeanTy} {ptrs : List Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsp : dequeStackProp xs ptrs)
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, dequeStackCells ptrs xs.length), (b_cap, [.bot]), (b_buf, [.bot])] -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (dequeFreePLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hown Hheap HΦ
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · dsimp only [dequeStackProp] at hsp
    subst hsp
    irevert Hown
    dsimp only [dequeStackCells, dequeStackCell0, dequeStackCell1, dequeStackCell2, List.length]
    iintro Hown
    iapply (wp_dequeFree_pl_body_nil hv hcap hret) $$ Hret_sz Hret_sl Hown HΦ
  · cases hsp
  · cases hsp
  · rcases hsp with ⟨hcap_pos, _, _⟩
    icases (dequeHeapOwn_extract_full_slice τ _ γt (xs := xs) (bi := bi) (cap := cap) (head := head))
      $$ Hheap with ⟨_, Hbi_sz, %buf_cells, %hlen_buf, Hbi_sl⟩
    irevert Hown
    dsimp only [dequeStackCells, dequeStackCell0, dequeStackCell1, dequeStackCell2]
    iintro Hown
    iapply (wp_dequeFree_pl_body_buf hcap_pos hlen_buf hv hcap hbuf hret)
      $$ Hret_sz Hret_sl Hown Hbi_sz Hbi_sl HΦ
  · cases hsp

theorem dequeFree_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequeFreeExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeFreeExternOf τ name) := by
  refine externFnBodySound_unary_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequeFreeExternOf τ name)
    (fLean := dequeFreeFnOf τ name) hfind
    (hnb := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs vs_v v_v
    hi_pls hi_ll hi_hvs hi_shr hp_v calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (VecLib.tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_cap, _ | ⟨b_buf, _ | _⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ Hown_v Hwp Hret_sz Hret_sl Hbv_sz Hbv_sl Hlocs
  icases (ownVal_deque_elim hτ hadt hp_v) $$ Hown_v with ⟨%ptrs, ⟨%hsp, %hvs_v⟩, Hheap⟩
  subst hvs_v
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, dequeStackCells ptrs xs.length), (b_cap, [.bot]), (b_buf, [.bot])] $$
      [Hbv_sz Hbv_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons]
    iframe Hbv_sz Hbv_sl Hlocs
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_dequeFree_pl_dispatch (st := st) (E := E) (τ := τ) (name := name) (γt := γt)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) hsp h_v h_cap h_buf h_ret
  dsimp only [dequeFreePLDeclOf] at hbody
  iapply hbody $$ Hret_sz Hret_sl Hown Hheap [Hwp]
  iintro !>
  imodintro
  have hfn_free : ∀ h_arg,
      dequeFreeFnOf τ name (cast h_arg xs) =
        .ret (cast (UnsafeAutomation.eraseReturn_noRegions
          (fd := (dequeFreeSigOf τ name).toSymbolicStub) (E := EmptyE) rfl).symm ()) :=
    fun _ => by dsimp only [dequeFreeFnOf, dequeFreeCore]; exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_free, wpWithFail_ret,
    wrapReturnData_noRegions_any (dequeFreeSigOf τ name).toSymbolicStub rfl ()]
  simp only [dequeFreeSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal]
  iintro Hwp
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp only [dequeFreeSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      Bool.false_or, Bool.or_false]
    exact vecDequeSpec_hasMutBorrows_false hτ
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp only [dequeFreeSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      Bool.false_or, Bool.or_false]
    exact LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false
      (ValidVecElem.hasBorrows_vecDequeSpec hτ)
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
    simp only [hi_fd, dequeFreeSigOf, LLBC.FunSig.toSymbolicStub, Bool.false_eq_true, ↓reduceIte,
      List.map, List.zip]
    exact BI.BigSepL.bigSepL_nil_intro

/-! ### 5. `deque_clear` Soundness -/

theorem dequeClear_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequeClearExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeClearExternOf τ name) := by
  refine externFnBodySound_unary_mut' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequeClearExternOf τ name)
    (fLean := dequeClearFnOf τ name) hfind
    (hnb_in := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs ℓ_pl v_in_llbc a
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (VecLib.tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | _ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ #Haddr Hcells_v Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl _
  ihave Hown : PL.Iris.ownBlocks [(b_v, [.ptr a])] $$ [Hb_v_sz Hb_v_sl]
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hb_v_sz Hb_v_sl
  icases (ownValCells_deque_elim hτ hadt hp_in) $$ Hcells_v with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  have hfn_clr : ∀ h_arg,
      dequeClearFnOf τ name (cast h_arg xs) =
        .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
          (dequeClearSig_hasNonStaticMut τ name) rfl rfl
          (dequeClearSig_backOutDataTysAt hτ name)).symm
          ((), fun _ : Unit => ITree.ret ([] : List (VecLib.tyModel τ).LeanTy))) := by
    intro _
    erw [cast_eq]
    dsimp only [dequeClearFnOf, dequeClearCore]
    simp only [hτ, ↓reduceDIte]
    exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_clr, wpWithFail_ret,
    wrapReturnData_oneRegion_any (dequeClearSigOf τ name).toSymbolicStub
      (dequeClearSig_hasNonStaticMut τ name) rfl (inTys := []) rfl
      (dequeClearSig_backOutDataTysAt hτ name)]
  dsimp only [dequeClearSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal]
  iintro Hwp
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_dequeClear_pl_body (st := st) (E := E) (τ := τ) (name := name) (a := a)
    (c₀ := dequeStackCell0 ptrs) (c₁ := dequeStackCell1 ptrs)
    (c₂ := dequeStackCell2 ptrs) (c₃ := .lit (.int (xs.length : Int)))
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_v h_ret
  dsimp only [dequeClearPLDeclOf] at hbody
  irevert Ha_sl; unfold dequeStackCells; iintro Ha_sl
  iapply hbody $$ Hret_sz Hret_sl Hown Ha_sl
  iintro Ha_sl
  imodintro
  have hsp_out : dequeStackProp ([] : List (VecLib.tyModel τ).LeanTy) (dequeClearPtrs ptrs) :=
    dequeStackProp_clear hsp
  ihave Ha_sl' : a ↦slice dequeStackCells (dequeClearPtrs ptrs)
      ([] : List (VecLib.tyModel τ).LeanTy).length $$ [Ha_sl]
  · dsimp only [List.length]; rw [dequeStackCells_clear hsp]; iexact Ha_sl
  ihave Hheap' : dequeHeapOwn τ
      (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
      γt [] (dequeClearPtrs ptrs) $$ [Hheap]
  · iapply (dequeHeapOwn_clear τ _ γt hsp) $$ Hheap
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simpa [dequeClearSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows] using
      ValidVecElem.hasBorrows_vecDequeSpec hτ
  iapply (extern_post_mut_0' (ρ := 0) (.lit .unit) (.lit .unit)
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
      (fun _ => .ret []))
    (by rw [hfd]; exact .plain rfl .unit)
    (hregs := by rw [hfd]; rfl)
    (hmut := by rw [hfd]; exact dequeClearSig_hasNonStaticMut τ name)
    (hlen_vs := by rw [hfd]; rfl)
    (hlen_v := by rw [hfd]; rfl)
    (hshr_empty := by simp [hfd, dequeClearSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves])
    (hno_proj := hno_proj))
    $$ [] Hwp [Ha_sl' Hheap']
  · have hlit := ownVal_lit_intro (GF := GF) γt .unit
    dsimp only [PL.compileLit] at hlit
    iapply hlit
  · simp only [hfd, hv_eq, hshr_nil, dequeClearSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
      beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    iapply (dequeMutOut_concreteAbsInterpG hτ hadt [] (dequeClearPtrs ptrs) hsp_out)
      $$ Haddr Ha_sl' Hheap'

/-! ### 6. `deque_pop_front` Soundness -/

private theorem dequePop_post_nil {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (dequePopFrontSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr} {ptrs : List Nat}
    (hsp : dequeStackProp ([] : List (VecLib.tyModel τ).LeanTy) ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc]) (hshr_nil : i.shrArgs = []) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice [dequeStackCell0 ptrs, dequeStackCell1 ptrs, dequeStackCell2 ptrs, .lit (.int 0)]) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt [] ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inl (.lit .unit),
        [@LLBCSharp.wrapBackClosure EmptyE []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))] (fun _ => .ret [])]))) -∗
      funSpecPost γt E i (.val (.false :: .lit .unit :: List.replicate (τ.sizeof - 1) .bot)) := by
  have hpos := τ.sizeof_pos
  have hnb_τ := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hnb_ret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, hnb_τ]
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simpa [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows, hnb_τ] using
      ValidVecElem.hasBorrows_vecDequeSpec hτ
  iintro #Haddr Ha_sl Hheap Hwp
  iapply (extern_post_mut_0' (ρ := 0) (LLBC.Val.left (.lit .unit) τ)
    (LLBCSharp.DataVal.inl (.lit .unit))
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
      (fun _ => .ret []))
    (by simp only [hfd, dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact .plain hnb_ret (.left .unit (UnsafeAutomation.sizeof_toSymbolicTy τ).symm))
    (hregs := by rw [hfd]; rfl)
    (hmut := by rw [hfd]; exact dequePopFrontSig_hasNonStaticMut τ name)
    (hlen_vs := by
      rw [hfd]
      simp [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof]
      omega)
    (hlen_v := by
      rw [hfd]
      simp [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof, LLBC.Val.sizeof])
    (hshr_empty := by
      simp only [hfd, dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
      exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb_ret _ _)
    (hno_proj := hno_proj)) $$ [] Hwp [Ha_sl Hheap]
  · iapply (deque_ownVal_pop_left γt τ)
  · simp only [hfd, hv_eq, hshr_nil, dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
      beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    ihave Ha_sl' : a ↦slice dequeStackCells ptrs ([] : List (VecLib.tyModel τ).LeanTy).length
        $$ [Ha_sl]
    · unfold dequeStackCells; dsimp only [List.length]; iexact Ha_sl
    iapply (dequeMutOut_concreteAbsInterpG hτ hadt [] ptrs hsp) $$ Haddr Ha_sl' Hheap

private theorem dequePop_post_cons {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (dequePopFrontSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {y : (VecLib.tyModel τ).LeanTy} {xs_out : List (VecLib.tyModel τ).LeanTy}
    {ptrs_out : List Nat} (hsp_out : dequeStackProp xs_out ptrs_out)
    {v_y : LLBC.Val} {vs_y : PL.PLVal}
    (hc_y : VecLib.OwnCanonValTy τ v_y (VecLib.elemDataVal τ y)) (hlen_y : vs_y.length = τ.sizeof)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc]) (hshr_nil : i.shrArgs = []) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      LLBC.Iris.ownVal γt v_y vs_y -∗
      (a ↦slice dequeStackCells ptrs_out xs_out.length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs_out ptrs_out -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inr (VecLib.elemDataVal τ y),
        [@LLBCSharp.wrapBackClosure EmptyE []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))] (fun _ => .ret xs_out)]))) -∗
      funSpecPost γt E i (.val (.true :: vs_y)) := by
  have hpos := τ.sizeof_pos
  have hnb_τ := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hnb_ret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, hnb_τ]
  have hp_y_sym : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ)
      v_y (VecLib.elemDataVal τ y) :=
    deque_ownPlainValTy_to_llbc.mpr hc_y.to_ownPlainValTyLLBC
  have hv_y_sz : v_y.sizeof = τ.sizeof := by
    have h1 := hp_y_sym.sizeof_eq
    rwa [UnsafeAutomation.sizeof_toSymbolicTy] at h1
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simpa [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows, hnb_τ] using
      ValidVecElem.hasBorrows_vecDequeSpec hτ
  iintro #Haddr Hown_y Ha_sl Hheap' Hwp
  iapply (extern_post_mut_0' (ρ := 0) (LLBC.Val.right v_y .unit)
    (LLBCSharp.DataVal.inr (VecLib.elemDataVal τ y))
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
      (fun _ => .ret xs_out))
    (by simp only [hfd, dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact .plain hnb_ret (.right hp_y_sym rfl))
    (hregs := by rw [hfd]; rfl)
    (hmut := by rw [hfd]; exact dequePopFrontSig_hasNonStaticMut τ name)
    (hlen_vs := by
      rw [hfd]
      simp [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof, hlen_y, Nat.max_eq_right hpos]; omega)
    (his_llbc := hp_y_sym.to_ownPlainVal.isLLBC)
    (hno_loan := hp_y_sym.to_ownPlainVal.hasOuterLoan_false)
    (hlen_v := by
      rw [hfd]
      simp [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, LLBC.Val.sizeof, hv_y_sz, Nat.max_eq_right hpos])
    (hshr_empty := by
      simp only [hfd, dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
      exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb_ret _ _)
    (hno_proj := hno_proj)) $$ [Hown_y] Hwp [Ha_sl Hheap']
  · iapply (deque_ownVal_pop_right hv_y_sz) $$ Hown_y
  · simp only [hfd, hv_eq, hshr_nil, dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
      beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    iapply (dequeMutOut_concreteAbsInterpG hτ hadt xs_out ptrs_out hsp_out)
      $$ Haddr Ha_sl Hheap'

private theorem dequePopFront_externFnBodySound_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (dequePopFrontSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr} {ptrs : List Nat}
    (hsp : dequeStackProp ([] : List (VecLib.tyModel τ).LeanTy) ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc]) (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_off b_elemPtr b_nextH b_wrap b_newHead b_newLen
     retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot]), (b_nextH, [.bot]),
         (b_wrap, [.bot]), (b_newHead, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice dequeStackCells ptrs ([] : List (VecLib.tyModel τ).LeanTy).length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt [] ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inl (.lit .unit),
        [@LLBCSharp.wrapBackClosure EmptyE []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))] (fun _ => .ret [])]))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_off, b_elemPtr, b_nextH,
           b_wrap, b_newHead, b_newLen]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopFrontPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; unfold dequeStackCells; dsimp only [List.length]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_dequePopFront_pl_body_nil hv hlen hret) $$ Hret_sz Hret_sl Hown Ha_sl
  iintro Ha_sl; imodintro
  iapply (dequePop_post_nil hτ hadt hfd hsp hv_eq hshr_nil) $$ Haddr Ha_sl Hheap Hwp

private theorem dequePopFront_externFnBodySound_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (dequePopFrontSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {y : (VecLib.tyModel τ).LeanTy} {xs' : List (VecLib.tyModel τ).LeanTy} {ptrs : List Nat}
    (hsp : dequeStackProp (y :: xs') ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc]) (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_off b_elemPtr b_nextH b_wrap b_newHead b_newLen
     retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hhead : calleeEnv "head" = some b_head) (hoff : calleeEnv "off" = some b_off)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnh : calleeEnv "next_h" = some b_nextH)
    (hwrap : calleeEnv "wrap" = some b_wrap) (hnhead : calleeEnv "new_head" = some b_newHead)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot]), (b_nextH, [.bot]),
         (b_wrap, [.bot]), (b_newHead, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice dequeStackCells ptrs (y :: xs').length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt (y :: xs') ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inr (VecLib.elemDataVal τ y),
        [@LLBCSharp.wrapBackClosure EmptyE []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))] (fun _ => .ret xs')]))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_off, b_elemPtr, b_nextH,
           b_wrap, b_newHead, b_newLen]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopFrontPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · cases hsp
  · cases hsp
  · cases hsp
  · icases (dequeHeapOwn_popFront_slot τ I_T γt) $$ Hheap with ⟨%hb, Hy_el, Hclose⟩
    rcases hb with ⟨hcap_pos, _hhead_lt, hnh_lt, hlen_le⟩
    icases deque_vecElemOwnAt_to_ownVal $$ Hy_el
      with ⟨%v_y, %vs_y, ⟨%hc_y, %hlen_y⟩, Hy_sl, Hown_y⟩
    irevert Ha_sl
    unfold dequeStackCells
    dsimp only [dequeStackCell0, dequeStackCell1, dequeStackCell2, List.length]
    iintro Ha_sl
    iapply _root_.Iris.wp_fupd
    iapply (wp_dequePopFront_pl_body_cons hlen_y hv hlen hbuf hcap hhead hoff helem
        hnh hwrap hnhead hnl hret) $$ Hret_sz Hret_sl Hown Ha_sl Hy_sl
    iintro Ha_sl Hy_sl; imodintro
    ihave Hheap' : dequeHeapOwn τ I_T γt xs' [bi, cap, dequePopFrontHead cap head]
        $$ [Hclose Hy_sl]
    · iapply Hclose $$ %vs_y %hlen_y Hy_sl
    ihave Ha_sl' : a ↦slice dequeStackCells [bi, cap, dequePopFrontHead cap head] xs'.length
        $$ [Ha_sl]
    · unfold dequeStackCells; dsimp only [dequeStackCell0, dequeStackCell1, dequeStackCell2]
      iexact Ha_sl
    have hsp_out : dequeStackProp xs' [bi, cap, dequePopFrontHead cap head] :=
      ⟨hcap_pos, hnh_lt, hlen_le⟩
    iapply (dequePop_post_cons hτ hadt hfd hsp_out hc_y hlen_y hv_eq hshr_nil)
      $$ Haddr Hown_y Ha_sl' Hheap' Hwp
  · cases hsp

theorem dequePopFront_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequePopFrontExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePopFrontExternOf τ name) := by
  refine externFnBodySound_unary_mut' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequePopFrontExternOf τ name)
    (fLean := dequePopFrontFnOf τ name) hfind
    (hnb_in := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs ℓ_pl v_in_llbc a
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (VecLib.tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_len, _ | ⟨b_buf, _ | ⟨b_cap, _ | ⟨b_head, _ |
    ⟨b_off, _ | ⟨b_elemPtr, _ | ⟨b_nextH, _ | ⟨b_wrap, _ | ⟨b_newHead, _ |
      ⟨b_newLen, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ #Haddr Hcells_v Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hlocs
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
       (b_head, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot]), (b_nextH, [.bot]),
       (b_wrap, [.bot]), (b_newHead, [.bot]), (b_newLen, [.bot])] $$ [Hb_v_sz Hb_v_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons]; iframe Hb_v_sz Hb_v_sl Hlocs
  icases (ownValCells_deque_elim hτ hadt hp_in) $$ Hcells_v with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  cases xs with
  | nil =>
    have hfn_nil : ∀ h_arg,
        dequePopFrontFnOf τ name (cast h_arg ([] : List (VecLib.tyModel τ).LeanTy)) =
          .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePopFrontSig_hasNonStaticMut τ name) rfl (dequePopFrontSig_retMutDataTysAt hτ name)
            (dequePopFrontSig_backOutDataTysAt hτ name)).symm
            ((Sum.inl () : Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
              fun _ : Unit => ITree.ret ([] : List (VecLib.tyModel τ).LeanTy))) := fun _ => by
      erw [cast_eq]; dsimp only [dequePopFrontFnOf, dequePopFrontCore]
      simp only [hτ, ↓reduceDIte]; exact cast_itree_ret _ _
    irevert Hwp
    erw [hfn_nil, wpWithFail_ret,
      wrapReturnData_oneRegion_any (dequePopFrontSigOf τ name).toSymbolicStub
        (dequePopFrontSig_hasNonStaticMut τ name) rfl
        (dequePopFrontSig_retMutDataTysAt hτ name) (dequePopFrontSig_backOutDataTysAt hτ name)]
    dsimp only [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.toDataVal]; iintro Hwp
    have hbody := dequePopFront_externFnBodySound_nil (st := st) (E := E) (γt := γt) (a := a)
      (b_buf := b_buf) (b_cap := b_cap) (b_head := b_head) (b_off := b_off)
      (b_elemPtr := b_elemPtr) (b_nextH := b_nextH) (b_wrap := b_wrap)
      (b_newHead := b_newHead) (b_newLen := b_newLen)
      hτ hadt hfd hsp hv_eq hshr_nil h_v h_len h_ret
    dsimp only [dequePopFrontPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  | cons y xs' =>
    have hfn_cons : ∀ h_arg,
        dequePopFrontFnOf τ name (cast h_arg (y :: xs')) =
          .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePopFrontSig_hasNonStaticMut τ name) rfl (dequePopFrontSig_retMutDataTysAt hτ name)
            (dequePopFrontSig_backOutDataTysAt hτ name)).symm
            (Sum.inr (VecLib.modelToElem τ y), fun _ : Unit => ITree.ret xs')) := fun _ => by
      erw [cast_eq]; dsimp only [dequePopFrontFnOf, dequePopFrontCore]
      simp only [hτ, ↓reduceDIte]; exact cast_itree_ret _ _
    irevert Hwp
    erw [hfn_cons, wpWithFail_ret,
      wrapReturnData_oneRegion_any (dequePopFrontSigOf τ name).toSymbolicStub
        (dequePopFrontSig_hasNonStaticMut τ name) rfl
        (dequePopFrontSig_retMutDataTysAt hτ name) (dequePopFrontSig_backOutDataTysAt hτ name)]
    dsimp only [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.toDataVal]
    rw [show LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) (VecLib.modelToElem τ y) =
      VecLib.elemDataVal τ y from rfl]; iintro Hwp
    have hbody := dequePopFront_externFnBodySound_cons (st := st) (E := E) (γt := γt) (a := a)
      hτ hadt hfd hsp hv_eq hshr_nil
      h_v h_len h_buf h_cap h_head h_off h_elem_ptr h_next_h h_wrap h_new_head h_new_len h_ret
    dsimp only [dequePopFrontPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp

/-! ### 7. `deque_pop_back` Soundness -/

private theorem deque_dropLast_append_getLast {α : Type} :
    ∀ (xs : List α) (h : xs ≠ []), xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: zs, _ => congrArg (x :: ·) (deque_dropLast_append_getLast (y :: zs) (by simp))

private theorem dequePopBack_externFnBodySound_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (dequePopBackSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {ptrs : List Nat}
    (hsp : dequeStackProp ([] : List (VecLib.tyModel τ).LeanTy) ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_newLen b_sum b_wrap b_slot b_off b_elemPtr
     retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_newLen, [.bot]), (b_sum, [.bot]), (b_wrap, [.bot]),
         (b_slot, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice dequeStackCells ptrs ([] : List (VecLib.tyModel τ).LeanTy).length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt [] ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inl (.lit .unit),
        [@LLBCSharp.wrapBackClosure EmptyE []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
          (fun _ => .ret [])]))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_newLen, b_sum, b_wrap,
           b_slot, b_off, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopBackPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; unfold dequeStackCells; dsimp only [List.length]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_dequePopBack_pl_body_nil hv hlen hret) $$ Hret_sz Hret_sl Hown Ha_sl
  iintro Ha_sl; imodintro
  iapply (dequePop_post_nil hτ hadt hfd hsp hv_eq hshr_nil) $$ Haddr Ha_sl Hheap Hwp

private theorem dequePopBack_externFnBodySound_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId} {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (dequePopBackSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {xs : List (VecLib.tyModel τ).LeanTy} (hne : xs ≠ []) {ptrs : List Nat}
    (hsp : dequeStackProp xs ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc]) (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_newLen b_sum b_wrap b_slot b_off b_elemPtr
     retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hhead : calleeEnv "head" = some b_head) (hnl : calleeEnv "new_len" = some b_newLen)
    (hsum : calleeEnv "sum" = some b_sum) (hwrap : calleeEnv "wrap" = some b_wrap)
    (hslot : calleeEnv "slot" = some b_slot) (hoff : calleeEnv "off" = some b_off)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_newLen, [.bot]), (b_sum, [.bot]), (b_wrap, [.bot]),
         (b_slot, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice dequeStackCells ptrs xs.length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (LLBCSharp.DataVal.inr (VecLib.elemDataVal τ (xs.getLast hne)),
        [@LLBCSharp.wrapBackClosure EmptyE []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
          (fun _ => .ret xs.dropLast)]))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_newLen, b_sum, b_wrap,
           b_slot, b_off, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopBackPLDeclOf τ name).body))
        @ st ; E {{ funSpecPost γt E i }} := by
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · dsimp only [dequeStackProp] at hsp; exact False.elim (hne hsp)
  · cases hsp
  · cases hsp
  · have hsplit : xs.dropLast ++ [xs.getLast hne] = xs := deque_dropLast_append_getLast xs hne
    have hlen_eq : xs.length = xs.dropLast.length + 1 := by rw [← hsplit]; simp
    have hlen_sub : xs.length - 1 = xs.dropLast.length := by omega
    icases (dequeHeapOwn_popBack_slot τ I_T γt hne) $$ Hheap with ⟨%hb, Hlast_el, Hclose⟩
    rcases hb with ⟨hcap_pos, hhead_lt, hlen_le⟩
    irevert Hlast_el Hclose; rw [hlen_sub]; iintro Hlast_el Hclose
    icases deque_vecElemOwnAt_to_ownVal $$ Hlast_el
      with ⟨%v_last, %vs_last, ⟨%hc_last, %hlen_last⟩, Hlast_sl, Hown_last⟩
    irevert Ha_sl
    unfold dequeStackCells; dsimp only [dequeStackCell0, dequeStackCell1, dequeStackCell2]
    rw [hlen_eq]; iintro Ha_sl
    iapply _root_.Iris.wp_fupd
    iapply (wp_dequePopBack_pl_body_cons hlen_last hv hlen hbuf hcap hhead hnl hsum
        hwrap hslot hoff helem hret) $$ Hret_sz Hret_sl Hown Ha_sl Hlast_sl
    iintro Ha_sl Hlast_sl; imodintro
    ihave Hheap' : dequeHeapOwn τ I_T γt xs.dropLast [bi, cap, head] $$ [Hclose Hlast_sl]
    · iapply Hclose $$ %vs_last %hlen_last Hlast_sl
    ihave Ha_sl' : a ↦slice dequeStackCells [bi, cap, head] xs.dropLast.length $$ [Ha_sl]
    · unfold dequeStackCells; dsimp only [dequeStackCell0, dequeStackCell1, dequeStackCell2]
      iexact Ha_sl
    have hsp_out : dequeStackProp xs.dropLast [bi, cap, head] := ⟨hcap_pos, hhead_lt, hlen_le⟩
    iapply (dequePop_post_cons hτ hadt hfd hsp_out hc_last hlen_last
      hv_eq hshr_nil) $$ Haddr Hown_last Ha_sl' Hheap' Hwp
  · cases hsp

theorem dequePopBack_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequePopBackExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePopBackExternOf τ name) := by
  refine externFnBodySound_unary_mut' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequePopBackExternOf τ name)
    (fLean := dequePopBackFnOf τ name) hfind
    (hnb_in := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs ℓ_pl v_in_llbc a
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List (VecLib.tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_len, _ | ⟨b_buf, _ | ⟨b_cap, _ | ⟨b_head, _ |
    ⟨b_newLen, _ | ⟨b_sum, _ | ⟨b_wrap, _ | ⟨b_slot, _ | ⟨b_off, _ |
      ⟨b_elemPtr, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ #Haddr Hcells_v Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hlocs
  ihave Hown : PL.Iris.ownBlocks
      [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
       (b_head, [.bot]), (b_newLen, [.bot]), (b_sum, [.bot]), (b_wrap, [.bot]),
       (b_slot, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot])] $$ [Hb_v_sz Hb_v_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons]; iframe Hb_v_sz Hb_v_sl Hlocs
  icases (ownValCells_deque_elim hτ hadt hp_in) $$ Hcells_v with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  by_cases hnil : xs = []
  · subst hnil
    have hfn_nil : ∀ h_arg,
        dequePopBackFnOf τ name (cast h_arg ([] : List (VecLib.tyModel τ).LeanTy)) =
          .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePopBackSig_hasNonStaticMut τ name) rfl (dequePopBackSig_retMutDataTysAt hτ name)
            (dequePopBackSig_backOutDataTysAt hτ name)).symm
            ((Sum.inl () : Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
              fun _ : Unit => ITree.ret ([] : List (VecLib.tyModel τ).LeanTy))) := fun _ => by
      erw [cast_eq]; dsimp only [dequePopBackFnOf, dequePopBackCore]
      simp only [hτ, ↓reduceDIte]; exact cast_itree_ret _ _
    irevert Hwp
    erw [hfn_nil, wpWithFail_ret,
      wrapReturnData_oneRegion_any (dequePopBackSigOf τ name).toSymbolicStub
        (dequePopBackSig_hasNonStaticMut τ name) rfl
        (dequePopBackSig_retMutDataTysAt hτ name) (dequePopBackSig_backOutDataTysAt hτ name)]
    dsimp only [dequePopBackSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.toDataVal]; iintro Hwp
    have hbody := dequePopBack_externFnBodySound_nil (st := st) (E := E) (γt := γt) (a := a)
      (b_buf := b_buf) (b_cap := b_cap) (b_head := b_head) (b_newLen := b_newLen)
      (b_sum := b_sum) (b_wrap := b_wrap) (b_slot := b_slot) (b_off := b_off)
      (b_elemPtr := b_elemPtr) hτ hadt hfd hsp hv_eq hshr_nil h_v h_len h_ret
    dsimp only [dequePopBackPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  · have hfn_cons : ∀ h_arg,
        dequePopBackFnOf τ name (cast h_arg xs) =
          .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePopBackSig_hasNonStaticMut τ name) rfl (dequePopBackSig_retMutDataTysAt hτ name)
            (dequePopBackSig_backOutDataTysAt hτ name)).symm
            (Sum.inr (VecLib.modelToElem τ (xs.getLast hnil)),
              fun _ : Unit => ITree.ret xs.dropLast)) := fun _ => by
      erw [cast_eq]; dsimp only [dequePopBackFnOf, dequePopBackCore]
      simp only [hτ, hnil, ↓reduceDIte]; exact cast_itree_ret _ _
    irevert Hwp
    erw [hfn_cons, wpWithFail_ret,
      wrapReturnData_oneRegion_any (dequePopBackSigOf τ name).toSymbolicStub
        (dequePopBackSig_hasNonStaticMut τ name) rfl
        (dequePopBackSig_retMutDataTysAt hτ name) (dequePopBackSig_backOutDataTysAt hτ name)]
    dsimp only [dequePopBackSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.toDataVal]
    rw [show LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ)
          (VecLib.modelToElem τ (xs.getLast hnil)) =
        VecLib.elemDataVal τ (xs.getLast hnil) from rfl]; iintro Hwp
    have hbody := dequePopBack_externFnBodySound_cons (st := st) (E := E) (γt := γt) (a := a)
      hτ hadt hfd hnil hsp hv_eq hshr_nil
      h_v h_len h_buf h_cap h_head h_new_len h_sum h_wrap h_slot h_off h_elem_ptr h_ret
    dsimp only [dequePopBackPLDeclOf] at hbody
    iapply hbody $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp

/-! ### 8 & 9. Shared Call-Frame Helpers + `deque_push_back` & `deque_push_front` Soundness -/

private def ownUnitSizes {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    List PL.BlockId → IProp GF
  | [] => iprop(True)
  | b :: bs => iprop((b ↦sz 1) ∗ ownUnitSizes bs)

private def ownUnitCells {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    List PL.BlockId → IProp GF
  | [] => iprop(True)
  | b :: bs => iprop((∃ c, ⟨b, 0⟩ ↦cell c) ∗ ownUnitCells bs)

private def ownUnitBotCells {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF] :
    List PL.BlockId → IProp GF
  | [] => iprop(True)
  | b :: bs => iprop((⟨b, 0⟩ ↦cell .bot) ∗ ownUnitBotCells bs)

private theorem ownBlocks_unitBots_elim {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF] :
    ∀ bs : List PL.BlockId,
      PL.Iris.ownBlocks (GF := GF) (bs.map fun b => (b, [PL.Cell.bot])) ⊢
        ownUnitSizes bs ∗ ownUnitBotCells bs
  | [] => by
    dsimp only [List.map, ownUnitSizes, ownUnitBotCells]
    iintro _; isplit <;> ipureintro <;> trivial
  | b :: bs => by
    dsimp only [List.map, ownUnitSizes, ownUnitBotCells]
    rw [PL.Iris.ownBlocks_cons, (PL.Iris.pointsToSlice_singleton ⟨b, 0⟩ (.own 1) .bot).to_eq]
    dsimp only [List.length]
    iintro ⟨Hsz, Hc, Hrest⟩
    icases (ownBlocks_unitBots_elim bs) $$ Hrest with ⟨Hszs, Hcs⟩
    isplitl [Hsz Hszs]; · iframe Hsz Hszs
    · iframe Hc Hcs

private theorem ownUnitSizes_cells_to_ownBlocks {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF] :
    ∀ bs : List PL.BlockId,
      ownUnitSizes (GF := GF) bs ∗ ownUnitCells bs ⊢
        ∃ bvs : List (PL.BlockId × PL.PLVal),
          ⌜bvs.map Prod.fst = bs⌝ ∗ PL.Iris.ownBlocks bvs
  | [] => by
    dsimp only [ownUnitSizes, ownUnitCells]
    iintro _
    iexists []
    isplitl []; · ipureintro; rfl
    rw [PL.Iris.ownBlocks_nil]; ipureintro; trivial
  | b :: bs => by
    dsimp only [ownUnitSizes, ownUnitCells]
    iintro ⟨⟨Hsz, Hszs⟩, ⟨%c, Hc⟩, Hcs⟩
    icases (ownUnitSizes_cells_to_ownBlocks bs) $$ [Hszs Hcs] with ⟨%bvs, %hmap, Hbvs⟩
    · iframe Hszs Hcs
    iexists ((b, [c]) :: bvs)
    isplitl []; · ipureintro; simp [hmap]
    rw [PL.Iris.ownBlocks_cons]; dsimp only [List.length]
    iframe Hsz Hbvs
    iapply (PL.Iris.pointsToSlice_singleton ⟨b, 0⟩ (.own 1) c).mpr $$ Hc

private theorem wp_callWrap_ret_pushFrame {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_v b_x retBlock : PL.BlockId} {c_v : PL.Cell} {vs_x : PL.PLVal}
    {bs : List PL.BlockId} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      (b_v ↦sz 1) -∗ (⟨b_v, 0⟩ ↦cell c_v) -∗
      (b_x ↦sz vs_x.length) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
      ownUnitSizes bs -∗ ownUnitCells bs -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦cell .lit .unit) -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap (b_v :: b_x :: bs) retBlock 1 (.val (.eff .ret))) @ st ; E {{ Φ }} := by
  iintro Hbv_sz Hbv_c Hbx_sz Hbx_sl Hszs Hcs Hret_sz Hret_c HΦ
  icases (ownUnitSizes_cells_to_ownBlocks bs) $$ [Hszs Hcs] with ⟨%bvs, %hmap, Hbvs⟩
  · iframe Hszs Hcs
  ihave Hall : PL.Iris.ownBlocks ((b_v, [c_v]) :: (b_x, vs_x) :: bvs)
      $$ [Hbv_sz Hbv_c Hbx_sz Hbx_sl Hbvs]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]; dsimp only [List.length]
    iframe Hbv_sz Hbx_sz Hbx_sl Hbvs
    iapply (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) c_v).mpr $$ Hbv_c
  ihave Hret_sl : ⟨retBlock, 0⟩ ↦slice [.lit .unit] $$ [Hret_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit .unit)).mpr $$ Hret_c
  iapply (PL.Iris.wp_callWrap_ret ((b_v, [c_v]) :: (b_x, vs_x) :: bvs)
      (retSz := 1) (v_ret := [.lit .unit])
      (by simp [hmap]) rfl) $$ Hall Hret_sz Hret_sl HΦ

private theorem dequePushBack_externFnBodySound_post {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = (dequePushBackSigOf τ name).toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs_out : List (VecLib.tyModel τ).LeanTy}
    {v_in_llbc v_x_llbc : LLBC.Val} {ptrs_out : List Nat}
    (hsp_out : dequeStackProp xs_out ptrs_out)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, v_x_llbc])
    (hshr_nil : i.shrArgs = []) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice dequeStackCells ptrs_out xs_out.length) -∗
      dequeHeapOwn τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        γt xs_out ptrs_out -∗
      (|={E}=> i.Ψ_itree (.inl (.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE []
          [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
          (fun _ => .ret xs_out)]))) ={E}=∗
      funSpecPost γt E i (.val [.lit .unit]) := by
  have hnb_τ := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simpa [dequePushBackSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
      LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb_τ] using
      ValidVecElem.hasBorrows_vecDequeSpec hτ
  iintro #Haddr Ha_sl Hheap Hwp
  imodintro
  iapply (extern_post_mut_0' (ρ := 0) (.lit .unit) (.lit .unit)
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "VecDeque" (.list (VecLib.tyModel τ))]
      (fun _ => .ret xs_out))
    (by rw [hfd]; exact .plain rfl .unit)
    (hregs := by rw [hfd]; rfl)
    (hmut := by rw [hfd]; exact dequePushBackSig_hasNonStaticMut τ name)
    (hlen_vs := by rw [hfd]; rfl)
    (hlen_v := by rw [hfd]; rfl)
    (hshr_empty := by simp [hfd, dequePushBackSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves])
    (hno_proj := hno_proj))
    $$ [] Hwp [Ha_sl Hheap]
  · have hlit := ownVal_lit_intro (GF := GF) γt .unit
    dsimp only [PL.compileLit] at hlit
    iapply hlit
  · simp only [hfd, hv_eq, hshr_nil, dequePushBackSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
      beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    rw [LLBCSharp.IrisWP.llbcLoansAt_eq_nil_of_hasBorrows_false hnb_τ]
    dsimp only [List.append]
    iapply (dequeMutOut_concreteAbsInterpG hτ hadt xs_out ptrs_out hsp_out)
      $$ Haddr Ha_sl Hheap

theorem dequePushBack_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequePushBackExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePushBackExternOf τ name) := by
  refine externFnBodySound_binary_mut_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequePushBackExternOf τ name)
    (fLean := dequePushBackFnOf τ name) hfind
    (hnb₁ := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ)
    (hnb₀ := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs x_arg ℓ_pl v_in_llbc a vs_x v_x
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in hp_x
    calleeEnv b_v b_x localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  change List (VecLib.tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_buf, _ | ⟨b_cap, _ | ⟨b_head, _ | ⟨b_len, _ |
    ⟨b_cond, _ | ⟨b_newCap, _ | ⟨b_allocSz, _ | ⟨b_newBuf, _ | ⟨b_n1, _ |
    ⟨b_srcBase, _ | ⟨b_dstBase, _ | ⟨b_cnt, _ | ⟨b_i, _ | ⟨b_off, _ |
    ⟨b_srcPtr, _ | ⟨b_dstPtr, _ | ⟨b_sum, _ | ⟨b_slot, _ | ⟨b_elemPtr, _ |
    ⟨b_newLen, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ #Haddr Hcells_v Hown_x Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs
  icases (deque_ownVal_length_of_plain hp_x) $$ Hown_x with ⟨%hlen_x, Hown_x⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hb_v_sl with Hb_v_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  let bs20 : List PL.BlockId :=
    [b_buf, b_cap, b_head, b_len, b_cond, b_newCap, b_allocSz, b_newBuf, b_n1,
     b_srcBase, b_dstBase, b_cnt, b_i, b_off, b_srcPtr, b_dstPtr,
     b_sum, b_slot, b_elemPtr, b_newLen]
  have hbots_elim20 := ownBlocks_unitBots_elim (GF := GF) bs20
  dsimp only [bs20, List.map] at hbots_elim20
  icases hbots_elim20 $$ Hlocs with ⟨Hszs, Hbots⟩
  irevert Hbots
  dsimp only [bs20, ownUnitBotCells]
  iintro ⟨Hbbuf, Hbcap, Hbhead, Hblen,
    Hc1, Hc2, Hc3, Hc4, Hc5, Hc6, Hc7, Hc8, Hc9, Hc10, Hc11, Hc12,
    Hbsum, Hbslot, Hbep, Hbnl, _⟩
  ihave Hscratch : dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
      b_cnt b_i b_off b_srcPtr b_dstPtr
      $$ [Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc10 Hc11 Hc12]
  · iapply dequeScratchCells_intro $$ Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc10 Hc11 Hc12
  have hfn_push : ∀ h_arg,
      dequePushBackFnOf τ name (cast h_arg (xs, x_arg)) =
        .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
          (dequePushBackSig_hasNonStaticMut τ name) rfl rfl
          (dequePushBackSig_backOutDataTysAt hτ name)).symm
          ((), fun _ : Unit => ITree.ret (xs ++ [VecLib.elemToModel τ x_arg]))) := by
    intro _
    erw [cast_eq]
    dsimp only [dequePushBackFnOf, dequePushBackCore]
    simp only [hτ, ↓reduceDIte]
    exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_push, wpWithFail_ret,
    wrapReturnData_oneRegion_any (dequePushBackSigOf τ name).toSymbolicStub
      (dequePushBackSig_hasNonStaticMut τ name) rfl (inTys := []) rfl
      (dequePushBackSig_backOutDataTysAt hτ name)]
  dsimp only [dequePushBackSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal]
  iintro Hwp
  icases (ownValCells_deque_elim hτ hadt hp_in) $$ Hcells_v with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  rw [show PL.Iris.toRuntimeStmt calleeEnv (.seq (dequeEnsureSparePL τ) (dequePushBackTailPL τ)) =
      .seq (PL.Iris.toRuntimeStmt calleeEnv (dequeEnsureSparePL τ))
        (PL.Iris.toRuntimeStmt calleeEnv (dequePushBackTailPL τ)) from rfl]
  pl_bind; iapply _root_.Iris.twp.to_wp
  iapply PL.Iris.twp_seq
  iapply (twp_dequeEnsureSpare hsp h_v h_buf h_cap h_head h_len h_cond h_new_cap
      h_alloc_sz h_new_buf h_n1 h_src_base h_dst_base h_cnt h_i h_off h_src_ptr h_dst_ptr)
    $$ Hb_v_c Hbbuf Hbcap Hbhead Hblen Hscratch Ha_sl Hheap
  iintro %bi' %cap' %head' %hb' Hb_v_c Hbbuf Hbcap Hbhead Hblen Hscratch Ha_sl Hheap
  rcases hb' with ⟨hcap', hhead', hlt'⟩
  icases (dequeHeapOwn_pushBack_slot τ I_T γt hlt') $$ Hheap
    with ⟨_, %slot_vs, %hlen_slot, Hslot, Hclose⟩
  icases dequeScratchCells_elim $$ Hscratch with
    ⟨⟨%c_cond, Hbcond⟩, Hc2, Hc3, Hc4, Hc5, Hc6, Hc7, Hc8, Hc9,
     ⟨%c_off, Hboff⟩, Hc11, Hc12⟩
  ihave Hmid10 :
      (∃ c, ⟨b_newCap, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_allocSz, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_newBuf, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_n1, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_srcBase, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_dstBase, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_cnt, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_i, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_srcPtr, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_dstPtr, 0⟩ ↦cell c)
      $$ [Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc11 Hc12]
  · iframe Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc11 Hc12
  iapply (twp_dequePushBackTail hlen_x hlen_slot h_v h_x h_buf h_cap h_head h_len
      h_cond h_off h_sum h_slot h_elem_ptr h_new_len h_ret)
    $$ Hb_v_c Hb_x_sl Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbsum Hbslot Hbep Hbnl
      Hret_c Ha_sl Hslot
  iintro %cc' %coff' %csum' %cslot' %cep' %cnl'
    Hb_v_c Hb_x_sl Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbsum Hbslot Hbep Hbnl
    Hret_c Ha_sl Hslot
  ihave Hcs20 : ownUnitCells bs20
      $$ [Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hmid10 Hbsum Hbslot Hbep Hbnl]
  · icases Hmid10 with ⟨H2, H3, H4, H5, H6, H7, H8, H9, H11, H12⟩
    dsimp only [bs20, ownUnitCells]
    isplitl [Hbbuf]; · iexists _; iexact Hbbuf
    isplitl [Hbcap]; · iexists _; iexact Hbcap
    isplitl [Hbhead]; · iexists _; iexact Hbhead
    isplitl [Hblen]; · iexists _; iexact Hblen
    isplitl [Hbcond]; · iexists _; iexact Hbcond
    iframe H2 H3 H4 H5 H6 H7 H8 H9
    isplitl [Hboff]; · iexists _; iexact Hboff
    iframe H11 H12
    isplitl [Hbsum]; · iexists _; iexact Hbsum
    isplitl [Hbslot]; · iexists _; iexact Hbslot
    isplitl [Hbep]; · iexists _; iexact Hbep
    isplitl [Hbnl]; · iexists _; iexact Hbnl
    ipureintro; trivial
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply wp_callWrap_ret_pushFrame
    $$ Hb_v_sz Hb_v_c Hb_x_sz Hb_x_sl Hszs Hcs20 Hret_sz Hret_c
  iintro !>
  ihave Helem_x : VecLib.vecElemOwnAt τ I_T γt bi'
      (dequePushBackSlot cap' head' xs.length * τ.sizeof)
      (VecLib.elemToModel τ x_arg) $$ [Hslot Hown_x]
  · iapply (deque_ownVal_to_vecElemOwnAt hτ hp_x) $$ Hslot Hown_x
  ihave Hheap_out : dequeHeapOwn τ I_T γt (xs ++ [VecLib.elemToModel τ x_arg])
      [bi', cap', head'] $$ [Hclose Helem_x]
  · iapply Hclose $$ %(VecLib.elemToModel τ x_arg) Helem_x
  have hlen_app : (xs ++ [VecLib.elemToModel τ x_arg]).length = xs.length + 1 := by simp
  ihave Ha_out : a ↦slice dequeStackCells [bi', cap', head']
      (xs ++ [VecLib.elemToModel τ x_arg]).length $$ [Ha_sl]
  · rw [hlen_app]; iexact Ha_sl
  have hsp_out : dequeStackProp (xs ++ [VecLib.elemToModel τ x_arg]) [bi', cap', head'] :=
    ⟨hcap', hhead', by rw [hlen_app]; omega⟩
  iapply (dequePushBack_externFnBodySound_post hτ hadt hfd hsp_out hv_eq hshr_nil)
    $$ Haddr Ha_out Hheap_out Hwp

theorem dequePushFront_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hfind : lp.fnEnv name = some (dequePushFrontExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePushFrontExternOf τ name) := by
  refine externFnBodySound_binary_mut_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := dequePushFrontExternOf τ name)
    (fLean := dequePushFrontFnOf τ name) hfind
    (hnb₁ := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ)
    (hnb₀ := ValidVecElem.hasBorrows_vecDequeSpec hτ) (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs x_arg ℓ_pl v_in_llbc a vs_x v_x
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in hp_x
    calleeEnv b_v b_x localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  let I_T := LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ
  change List (VecLib.tyModel τ).LeanTy at xs
  rcases localBlocks' with _ | ⟨b_buf, _ | ⟨b_cap, _ | ⟨b_head, _ | ⟨b_len, _ |
    ⟨b_cond, _ | ⟨b_newCap, _ | ⟨b_allocSz, _ | ⟨b_newBuf, _ | ⟨b_n1, _ |
    ⟨b_srcBase, _ | ⟨b_dstBase, _ | ⟨b_cnt, _ | ⟨b_i, _ | ⟨b_off, _ |
    ⟨b_srcPtr, _ | ⟨b_dstPtr, _ | ⟨b_newHead, _ | ⟨b_elemPtr, _ |
    ⟨b_newLen, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  iintro _ _ #Haddr Hcells_v Hown_x Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs
  icases (deque_ownVal_length_of_plain hp_x) $$ Hown_x with ⟨%hlen_x, Hown_x⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hb_v_sl with Hb_v_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  let bs19 : List PL.BlockId :=
    [b_buf, b_cap, b_head, b_len, b_cond, b_newCap, b_allocSz, b_newBuf, b_n1,
     b_srcBase, b_dstBase, b_cnt, b_i, b_off, b_srcPtr, b_dstPtr,
     b_newHead, b_elemPtr, b_newLen]
  have hbots_elim19 := ownBlocks_unitBots_elim (GF := GF) bs19
  dsimp only [bs19, List.map] at hbots_elim19
  icases hbots_elim19 $$ Hlocs with ⟨Hszs, Hbots⟩
  irevert Hbots
  dsimp only [bs19, ownUnitBotCells]
  iintro ⟨Hbbuf, Hbcap, Hbhead, Hblen,
    Hc1, Hc2, Hc3, Hc4, Hc5, Hc6, Hc7, Hc8, Hc9, Hc10, Hc11, Hc12,
    Hbnh, Hbep, Hbnl, _⟩
  ihave Hscratch : dequeScratchCells b_cond b_newCap b_allocSz b_newBuf b_n1 b_srcBase b_dstBase
      b_cnt b_i b_off b_srcPtr b_dstPtr
      $$ [Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc10 Hc11 Hc12]
  · iapply dequeScratchCells_intro $$ Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc10 Hc11 Hc12
  have hfn_push : ∀ h_arg,
      dequePushFrontFnOf τ name (cast h_arg (xs, x_arg)) =
        .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
          (dequePushFrontSig_hasNonStaticMut τ name) rfl rfl
          (dequePushFrontSig_backOutDataTysAt hτ name)).symm
          ((), fun _ : Unit => ITree.ret (VecLib.elemToModel τ x_arg :: xs))) := by
    intro _
    erw [cast_eq]
    dsimp only [dequePushFrontFnOf, dequePushFrontCore]
    simp only [hτ, ↓reduceDIte]
    exact cast_itree_ret _ _
  irevert Hwp
  erw [hfn_push, wpWithFail_ret,
    wrapReturnData_oneRegion_any (dequePushFrontSigOf τ name).toSymbolicStub
      (dequePushFrontSig_hasNonStaticMut τ name) rfl (inTys := []) rfl
      (dequePushFrontSig_backOutDataTysAt hτ name)]
  dsimp only [dequePushFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.toDataVal]
  iintro Hwp
  icases (ownValCells_deque_elim hτ hadt hp_in) $$ Hcells_v with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  rw [show PL.Iris.toRuntimeStmt calleeEnv (.seq (dequeEnsureSparePL τ) (dequePushFrontTailPL τ)) =
      .seq (PL.Iris.toRuntimeStmt calleeEnv (dequeEnsureSparePL τ))
        (PL.Iris.toRuntimeStmt calleeEnv (dequePushFrontTailPL τ)) from rfl]
  pl_bind; iapply _root_.Iris.twp.to_wp
  iapply PL.Iris.twp_seq
  iapply (twp_dequeEnsureSpare hsp h_v h_buf h_cap h_head h_len h_cond h_new_cap
      h_alloc_sz h_new_buf h_n1 h_src_base h_dst_base h_cnt h_i h_off h_src_ptr h_dst_ptr)
    $$ Hb_v_c Hbbuf Hbcap Hbhead Hblen Hscratch Ha_sl Hheap
  iintro %bi' %cap' %head' %hb' Hb_v_c Hbbuf Hbcap Hbhead Hblen Hscratch Ha_sl Hheap
  rcases hb' with ⟨hcap', _hhead', hlt'⟩
  icases (dequeHeapOwn_pushFront_slot τ I_T γt hlt') $$ Hheap
    with ⟨%hnh_bounds, %slot_vs, %hlen_slot, Hslot, Hclose⟩
  rcases hnh_bounds with ⟨_, _, hnh_lt⟩
  icases dequeScratchCells_elim $$ Hscratch with
    ⟨⟨%c_cond, Hbcond⟩, Hc2, Hc3, Hc4, Hc5, Hc6, Hc7, Hc8, Hc9,
     ⟨%c_off, Hboff⟩, Hc11, Hc12⟩
  ihave Hmid10 :
      (∃ c, ⟨b_newCap, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_allocSz, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_newBuf, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_n1, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_srcBase, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_dstBase, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_cnt, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_i, 0⟩ ↦cell c) ∗
      (∃ c, ⟨b_srcPtr, 0⟩ ↦cell c) ∗ (∃ c, ⟨b_dstPtr, 0⟩ ↦cell c)
      $$ [Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc11 Hc12]
  · iframe Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc11 Hc12
  iapply (twp_dequePushFrontTail hcap' hlen_x hlen_slot h_v h_x h_buf h_cap h_head h_len
      h_cond h_off h_new_head h_elem_ptr h_new_len h_ret)
    $$ Hb_v_c Hb_x_sl Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbnh Hbep Hbnl
      Hret_c Ha_sl Hslot
  iintro %cc' %coff' %cnh' %cep' %cnl'
    Hb_v_c Hb_x_sl Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hbnh Hbep Hbnl
    Hret_c Ha_sl Hslot
  ihave Hcs19 : ownUnitCells bs19
      $$ [Hbbuf Hbcap Hbhead Hblen Hbcond Hboff Hmid10 Hbnh Hbep Hbnl]
  · icases Hmid10 with ⟨H2, H3, H4, H5, H6, H7, H8, H9, H11, H12⟩
    dsimp only [bs19, ownUnitCells]
    isplitl [Hbbuf]; · iexists _; iexact Hbbuf
    isplitl [Hbcap]; · iexists _; iexact Hbcap
    isplitl [Hbhead]; · iexists _; iexact Hbhead
    isplitl [Hblen]; · iexists _; iexact Hblen
    isplitl [Hbcond]; · iexists _; iexact Hbcond
    iframe H2 H3 H4 H5 H6 H7 H8 H9
    isplitl [Hboff]; · iexists _; iexact Hboff
    iframe H11 H12
    isplitl [Hbnh]; · iexists _; iexact Hbnh
    isplitl [Hbep]; · iexists _; iexact Hbep
    isplitl [Hbnl]; · iexists _; iexact Hbnl
    ipureintro; trivial
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply wp_callWrap_ret_pushFrame
    $$ Hb_v_sz Hb_v_c Hb_x_sz Hb_x_sl Hszs Hcs19 Hret_sz Hret_c
  iintro !>
  ihave Helem_x : VecLib.vecElemOwnAt τ I_T γt bi'
      (dequePushFrontHead cap' head' * τ.sizeof)
      (VecLib.elemToModel τ x_arg) $$ [Hslot Hown_x]
  · iapply (deque_ownVal_to_vecElemOwnAt hτ hp_x) $$ Hslot Hown_x
  ihave Hheap_out : dequeHeapOwn τ I_T γt (VecLib.elemToModel τ x_arg :: xs)
      [bi', cap', dequePushFrontHead cap' head'] $$ [Hclose Helem_x]
  · iapply Hclose $$ %(VecLib.elemToModel τ x_arg) Helem_x
  ihave Ha_out : a ↦slice dequeStackCells [bi', cap', dequePushFrontHead cap' head']
      (VecLib.elemToModel τ x_arg :: xs).length $$ [Ha_sl]
  · dsimp only [List.length]; iexact Ha_sl
  have hsp_out : dequeStackProp (VecLib.elemToModel τ x_arg :: xs)
      [bi', cap', dequePushFrontHead cap' head'] :=
    ⟨hcap', hnh_lt, by dsimp only [List.length]; omega⟩
  iapply (dequePushBack_externFnBodySound_post hτ hadt hfd hsp_out hv_eq hshr_nil)
    $$ Haddr Ha_out Hheap_out Hwp

/-! ### 10. `deque_swap` Soundness -/

theorem dequeSwap_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProg Eff} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hfind : lp.fnEnv name = some (dequeSwapExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
    ExternFnBodySound st (GF := GF) MSpecs lp (dequeSwapExternOf τ name) :=
  MemSwapLib.memSwapExternOf_externFnBodySound MSpecs (.adt (vecDequeSpec τ))
    (ValidVecElem.hasBorrows_llbc_vecDequeSpec hτ) hfind

theorem dequeSwap_externFnBodySound_empty {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE} (τ : LLBC.Ty) (hτ : VecLib.ValidVecElem τ = Bool.true)
    {name : String} (hfind : lp.fnEnv name = some (dequeSwapExternOf τ name).fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeSwapExternOf τ name) :=
  dequeSwap_externFnBodySound (fun _ => MagicSpecs.empty) τ hτ hfind

end Soundness

/-! ## Section 3: High-Level Unfolding Lemmas, `LinkedProgNested` Lift Helpers, & Smoke Checks -/

section ClientLemmasAndNestedLift

/-! ### 1. Client `@[simp]` Lemmas for `VecLib.elemToModel` / `VecLib.modelToElem` & `*FnOf` -/

@[simp] theorem elemToModel_bool (b : Bool) : VecLib.elemToModel .bool b = b := rfl
@[simp] theorem elemToModel_int (n : Int) : VecLib.elemToModel .int n = n := rfl
@[simp] theorem elemToModel_unit (u : Unit) : VecLib.elemToModel .unit u = () := rfl
@[simp] theorem elemToModel_pair (τ₀ τ₁ : LLBC.Ty)
    (p : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
         LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁)) :
    VecLib.elemToModel (.pair τ₀ τ₁) p =
      (VecLib.elemToModel τ₀ p.1, VecLib.elemToModel τ₁ p.2) := rfl
@[simp] theorem elemToModel_adt (s : LLBC.AdtSpec) (x : s.model.LeanTy) :
    VecLib.elemToModel (.adt s) x = x := rfl

@[simp] theorem modelToElem_bool (b : Bool) : VecLib.modelToElem .bool b = b := rfl
@[simp] theorem modelToElem_int (n : Int) : VecLib.modelToElem .int n = n := rfl
@[simp] theorem modelToElem_unit (u : Unit) : VecLib.modelToElem .unit u = () := rfl
@[simp] theorem modelToElem_pair (τ₀ τ₁ : LLBC.Ty)
    (p : (VecLib.tyModel τ₀).LeanTy × (VecLib.tyModel τ₁).LeanTy) :
    VecLib.modelToElem (.pair τ₀ τ₁) p =
      (VecLib.modelToElem τ₀ p.1, VecLib.modelToElem τ₁ p.2) := rfl
@[simp] theorem modelToElem_adt (s : LLBC.AdtSpec) (x : s.model.LeanTy) :
    VecLib.modelToElem (.adt s) x = x := rfl

theorem dequeNewFnOf_eq (τ : LLBC.Ty) (name : String) (u : Unit) :
    dequeNewFnOf τ name u =
      .ret (cast (UnsafeAutomation.eraseReturn_noRegions
        (fd := (dequeNewSigOf τ name).toSymbolicStub) (E := EmptyE) rfl).symm []) :=
  cast_itree_ret _ _

theorem dequeLenFnOf_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) (xs : List (VecLib.tyModel τ).LeanTy) :
    dequeLenFnOf τ name xs =
      .ret (cast (by rw [LLBCSharp.EraseReturn,
                         UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                           (dequeLenSig_noMut hτ name)]
                     rfl) (xs.length : Int)) := by
  dsimp only [dequeLenFnOf, dequeLenCore]; simp only [hτ, ↓reduceDIte]; exact cast_itree_ret _ _

theorem dequeIsEmptyFnOf_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) (xs : List (VecLib.tyModel τ).LeanTy) :
    dequeIsEmptyFnOf τ name xs =
      .ret (cast (by rw [LLBCSharp.EraseReturn,
                         UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                           (dequeIsEmptySig_noMut hτ name)]
                     rfl) xs.isEmpty) := by
  dsimp only [dequeIsEmptyFnOf, dequeIsEmptyCore]; simp only [hτ, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequePushBackFnOf_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String)
    (args : List (VecLib.tyModel τ).LeanTy × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :
    dequePushBackFnOf τ name args =
      .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
        (dequePushBackSig_hasNonStaticMut τ name) rfl rfl
        (dequePushBackSig_backOutDataTysAt hτ name)).symm
        ((), fun _ : Unit => ITree.ret (args.1 ++ [VecLib.elemToModel τ args.2]))) := by
  rcases args with ⟨xs, x⟩
  dsimp only [dequePushBackFnOf, dequePushBackCore]; simp only [hτ, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequePushFrontFnOf_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String)
    (args : List (VecLib.tyModel τ).LeanTy × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :
    dequePushFrontFnOf τ name args =
      .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
        (dequePushFrontSig_hasNonStaticMut τ name) rfl rfl
        (dequePushFrontSig_backOutDataTysAt hτ name)).symm
        ((), fun _ : Unit => ITree.ret (VecLib.elemToModel τ args.2 :: args.1))) := by
  rcases args with ⟨xs, x⟩
  dsimp only [dequePushFrontFnOf, dequePushFrontCore]; simp only [hτ, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequePopFrontFnOf_nil_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) :
    dequePopFrontFnOf τ name ([] : List (VecLib.tyModel τ).LeanTy) =
      .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
        (dequePopFrontSig_hasNonStaticMut τ name) rfl
        (dequePopFrontSig_retMutDataTysAt hτ name)
        (dequePopFrontSig_backOutDataTysAt hτ name)).symm
        ((Sum.inl () : Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
          fun _ : Unit => ITree.ret ([] : List (VecLib.tyModel τ).LeanTy))) := by
  dsimp only [dequePopFrontFnOf, dequePopFrontCore]; simp only [hτ, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequePopFrontFnOf_cons_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) (y : (VecLib.tyModel τ).LeanTy) (xs' : List (VecLib.tyModel τ).LeanTy) :
    dequePopFrontFnOf τ name (y :: xs') =
      .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
        (dequePopFrontSig_hasNonStaticMut τ name) rfl
        (dequePopFrontSig_retMutDataTysAt hτ name)
        (dequePopFrontSig_backOutDataTysAt hτ name)).symm
        (Sum.inr (VecLib.modelToElem τ y), fun _ : Unit => ITree.ret xs')) := by
  dsimp only [dequePopFrontFnOf, dequePopFrontCore]; simp only [hτ, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequePopBackFnOf_nil_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) :
    dequePopBackFnOf τ name ([] : List (VecLib.tyModel τ).LeanTy) =
      .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
        (dequePopBackSig_hasNonStaticMut τ name) rfl
        (dequePopBackSig_retMutDataTysAt hτ name)
        (dequePopBackSig_backOutDataTysAt hτ name)).symm
        ((Sum.inl () : Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)),
          fun _ : Unit => ITree.ret ([] : List (VecLib.tyModel τ).LeanTy))) := by
  dsimp only [dequePopBackFnOf, dequePopBackCore]; simp only [hτ, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequePopBackFnOf_ne_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) {xs : List (VecLib.tyModel τ).LeanTy} (hne : xs ≠ []) :
    dequePopBackFnOf τ name xs =
      .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
        (dequePopBackSig_hasNonStaticMut τ name) rfl
        (dequePopBackSig_retMutDataTysAt hτ name)
        (dequePopBackSig_backOutDataTysAt hτ name)).symm
        (Sum.inr (VecLib.modelToElem τ (xs.getLast hne)),
          fun _ : Unit => ITree.ret xs.dropLast)) := by
  dsimp only [dequePopBackFnOf, dequePopBackCore]; simp only [hτ, hne, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequeClearFnOf_eq {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) (xs : List (VecLib.tyModel τ).LeanTy) :
    dequeClearFnOf τ name xs =
      .ret (cast (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
        (dequeClearSig_hasNonStaticMut τ name) rfl rfl
        (dequeClearSig_backOutDataTysAt hτ name)).symm
        ((), fun _ : Unit => ITree.ret ([] : List (VecLib.tyModel τ).LeanTy))) := by
  dsimp only [dequeClearFnOf, dequeClearCore]; simp only [hτ, ↓reduceDIte]
  exact cast_itree_ret _ _

theorem dequeFreeFnOf_eq (τ : LLBC.Ty) (name : String) (xs : List (VecLib.tyModel τ).LeanTy) :
    dequeFreeFnOf τ name xs =
      .ret (cast (UnsafeAutomation.eraseReturn_noRegions
        (fd := (dequeFreeSigOf τ name).toSymbolicStub) (E := EmptyE) rfl).symm ()) :=
  cast_itree_ret _ _

/-! ### 2. Stage 1b `LinkedProgNested` Lift Helpers (`isFlatWF`, `toNested`, `ExternFnBodySoundNested`) -/

private theorem deque_ty_allRegions_of_hasBorrows_false :
    ∀ {σ : LLBCSharp.Ty}, σ.hasBorrows = Bool.false → σ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, deque_ty_allRegions_of_hasBorrows_false h.1,
      deque_ty_allRegions_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simpa [LLBCSharp.Ty.allRegions] using deque_ty_allRegions_of_hasBorrows_false h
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

private theorem deque_ty_nonStaticRegions {σ : LLBCSharp.Ty} (h : σ.hasBorrows = Bool.false) :
    σ.nonStaticRegions = [] := by
  simp [LLBCSharp.Ty.nonStaticRegions, deque_ty_allRegions_of_hasBorrows_false h]

private theorem deque_ty_hasSelfNestedMut {σ : LLBCSharp.Ty} (h : σ.hasBorrows = Bool.false) :
    σ.hasSelfNestedMut = Bool.false := by
  induction σ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ _ _ | refMut _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih₀ h.1, ih₁ h.2]

private theorem deque_ty_collectNested (ρ : LLBC.RegionVar) {σ : LLBCSharp.Ty}
    (h : σ.hasBorrows = Bool.false) : σ.collectNestedOuterRegions ρ = [] := by
  induction σ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ _ _ | refMut _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]

private theorem deque_ref_flat {ρ : LLBC.RegionVar} (hρ : ρ ≠ LLBCSharp.staticRegion)
    {σ : LLBCSharp.Ty} (h : σ.hasBorrows = Bool.false) :
    (LLBCSharp.Ty.ref ρ σ).staticShapeOk = Bool.true ∧
    (LLBCSharp.Ty.ref ρ σ).nonStaticRegions = [ρ] ∧
    (LLBCSharp.Ty.ref ρ σ).hasSelfNestedMut = Bool.false ∧
    ∀ r, (LLBCSharp.Ty.ref ρ σ).collectNestedOuterRegions r = [] :=
  ⟨by simp [LLBCSharp.Ty.staticShapeOk, hρ, LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false _ h,
        LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false h],
   by simp [LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Ty.allRegions,
        deque_ty_allRegions_of_hasBorrows_false h, hρ],
   deque_ty_hasSelfNestedMut (σ := σ) h,
   fun r => deque_ty_collectNested r (σ := σ) h⟩

private theorem deque_refMut_flat {ρ : LLBC.RegionVar} (hρ : ρ ≠ LLBCSharp.staticRegion)
    {σ : LLBCSharp.Ty} (h : σ.hasBorrows = Bool.false) :
    (LLBCSharp.Ty.refMut ρ σ).staticShapeOk = Bool.true ∧
    (LLBCSharp.Ty.refMut ρ σ).nonStaticRegions = [ρ] ∧
    (LLBCSharp.Ty.refMut ρ σ).hasSelfNestedMut = Bool.false ∧
    ∀ r, (LLBCSharp.Ty.refMut ρ σ).collectNestedOuterRegions r = [] :=
  ⟨by simp [LLBCSharp.Ty.staticShapeOk, hρ, LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false _ h,
        LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false h],
   by simp [LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Ty.allRegions,
        deque_ty_allRegions_of_hasBorrows_false h, hρ],
   by simp [LLBCSharp.Ty.hasSelfNestedMut, h, deque_ty_hasSelfNestedMut h],
   fun r => by simp [LLBCSharp.Ty.collectNestedOuterRegions, h, deque_ty_collectNested r h]⟩

private theorem hasBorrows_adt_vecDequeSpec {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) :
    (LLBCSharp.Ty.adt (vecDequeSpec τ)).hasBorrows = Bool.false :=
  ValidVecElem.hasBorrows_vecDequeSpec hτ

theorem dequeNew_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_new") : (dequeNewExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecDequeSpec hτ
  dsimp only [ExternFun.isFlatWF, dequeNewExternOf, ExternFun.ofFnLean, dequeNewSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk, LLBCSharp.toSymbolicTy]
  simp [LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hv, deque_ty_nonStaticRegions hv,
    deque_ty_hasSelfNestedMut hv]

private theorem deque_unary_ref0_isFlatWF {τ ret : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hret : (LLBCSharp.toSymbolicTy ret).hasBorrows = Bool.false) (ef : ExternFun EmptyE)
    (hsig : ef.sig =
      { name := ef.sig.name, regions := [0]
        params := [("v", .ref 0 (.adt (vecDequeSpec τ)))], retTy := ret, emitBack := Bool.false }) :
    ef.isFlatWF = Bool.true := by
  have hr := deque_ref_flat (ρ := 0) (by decide) (hasBorrows_adt_vecDequeSpec hτ)
  dsimp only [ExternFun.isFlatWF]; rw [hsig]
  dsimp only [LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2 0, LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hret,
    deque_ty_nonStaticRegions hret, deque_ty_hasSelfNestedMut hret, deque_ty_collectNested 0 hret]

private theorem deque_unary_refMut0_isFlatWF {τ ret : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true)
    (hret : (LLBCSharp.toSymbolicTy ret).hasBorrows = Bool.false) (ef : ExternFun EmptyE)
    (hsig : ef.sig =
      { name := ef.sig.name, regions := [0]
        params := [("v", .refMut 0 (.adt (vecDequeSpec τ)))], retTy := ret, emitBack := Bool.false }) :
    ef.isFlatWF = Bool.true := by
  have hr := deque_refMut_flat (ρ := 0) (by decide) (hasBorrows_adt_vecDequeSpec hτ)
  dsimp only [ExternFun.isFlatWF]; rw [hsig]
  dsimp only [LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Stmt.staticShapeOk]
  simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2 0, LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hret,
    deque_ty_nonStaticRegions hret, deque_ty_hasSelfNestedMut hret, deque_ty_collectNested 0 hret]

theorem dequeLen_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_len") : (dequeLenExternOf τ name).isFlatWF = Bool.true :=
  deque_unary_ref0_isFlatWF (ret := .int) hτ rfl _ rfl

theorem dequeIsEmpty_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_is_empty") : (dequeIsEmptyExternOf τ name).isFlatWF = Bool.true :=
  deque_unary_ref0_isFlatWF (ret := .bool) hτ rfl _ rfl

theorem dequePushBack_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_push_back") : (dequePushBackExternOf τ name).isFlatWF = Bool.true := by
  have hr := deque_refMut_flat (ρ := 0) (by decide) (hasBorrows_adt_vecDequeSpec hτ)
  have he := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ
  have hu : LLBCSharp.Ty.unit.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, dequePushBackExternOf, ExternFun.ofFnLean, dequePushBackSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut, LLBCSharp.Stmt.staticShapeOk]
  simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2 0, LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false he,
    deque_ty_nonStaticRegions he, deque_ty_hasSelfNestedMut he, deque_ty_collectNested 0 he,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hu, deque_ty_nonStaticRegions hu,
    deque_ty_hasSelfNestedMut hu, deque_ty_collectNested 0 hu]

theorem dequePushFront_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_push_front") : (dequePushFrontExternOf τ name).isFlatWF = Bool.true :=
  dequePushBack_isFlatWF hτ name

theorem dequePopFront_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_pop_front") : (dequePopFrontExternOf τ name).isFlatWF = Bool.true :=
  deque_unary_refMut0_isFlatWF (ret := .sum .unit τ) hτ
    (by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ]) _ rfl

theorem dequePopBack_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_pop_back") : (dequePopBackExternOf τ name).isFlatWF = Bool.true :=
  dequePopFront_isFlatWF hτ name

theorem dequeClear_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_clear") : (dequeClearExternOf τ name).isFlatWF = Bool.true :=
  deque_unary_refMut0_isFlatWF (ret := .unit) hτ rfl _ rfl

theorem dequeFree_isFlatWF {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_free") : (dequeFreeExternOf τ name).isFlatWF = Bool.true := by
  have hv := hasBorrows_adt_vecDequeSpec hτ
  have hu : LLBCSharp.Ty.unit.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, dequeFreeExternOf, ExternFun.ofFnLean, dequeFreeSigOf,
    LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter, List.any, List.all,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut, LLBCSharp.Stmt.staticShapeOk]
  simp [LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hv, deque_ty_nonStaticRegions hv,
    deque_ty_hasSelfNestedMut hv, LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hu,
    deque_ty_nonStaticRegions hu, deque_ty_hasSelfNestedMut hu]

theorem dequeSwap_isFlatWF {Eff : LeanDev.ITree.Effect}
    {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_swap") :
    (dequeSwapExternOf (Eff := Eff) τ name).isFlatWF = Bool.true := by
  have hr0 := deque_refMut_flat (ρ := 0) (by decide) (hasBorrows_adt_vecDequeSpec hτ)
  have hr1 := deque_refMut_flat (ρ := 1) (by decide) (hasBorrows_adt_vecDequeSpec hτ)
  have hu : LLBCSharp.Ty.unit.hasBorrows = Bool.false := rfl
  dsimp only [ExternFun.isFlatWF, dequeSwapExternOf, MemSwapLib.memSwapExternOf,
    MemSwapLib.memSwapSigOf, LLBC.FunSig.toSymbolicStub, List.map, List.flatMap, List.filter,
    List.any, List.all, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.hasSelfNestedMut, LLBCSharp.Stmt.staticShapeOk]
  simp [hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2 0, hr0.2.2.2 1,
    hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2 0, hr1.2.2.2 1,
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hu, deque_ty_nonStaticRegions hu,
    deque_ty_hasSelfNestedMut hu, deque_ty_collectNested 0 hu, deque_ty_collectNested 1 hu,
    LLBCSharp.staticRegion]

theorem dequeNew_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_new") : (dequeNewExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequeNew_wellFormed τ name) (dequeNew_isFlatWF hτ name)
theorem dequeLen_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_len") : (dequeLenExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequeLen_wellFormed τ name) (dequeLen_isFlatWF hτ name)
theorem dequeIsEmpty_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_is_empty") : (dequeIsEmptyExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequeIsEmpty_wellFormed τ name) (dequeIsEmpty_isFlatWF hτ name)
theorem dequePushBack_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_push_back") : (dequePushBackExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequePushBack_wellFormed τ name) (dequePushBack_isFlatWF hτ name)
theorem dequePushFront_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_push_front") : (dequePushFrontExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequePushFront_wellFormed τ name) (dequePushFront_isFlatWF hτ name)
theorem dequePopFront_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_pop_front") : (dequePopFrontExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequePopFront_wellFormed τ name) (dequePopFront_isFlatWF hτ name)
theorem dequePopBack_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_pop_back") : (dequePopBackExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequePopBack_wellFormed τ name) (dequePopBack_isFlatWF hτ name)
theorem dequeClear_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_clear") : (dequeClearExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequeClear_wellFormed τ name) (dequeClear_isFlatWF hτ name)
theorem dequeFree_toNested_wellFormed {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String := "deque_free") : (dequeFreeExternOf τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequeFree_wellFormed τ name) (dequeFree_isFlatWF hτ name)
theorem dequeSwap_toNested_wellFormed {Eff : LeanDev.ITree.Effect} {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) (name : String := "deque_swap") :
    (dequeSwapExternOf (Eff := Eff) τ name).toNested.WellFormed :=
  ExternFun.toNested_wellFormed (dequeSwap_wellFormed τ name) (dequeSwap_isFlatWF hτ name)

theorem dequeNew_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequeNewExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeNewExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequeNew_isFlatWF hτ name) hnodup hmem
    (dequeNew_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequeNewSigOf]))

theorem dequeLen_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequeLenExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeLenExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequeLen_isFlatWF hτ name) hnodup hmem
    (dequeLen_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequeLenSigOf]))

theorem dequeIsEmpty_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequeIsEmptyExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeIsEmptyExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequeIsEmpty_isFlatWF hτ name) hnodup hmem
    (dequeIsEmpty_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequeIsEmptySigOf]))

theorem dequePushBack_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequePushBackExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePushBackExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequePushBack_isFlatWF hτ name) hnodup hmem
    (dequePushBack_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequePushBackSigOf]))

theorem dequePushFront_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequePushFrontExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePushFrontExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequePushFront_isFlatWF hτ name) hnodup hmem
    (dequePushFront_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequePushFrontSigOf]))

theorem dequePopFront_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequePopFrontExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePopFrontExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequePopFront_isFlatWF hτ name) hnodup hmem
    (dequePopFront_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequePopFrontSigOf]))

theorem dequePopBack_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequePopBackExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequePopBackExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequePopBack_isFlatWF hτ name) hnodup hmem
    (dequePopBack_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequePopBackSigOf]))

theorem dequeClear_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequeClearExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeClearExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequeClear_isFlatWF hτ name) hnodup hmem
    (dequeClear_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequeClearSigOf]))

theorem dequeFree_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {lp : LinkedProgNested EmptyE} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hadt : HasVecDequeAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequeFreeExternOf τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF))
      lp (dequeFreeExternOf τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequeFree_isFlatWF hτ name) hnodup hmem
    (dequeFree_externFnBodySound τ hτ hadt
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequeFreeSigOf]))

theorem dequeSwap_externFnBodySoundNested {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff) {lp : LinkedProgNested Eff} (τ : LLBC.Ty)
    (hτ : VecLib.ValidVecElem τ = Bool.true) {name : String}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hmem : (dequeSwapExternOf (Eff := Eff) τ name).toNested ∈ lp.externFuns) :
    ExternFnBodySoundNested st MSpecs lp (dequeSwapExternOf (Eff := Eff) τ name).toNested :=
  externFnBodySound_toNested_leaf_of_mem (dequeSwap_isFlatWF hτ name) hnodup hmem
    (dequeSwap_externFnBodySound MSpecs τ hτ
      (by simp [LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv, dequeSwapExternOf,
            MemSwapLib.memSwapExternOf, MemSwapLib.memSwapSigOf]))

/-! ### 3. Concrete & Nested Smoke Checks (`Int`, `Int × (Int × Int)`, `Vec<VecDeque<Int>>`, `VecDeque<Vec<Int>>`) -/

theorem validVecElem_deque_int_check :
    VecLib.ValidVecElem (.adt (vecDequeSpec .int)) = Bool.true := rfl
theorem validVecElem_triple_int_check :
    VecLib.ValidVecElem (.pair .int (.pair .int .int)) = Bool.true := rfl
theorem validVecElem_vec_in_deque_check :
    VecLib.ValidVecElem (.adt (VecLib.vecSpec .int)) = Bool.true := rfl
theorem validVecElem_nested_deque_check :
    VecLib.ValidVecElem (.adt (vecDequeSpec (.adt (vecDequeSpec (.pair .int .bool))))) = Bool.true := rfl

theorem eraseTy_deque_int_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (vecDequeSpec .int))) = List Int := rfl
theorem eraseTy_deque_triple_int_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (vecDequeSpec (.pair .int (.pair .int .int))))) =
      List (Int × (Int × Int)) := rfl
theorem eraseTy_vec_of_deque_int_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (VecLib.vecSpec (.adt (vecDequeSpec .int))))) =
      List (List Int) := rfl
theorem eraseTy_deque_of_vec_int_defeq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy (.adt (vecDequeSpec (.adt (VecLib.vecSpec .int))))) =
      List (List Int) := rfl

end ClientLemmasAndNestedLift

end LeanDev.LLBC.VecDequeLib
