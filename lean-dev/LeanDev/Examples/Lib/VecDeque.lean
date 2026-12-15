import LeanDev.Examples.Lib.Vec
import LeanDev.Examples.Lib.MemSwap

/-!
# Type-Parametric Unsafe Circular Ring-Buffer Library `VecDeque<τ>` (`LeanDev/Examples/Lib/VecDeque.lean`)

Reusable, genuinely type-parametric low-level `PL` double-ended circular ring buffer `VecDeque<τ>`
over pure `EmptyE` (`GF = LLBC.Iris.LLBCS`, zero `SpecE`, zero extra ghost functors):
- **Reused element codecs from `VecLib`**: `VecLib.tyModel`, `VecLib.ValidVecElem`,
  `VecLib.elemToModel`, `VecLib.modelToElem`, `VecLib.elemDataVal`, `VecLib.OwnCanonValTy`,
  `VecLib.ShrCanonValTy`, `VecLib.mkShrVal`, `VecLib.shrValAux`, `VecLib.encodeVecShrAux`,
  `VecLib.decodeVecShrAux`, `VecLib.vecElemOwnAt`, `VecLib.vecElemsOwnAt`,
  `VecLib.vecElemShrAt`, and `VecLib.vecElemsShrAt`.
- **Open `vecDequeSpec` & 2-Segment Contiguous Ring-Buffer Heap Invariant**:
  4 stack cells `[buf_ptr, cap, head, len]` (`szMinusOne = 3`, `sizeof = 4`),
  `dequeHeapOwn` / `dequeHeapShr` avoiding all per-slot modular permutations,
  `vecDequeSemAdtEntry`, `HasVecDequeAdtEnv`, `vecDequeAdtEnv`, and combined
  `vecAndDequeAdtEnv` (`HasVecAdtEnv` + `HasVecDequeAdtEnv`).
- **10 Parametric Externs (`name : String`-customizable)**:
  `dequeNewExternOf`, `dequeLenExternOf`, `dequeIsEmptyExternOf`,
  `dequePushBackExternOf`, `dequePushFrontExternOf`, `dequePopFrontExternOf`,
  `dequePopBackExternOf`, `dequeClearExternOf`, `dequeFreeExternOf`, and
  `dequeSwapExternOf` (wrapping `MemSwapLib.memSwapExternOf`), with shared
  `dequeEnsureSparePL`, `WellFormed` proofs, and low-level `PL` body WPs.
-/

namespace LeanDev.LLBC.VecDequeLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `vecDequeSpec`, 2-Segment Ring-Buffer Invariant, & Combined `vecAndDequeAdtEnv` -/

section OpenAdt

/-- Open `LLBC.AdtSpec` for `VecDeque<τ>`: 4 stack cells `[buf_ptr, cap, head, len]`
    (`szMinusOne = 3`, `sizeof = 4`), logical host model `.list (VecLib.tyModel τ)`,
    and `Freeze + Send + Sync`. -/
@[reducible] def vecDequeSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "VecDeque" (.cons τ .nil) 3 (.list (VecLib.tyModel τ))
    { isFreeze := Bool.true, isSend := Bool.true, isSync := Bool.true }

@[simp]
theorem ValidVecElem_vecDequeSpec (τ : LLBC.Ty) :
    VecLib.ValidVecElem (.adt (vecDequeSpec τ)) = VecLib.ValidVecElem τ := by
  simp [vecDequeSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.flags]

theorem ValidVecElem.hasBorrows_vecDequeSpec {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) :
    (LLBCSharp.toSymbolicTy (.adt (vecDequeSpec τ))).hasBorrows = Bool.false :=
  VecLib.ValidVecElem.hasBorrows_toSymbolicTy (by rwa [ValidVecElem_vecDequeSpec])

theorem ValidVecElem.hasBorrows_llbc_vecDequeSpec {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) :
    (LLBC.Ty.adt (vecDequeSpec τ)).hasBorrows = Bool.false :=
  VecLib.ValidVecElem.hasBorrows_false (by rwa [ValidVecElem_vecDequeSpec])

def dequeStackCell0 : List Nat → PL.Cell
  | [bi, _, _] => .ptr ⟨bi, 0⟩
  | _ => .lit (.int 0)

def dequeStackCell1 : List Nat → PL.Cell
  | [_, cap, _] => .lit (.int (cap : Int))
  | _ => .lit (.int 0)

def dequeStackCell2 : List Nat → PL.Cell
  | [_, _, head] => .lit (.int (head : Int))
  | _ => .lit (.int 0)

def dequeStackCells (ptrs : List Nat) (len : Nat) : PL.PLVal :=
  [dequeStackCell0 ptrs, dequeStackCell1 ptrs, dequeStackCell2 ptrs, .lit (.int (len : Int))]

def dequeStackProp {α : Type} (xs : List α) : List Nat → Prop
  | [] => xs = []
  | [_, cap, head] => 1 ≤ cap ∧ head < cap ∧ xs.length ≤ cap
  | _ => False

/-- 2-segment contiguous ring-buffer owned heap invariant for `VecDeque<τ>`. -/
def dequeHeapOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (xs : List (VecLib.tyModel τ).LeanTy) (ptrs : List Nat) : IProp GF :=
  match ptrs with
  | [] => iprop(⌜xs = []⌝)
  | [bi, cap, head] =>
    let n₁ := cap - head
    iprop(⌜1 ≤ cap ∧ head < cap ∧ xs.length ≤ cap⌝ ∗
      (bi ↦sz (cap * τ.sizeof)) ∗
      if head + xs.length ≤ cap then
        (∃ spareL, ⌜spareL.length = head * τ.sizeof⌝ ∗ (⟨bi, 0⟩ ↦slice spareL)) ∗
        VecLib.vecElemsOwnAt τ I_T γt bi (head * τ.sizeof) xs ∗
        (∃ spareR, ⌜spareR.length = (cap - (head + xs.length)) * τ.sizeof⌝ ∗
          (⟨bi, (head + xs.length) * τ.sizeof⟩ ↦slice spareR))
      else
        VecLib.vecElemsOwnAt τ I_T γt bi 0 (xs.drop n₁) ∗
        (∃ spareM, ⌜spareM.length = (head - (xs.length - n₁)) * τ.sizeof⌝ ∗
          (⟨bi, (xs.length - n₁) * τ.sizeof⟩ ↦slice spareM)) ∗
        VecLib.vecElemsOwnAt τ I_T γt bi (head * τ.sizeof) (xs.take n₁))
  | _ => iprop(False)

/-- 2-segment contiguous ring-buffer shared heap invariant for `&VecDeque<τ>`. -/
def dequeHeapShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (q : Qp) (xs : List (VecLib.tyModel τ).LeanTy)
    (ptrs : List Nat) (auxs : List LLBC.ModelVal) : IProp GF :=
  match ptrs with
  | [] => iprop(⌜xs = [] ∧ auxs = []⌝)
  | [bi, cap, head] =>
    let n₁ := cap - head
    iprop(⌜1 ≤ cap ∧ head < cap ∧ xs.length ≤ cap ∧ auxs.length = xs.length⌝ ∗
      (bi ↦sz{.own q} (cap * τ.sizeof)) ∗
      if head + xs.length ≤ cap then
        (∃ spareL, ⌜spareL.length = head * τ.sizeof⌝ ∗ (⟨bi, 0⟩ ↦slice{.own q} spareL)) ∗
        VecLib.vecElemsShrAt τ I_T γt q bi (head * τ.sizeof) xs auxs ∗
        (∃ spareR, ⌜spareR.length = (cap - (head + xs.length)) * τ.sizeof⌝ ∗
          (⟨bi, (head + xs.length) * τ.sizeof⟩ ↦slice{.own q} spareR))
      else
        VecLib.vecElemsShrAt τ I_T γt q bi 0 (xs.drop n₁) (auxs.drop n₁) ∗
        (∃ spareM, ⌜spareM.length = (head - (xs.length - n₁)) * τ.sizeof⌝ ∗
          (⟨bi, (xs.length - n₁) * τ.sizeof⟩ ↦slice{.own q} spareM)) ∗
        VecLib.vecElemsShrAt τ I_T γt q bi (head * τ.sizeof) (xs.take n₁) (auxs.take n₁))
  | _ => iprop(False)

instance instTimelessDequeHeapOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (xs : List (VecLib.tyModel τ).LeanTy) (ptrs : List Nat) :
    BI.Timeless (PROP := IProp GF) (dequeHeapOwn τ I_T γt xs ptrs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · dsimp only [dequeHeapOwn]; infer_instance
  · dsimp only [dequeHeapOwn]; infer_instance
  · dsimp only [dequeHeapOwn]; infer_instance
  · dsimp only [dequeHeapOwn]
    by_cases hw : head + xs.length ≤ cap <;> simp only [hw, ↓reduceIte] <;> infer_instance
  · dsimp only [dequeHeapOwn]; infer_instance

instance instFractionalDequeHeapShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (xs : List (VecLib.tyModel τ).LeanTy) (ptrs : List Nat) (auxs : List LLBC.ModelVal) :
    Fractional (PROP := IProp GF) (fun q => dequeHeapShr τ I_T γt q xs ptrs auxs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · dsimp only [dequeHeapShr]; infer_instance
  · exact ⟨fun _ _ => ⟨by dsimp [dequeHeapShr]; iintro H; iexfalso; iexact H,
                       by dsimp [dequeHeapShr]; iintro ⟨H, _⟩; iexact H⟩⟩
  · exact ⟨fun _ _ => ⟨by dsimp [dequeHeapShr]; iintro H; iexfalso; iexact H,
                       by dsimp [dequeHeapShr]; iintro ⟨H, _⟩; iexact H⟩⟩
  · dsimp only [dequeHeapShr]
    by_cases hw : head + xs.length ≤ cap
    · simp only [hw, ↓reduceIte]
      refine ⟨fun p q => ⟨?_, ?_⟩⟩
      · iintro ⟨%hp, Hsz, HspL, Hel, HspR⟩
        icases (PL.Iris.instFractionalBlockSize bi (cap * τ.sizeof)).fractional p q |>.mp $$ Hsz
          with ⟨Hsz1, Hsz2⟩
        icases (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, 0⟩ (head * τ.sizeof)).fractional p q |>.mp
          $$ HspL with ⟨HspL1, HspL2⟩
        icases (VecLib.instFractionalVecElemsShrAt τ I_T γt bi xs auxs (head * τ.sizeof)).fractional p q |>.mp
          $$ Hel with ⟨Hel1, Hel2⟩
        icases (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, (head + xs.length) * τ.sizeof⟩
            ((cap - (head + xs.length)) * τ.sizeof)).fractional p q |>.mp
          $$ HspR with ⟨HspR1, HspR2⟩
        isplitl [Hsz1 HspL1 Hel1 HspR1]
        · isplit; · ipureintro; exact hp
          iframe Hsz1 HspL1 Hel1 HspR1
        · isplit; · ipureintro; exact hp
          iframe Hsz2 HspL2 Hel2 HspR2
      · iintro ⟨⟨%hp, Hsz1, HspL1, Hel1, HspR1⟩, ⟨_, Hsz2, HspL2, Hel2, HspR2⟩⟩
        isplit; · ipureintro; exact hp
        isplitl [Hsz1 Hsz2]
        · iapply (PL.Iris.instFractionalBlockSize bi (cap * τ.sizeof)).fractional p q |>.mpr
          iframe Hsz1 Hsz2
        isplitl [HspL1 HspL2]
        · iapply (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, 0⟩ (head * τ.sizeof)).fractional p q |>.mpr
          iframe HspL1 HspL2
        isplitl [Hel1 Hel2]
        · iapply (VecLib.instFractionalVecElemsShrAt τ I_T γt bi xs auxs (head * τ.sizeof)).fractional p q |>.mpr
          iframe Hel1 Hel2
        · iapply (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, (head + xs.length) * τ.sizeof⟩
              ((cap - (head + xs.length)) * τ.sizeof)).fractional p q |>.mpr
          iframe HspR1 HspR2
    · simp only [hw, ↓reduceIte]
      refine ⟨fun p q => ⟨?_, ?_⟩⟩
      · iintro ⟨%hp, Hsz, HelL, HspM, HelR⟩
        icases (PL.Iris.instFractionalBlockSize bi (cap * τ.sizeof)).fractional p q |>.mp $$ Hsz
          with ⟨Hsz1, Hsz2⟩
        icases (VecLib.instFractionalVecElemsShrAt τ I_T γt bi (xs.drop (cap - head))
            (auxs.drop (cap - head)) 0).fractional p q |>.mp $$ HelL with ⟨HelL1, HelL2⟩
        icases (LLBC.Iris.fractional_sized_slice (GF := GF)
            ⟨bi, (xs.length - (cap - head)) * τ.sizeof⟩
            ((head - (xs.length - (cap - head))) * τ.sizeof)).fractional p q |>.mp
          $$ HspM with ⟨HspM1, HspM2⟩
        icases (VecLib.instFractionalVecElemsShrAt τ I_T γt bi (xs.take (cap - head))
            (auxs.take (cap - head)) (head * τ.sizeof)).fractional p q |>.mp
          $$ HelR with ⟨HelR1, HelR2⟩
        isplitl [Hsz1 HelL1 HspM1 HelR1]
        · isplit; · ipureintro; exact hp
          iframe Hsz1 HelL1 HspM1 HelR1
        · isplit; · ipureintro; exact hp
          iframe Hsz2 HelL2 HspM2 HelR2
      · iintro ⟨⟨%hp, Hsz1, HelL1, HspM1, HelR1⟩, ⟨_, Hsz2, HelL2, HspM2, HelR2⟩⟩
        isplit; · ipureintro; exact hp
        isplitl [Hsz1 Hsz2]
        · iapply (PL.Iris.instFractionalBlockSize bi (cap * τ.sizeof)).fractional p q |>.mpr
          iframe Hsz1 Hsz2
        isplitl [HelL1 HelL2]
        · iapply (VecLib.instFractionalVecElemsShrAt τ I_T γt bi (xs.drop (cap - head))
              (auxs.drop (cap - head)) 0).fractional p q |>.mpr
          iframe HelL1 HelL2
        isplitl [HspM1 HspM2]
        · iapply (LLBC.Iris.fractional_sized_slice (GF := GF)
              ⟨bi, (xs.length - (cap - head)) * τ.sizeof⟩
              ((head - (xs.length - (cap - head))) * τ.sizeof)).fractional p q |>.mpr
          iframe HspM1 HspM2
        · iapply (VecLib.instFractionalVecElemsShrAt τ I_T γt bi (xs.take (cap - head))
              (auxs.take (cap - head)) (head * τ.sizeof)).fractional p q |>.mpr
          iframe HelR1 HelR2
  · exact ⟨fun _ _ => ⟨by dsimp [dequeHeapShr]; iintro H; iexfalso; iexact H,
                       by dsimp [dequeHeapShr]; iintro ⟨H, _⟩; iexact H⟩⟩

private theorem dequeElemsOwnAt_share {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    {E : CoPset} {γt : LLBC.ThreadId} {bi : PL.BlockId} :
    ∀ (xs : List (VecLib.tyModel τ).LeanTy) (off : Nat),
      ⊢@{IProp GF} VecLib.vecElemsOwnAt τ I_T γt bi off xs ={E}=∗
        ∃ auxs : List LLBC.ModelVal,
          ⌜auxs.length = xs.length⌝ ∗ VecLib.vecElemsShrAt τ I_T γt 1 bi off xs auxs := by
  intro xs
  induction xs with
  | nil =>
    intro off; iintro _; imodintro; iexists []
    dsimp only [VecLib.vecElemsShrAt, List.length]; ipureintro; exact ⟨rfl, trivial⟩
  | cons x xs ih =>
    intro off
    dsimp only [VecLib.vecElemsOwnAt]
    unfold VecLib.vecElemOwnAt
    iintro ⟨⟨%v, %vs, ⟨%ho, _⟩, Hsl, Hown⟩, Htl⟩
    imod I_T.share $$ [Hsl Hown] with ⟨%u, %hrel, Hshr⟩
    · iframe Hsl Hown
    imod (ih (off + τ.sizeof)) $$ Htl with ⟨%auxs, %hlen_auxs, Hshr_tl⟩
    imodintro
    iexists (VecLib.shrValAux u :: auxs)
    dsimp only [VecLib.vecElemsShrAt, List.length]
    isplitl []
    · ipureintro; omega
    isplitl [Hshr]
    · unfold VecLib.vecElemShrAt
      rw [VecLib.mkShrVal_shrValAux (ho.shrCanon_of_shareRel hrel)]
      iexact Hshr
    · iexact Hshr_tl

private theorem dequeElemsShrAt_unshare {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    {E : CoPset} {γt : LLBC.ThreadId} {bi : PL.BlockId} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    ∀ (xs : List (VecLib.tyModel τ).LeanTy) (auxs : List LLBC.ModelVal) (off : Nat),
      ⊢@{IProp GF} VecLib.vecElemsShrAt τ I_T γt 1 bi off xs auxs ={E}=∗
        VecLib.vecElemsOwnAt τ I_T γt bi off xs := by
  intro xs
  induction xs with
  | nil =>
    intro auxs off
    cases auxs with
    | nil => iintro _; imodintro; dsimp only [VecLib.vecElemsOwnAt]; ipureintro; trivial
    | cons _ _ => dsimp only [VecLib.vecElemsShrAt]; iintro H; iexfalso; iexact H
  | cons x xs ih =>
    intro auxs off
    cases auxs with
    | nil => dsimp only [VecLib.vecElemsShrAt]; iintro H; iexfalso; iexact H
    | cons aux auxs =>
      dsimp only [VecLib.vecElemsShrAt]
      unfold VecLib.vecElemShrAt
      cases hmk : VecLib.mkShrVal τ (VecLib.elemDataVal τ x) aux with
      | none => iintro ⟨H, _⟩; iexfalso; iexact H
      | some u =>
        iintro ⟨Hshr, Htl⟩
        imod (I_T.unshare hsub) $$ Hshr with ⟨%v_own, %vs', %hwf, Hsl, Hown⟩
        icases (BI.persistent_entails_left (I_T.own_wf γt v_own vs')) $$ Hown
          with ⟨Hown, %hlen_v, -⟩
        have ho : VecLib.OwnCanonValTy τ v_own (VecLib.elemDataVal τ x) :=
          (VecLib.mkShrVal_sound hmk).ownCanon_of_shareRel hwf.1
        have hlen : vs'.length = τ.sizeof :=
          hlen_v.trans ho.to_ownPlainValTyLLBC.sizeof_eq
        imod (ih auxs (off + τ.sizeof)) $$ Htl with Hown_tl
        imodintro
        dsimp only [VecLib.vecElemsOwnAt]
        isplitl [Hsl Hown]
        · unfold VecLib.vecElemOwnAt
          iexists v_own, vs'
          iframe Hsl Hown
          ipureintro; exact ⟨ho, hlen⟩
        · iexact Hown_tl

private theorem dequeElemsOwnAt_send {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsend : LLBC.Iris.IsSemSend τ I_T) {γt γt' : LLBC.ThreadId} {bi : PL.BlockId} :
    ∀ (xs : List (VecLib.tyModel τ).LeanTy) (off : Nat),
      VecLib.vecElemsOwnAt τ I_T γt bi off xs ⊢ VecLib.vecElemsOwnAt τ I_T γt' bi off xs := by
  intro xs
  induction xs with
  | nil => intro _; exact .rfl
  | cons x xs ih =>
    intro off
    dsimp only [VecLib.vecElemsOwnAt]
    unfold VecLib.vecElemOwnAt
    iintro ⟨⟨%v, %vs, ⟨%ho, %hlen⟩, Hsl, Hown⟩, Htl⟩
    isplitl [Hsl Hown]
    · iexists v, vs
      isplitl []; · ipureintro; exact ⟨ho, hlen⟩
      iframe Hsl
      iapply (hsend _ v vs γt γt' ho.to_ownPlainValTyLLBC) $$ Hown
    · iapply (ih (off + τ.sizeof)) $$ Htl

private theorem dequeElemsShrAt_sync {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsync : LLBC.Iris.IsSemSync τ I_T) {γt γt' : LLBC.ThreadId} {q : Qp} {bi : PL.BlockId} :
    ∀ (xs : List (VecLib.tyModel τ).LeanTy) (auxs : List LLBC.ModelVal) (off : Nat),
      VecLib.vecElemsShrAt τ I_T γt q bi off xs auxs ⊢
        VecLib.vecElemsShrAt τ I_T γt' q bi off xs auxs := by
  intro xs
  induction xs with
  | nil =>
    intro auxs _
    cases auxs <;> exact .rfl
  | cons x xs ih =>
    intro auxs off
    cases auxs with
    | nil => exact .rfl
    | cons aux auxs =>
      dsimp only [VecLib.vecElemsShrAt]
      unfold VecLib.vecElemShrAt
      cases hmk : VecLib.mkShrVal τ (VecLib.elemDataVal τ x) aux with
      | none => iintro ⟨H, _⟩; iexfalso; iexact H
      | some u =>
        iintro ⟨Hshr, Htl⟩
        isplitl [Hshr]
        · iapply (hsync _ u q ⟨bi, off⟩ γt γt'
            (VecLib.mkShrVal_sound hmk).to_shrPlainValTyLLBC) $$ Hshr
        · iapply (ih auxs (off + τ.sizeof)) $$ Htl

/-- Owned semantic invariant for `VecDeque<τ>`. -/
def vecDequeAdtOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF :=
  match LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv, LLBC.ofModelVal (.list .nat) ownAux with
  | some xs, some ptrs =>
    iprop(⌜VecLib.ValidVecElem τ = Bool.true ∧
        (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T) ∧
        (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T) ∧
        dequeStackProp xs ptrs ∧
        vs = dequeStackCells ptrs xs.length⌝ ∗
      dequeHeapOwn τ I_T γt xs ptrs)
  | _, _ => iprop(False)

/-- Shared semantic invariant for `&VecDeque<τ>`. -/
def vecDequeAdtShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) : IProp GF :=
  match LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv, VecLib.decodeVecShrAux shrAux with
  | some xs, some (ptrs, auxs) =>
    iprop(⌜VecLib.ValidVecElem τ = Bool.true ∧
        (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T) ∧
        (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T) ∧
        dequeStackProp xs ptrs⌝ ∗
      (a ↦slice{.own q} dequeStackCells ptrs xs.length) ∗
      dequeHeapShr τ I_T γt q xs ptrs auxs)
  | _, _ => iprop(False)

/-- Reusable `SemAdtEntry` for `VecDeque<τ>`. -/
def vecDequeSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (vecDequeSpec τ) :=
  UnsafeAutomation.mkSimpleAdtEntry (vecDequeSpec τ) rfl
    (vecDequeAdtOwn τ I_T)
    (vecDequeAdtShr τ I_T)
    (by
      intro γt mv aux vs
      unfold vecDequeAdtOwn
      cases LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv <;>
        cases LLBC.ofModelVal (.list .nat) aux <;> infer_instance)
    (by
      intro γt a mv shrAux
      unfold vecDequeAdtShr
      cases LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv with
      | none =>
        exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
      | some xs =>
        cases VecLib.decodeVecShrAux shrAux with
        | none =>
          exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
        | some pa =>
          rcases pa with ⟨ptrs, auxs⟩
          dsimp only
          refine ⟨fun p q => ⟨?_, ?_⟩⟩
          · iintro ⟨%hp, Hsl, Hh⟩
            icases (LLBC.Iris.instFractionalPointsToSlice a
                (dequeStackCells ptrs xs.length)).fractional p q |>.mp
              $$ Hsl with ⟨Hs1, Hs2⟩
            icases (instFractionalDequeHeapShr τ I_T γt xs ptrs auxs).fractional p q |>.mp
              $$ Hh with ⟨Hh1, Hh2⟩
            isplitl [Hs1 Hh1]
            · iframe Hs1 Hh1; ipureintro; exact hp
            · iframe Hs2 Hh2; ipureintro; exact hp
          · iintro ⟨⟨%hp, Hs1, Hh1⟩, ⟨_, Hs2, Hh2⟩⟩
            isplit; · ipureintro; exact hp
            isplitl [Hs1 Hs2]
            · iapply (LLBC.Iris.instFractionalPointsToSlice a
                  (dequeStackCells ptrs xs.length)).fractional p q |>.mpr
              iframe Hs1 Hs2
            · iapply (instFractionalDequeHeapShr τ I_T γt xs ptrs auxs).fractional p q |>.mpr
              iframe Hh1 Hh2)
    (by
      intro E γt a mv ownAux vs _
      unfold vecDequeAdtOwn
      cases h1 : LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv with
      | none => iintro ⟨_, H⟩; iexfalso; iexact H
      | some xs =>
        cases h2 : LLBC.ofModelVal (.list .nat) ownAux with
        | none => iintro ⟨_, H⟩; iexfalso; iexact H
        | some ptrs =>
          change List (VecLib.tyModel τ).LeanTy at xs
          change List Nat at ptrs
          iintro ⟨Hsl, ⟨%hτ, %hsend, %hsync, %hsp, %hvs⟩, Hh⟩
          subst hvs
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
          · irevert Hh; dsimp only [dequeHeapOwn]; iintro %hxs
            imodintro
            iexists (VecLib.encodeVecShrAux [] [])
            unfold vecDequeAdtShr
            rw [h1, VecLib.decodeVecShrAux_encodeVecShrAux]
            dsimp only [dequeHeapShr]
            iframe Hsl
            ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp⟩, hxs, rfl⟩
          · cases hsp
          · cases hsp
          · irevert Hh; dsimp only [dequeHeapOwn]
            iintro ⟨⟨%hcap1, %hhead, %hlen_xs⟩, Hsz, Hseg⟩
            by_cases hw : head + xs.length ≤ cap
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HspL, Hel, HspR⟩
              imod (dequeElemsOwnAt_share τ I_T xs (head * τ.sizeof)) $$ Hel
                with ⟨%auxs, %hlen_auxs, Hshr_el⟩
              imodintro
              iexists (VecLib.encodeVecShrAux [bi, cap, head] auxs)
              unfold vecDequeAdtShr
              rw [h1, VecLib.decodeVecShrAux_encodeVecShrAux]
              dsimp only [dequeHeapShr]
              simp only [hw, ↓reduceIte]
              iframe Hsl Hsz HspL Hshr_el HspR
              ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp⟩, hcap1, hhead, hlen_xs, hlen_auxs⟩
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HelL, HspM, HelR⟩
              imod (dequeElemsOwnAt_share τ I_T (xs.take (cap - head)) (head * τ.sizeof)) $$ HelR
                with ⟨%auxs₁, %hlen₁, Hshr_elR⟩
              imod (dequeElemsOwnAt_share τ I_T (xs.drop (cap - head)) 0) $$ HelL
                with ⟨%auxs₂, %hlen₂, Hshr_elL⟩
              have hn₁_le : cap - head ≤ xs.length := by omega
              have hlen_take : (xs.take (cap - head)).length = cap - head :=
                List.length_take_of_le hn₁_le
              have hlen₁_eq : auxs₁.length = cap - head := hlen₁.trans hlen_take
              have hlen_all : (auxs₁ ++ auxs₂).length = xs.length := by
                rw [List.length_append, hlen₁_eq, hlen₂, List.length_drop]; omega
              have htake_aux : (auxs₁ ++ auxs₂).take (cap - head) = auxs₁ := by
                rw [← hlen₁_eq]; exact List.take_left
              have hdrop_aux : (auxs₁ ++ auxs₂).drop (cap - head) = auxs₂ := by
                rw [← hlen₁_eq]; exact List.drop_left
              imodintro
              iexists (VecLib.encodeVecShrAux [bi, cap, head] (auxs₁ ++ auxs₂))
              unfold vecDequeAdtShr
              rw [h1, VecLib.decodeVecShrAux_encodeVecShrAux]
              dsimp only [dequeHeapShr]
              simp only [hw, ↓reduceIte, htake_aux, hdrop_aux]
              iframe Hsl Hsz Hshr_elL HspM Hshr_elR
              ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp⟩, hcap1, hhead, hlen_xs, hlen_all⟩
          · cases hsp)
    (by
      intro E γt a mv shrAux hsub
      unfold vecDequeAdtShr
      cases h1 : LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv with
      | none => iintro H; iexfalso; iexact H
      | some xs =>
        cases h2 : VecLib.decodeVecShrAux shrAux with
        | none => iintro H; iexfalso; iexact H
        | some pa =>
          rcases pa with ⟨ptrs, auxs⟩
          iintro ⟨⟨%hτ, %hsend, %hsync, %hsp⟩, Hsl, Hh⟩
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
          · irevert Hh; dsimp only [dequeHeapShr]; iintro %hxs
            imodintro
            iexists (LLBC.toModelVal (.list .nat) ([] : List PL.BlockId)),
              dequeStackCells [] xs.length
            isplit; · ipureintro; rfl
            iframe Hsl
            unfold vecDequeAdtOwn
            rw [h1, LLBC.ofModelVal_toModelVal]
            dsimp only [dequeHeapOwn]
            ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp, rfl⟩, hxs.1⟩
          · cases hsp
          · cases hsp
          · irevert Hh; dsimp only [dequeHeapShr]
            iintro ⟨%hcap, Hsz, Hseg⟩
            by_cases hw : head + xs.length ≤ cap
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HspL, Hel, HspR⟩
              imod (dequeElemsShrAt_unshare τ I_T hsub xs auxs (head * τ.sizeof)) $$ Hel
                with Hown_el
              imodintro
              iexists (LLBC.toModelVal (.list .nat) [bi, cap, head]),
                dequeStackCells [bi, cap, head] xs.length
              isplit; · ipureintro; rfl
              iframe Hsl
              unfold vecDequeAdtOwn
              rw [h1, LLBC.ofModelVal_toModelVal]
              dsimp only [dequeHeapOwn]
              rw [ite_eq_left hw]
              iframe Hsz HspL Hown_el HspR
              ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp, rfl⟩, hcap.1, hcap.2.1, hcap.2.2.1⟩
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HelL, HspM, HelR⟩
              imod (dequeElemsShrAt_unshare τ I_T hsub (xs.drop (cap - head))
                (auxs.drop (cap - head)) 0) $$ HelL with Hown_elL
              imod (dequeElemsShrAt_unshare τ I_T hsub (xs.take (cap - head))
                (auxs.take (cap - head)) (head * τ.sizeof)) $$ HelR with Hown_elR
              imodintro
              iexists (LLBC.toModelVal (.list .nat) [bi, cap, head]),
                dequeStackCells [bi, cap, head] xs.length
              isplit; · ipureintro; rfl
              iframe Hsl
              unfold vecDequeAdtOwn
              rw [h1, LLBC.ofModelVal_toModelVal]
              dsimp only [dequeHeapOwn]
              rw [ite_eq_right hw]
              iframe Hsz Hown_elL HspM Hown_elR
              ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp, rfl⟩, hcap.1, hcap.2.1, hcap.2.2.1⟩
          · cases hsp)
    (by
      intro _ mv aux vs γt γt' _
      unfold vecDequeAdtOwn
      cases LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv with
      | none => exact .rfl
      | some xs =>
        cases LLBC.ofModelVal (.list .nat) aux with
        | none => exact .rfl
        | some ptrs =>
          dsimp only
          iintro ⟨⟨%hτ, %hsend_I, %hsync_I, %hsp, %hvs⟩, Hh⟩
          have hsend := hsend_I (VecLib.ValidVecElem.isSend hτ)
          isplit; · ipureintro; exact ⟨hτ, hsend_I, hsync_I, hsp, hvs⟩
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
          · irevert Hh; dsimp only [dequeHeapOwn]; iintro %hxs; ipureintro; exact hxs
          · cases hsp
          · cases hsp
          · irevert Hh; dsimp only [dequeHeapOwn]
            iintro ⟨%hcap, Hsz, Hseg⟩
            isplit; · ipureintro; exact hcap
            iframe Hsz
            by_cases hw : head + xs.length ≤ cap
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HspL, Hel, HspR⟩
              iframe HspL HspR
              iapply (dequeElemsOwnAt_send hsend xs (head * τ.sizeof)) $$ Hel
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HelL, HspM, HelR⟩
              iframe HspM
              isplitl [HelL]
              · iapply (dequeElemsOwnAt_send hsend (xs.drop (cap - head)) 0) $$ HelL
              · iapply (dequeElemsOwnAt_send hsend (xs.take (cap - head)) (head * τ.sizeof)) $$ HelR
          · cases hsp)
    (by
      intro _ mv aux q a γt γt' _
      unfold vecDequeAdtShr
      cases LLBC.ofModelVal (.list (VecLib.tyModel τ)) mv with
      | none => exact .rfl
      | some xs =>
        cases VecLib.decodeVecShrAux aux with
        | none => exact .rfl
        | some pa =>
          rcases pa with ⟨ptrs, auxs⟩
          dsimp only
          iintro ⟨⟨%hτ, %hsend_I, %hsync_I, %hsp⟩, Hsl, Hh⟩
          have hsync := hsync_I (VecLib.ValidVecElem.isSync hτ)
          isplit; · ipureintro; exact ⟨hτ, hsend_I, hsync_I, hsp⟩
          iframe Hsl
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
          · irevert Hh; dsimp only [dequeHeapShr]; iintro %hxs; ipureintro; exact hxs
          · cases hsp
          · cases hsp
          · irevert Hh; dsimp only [dequeHeapShr]
            iintro ⟨%hcap, Hsz, Hseg⟩
            isplit; · ipureintro; exact hcap
            iframe Hsz
            by_cases hw : head + xs.length ≤ cap
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HspL, Hel, HspR⟩
              iframe HspL HspR
              iapply (dequeElemsShrAt_sync hsync xs auxs (head * τ.sizeof)) $$ Hel
            · irevert Hseg; simp only [hw, ↓reduceIte]
              iintro ⟨HelL, HspM, HelR⟩
              iframe HspM
              isplitl [HelL]
              · iapply (dequeElemsShrAt_sync hsync (xs.drop (cap - head))
                  (auxs.drop (cap - head)) 0) $$ HelL
              · iapply (dequeElemsShrAt_sync hsync (xs.take (cap - head))
                  (auxs.take (cap - head)) (head * τ.sizeof)) $$ HelR
          · cases hsp)

/-- Composable predicate stating `adtEnv` interprets `vecDequeSpec τ` via `vecDequeSemAdtEntry`
    for all `VecLib.ValidVecElem τ = Bool.true`. -/
def HasVecDequeAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ τ, VecLib.ValidVecElem τ = Bool.true →
    LLBC.Iris.evalAdtSpecSem adtEnv (vecDequeSpec τ) =
      vecDequeSemAdtEntry τ (LLBC.Iris.evalTySem adtEnv τ)

/-- Standalone open `SemAdtEnv` handling `VecDeque<τ>` for all `VecLib.ValidVecElem τ = Bool.true`. -/
def vecDequeAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : VecLib.ValidVecElem τ = Bool.true ∧ s = vecDequeSpec τ ∧ τ' = τ then
      h.2.1 ▸ vecDequeSemAdtEntry τ I_T
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

theorem vecDequeAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (vecDequeAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries vecDequeAdtEnv

theorem vecDequeAdtEnv_hasVecDequeAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    HasVecDequeAdtEnv (vecDequeAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ hτ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    vecDequeSpec, vecDequeAdtEnv]
  exact dite_eq_left_of_eq_true (eq_true ⟨hτ, rfl, rfl⟩)

/-- Combined open `SemAdtEnv` handling BOTH `Vec<τ>` and `VecDeque<τ>` for all
    `VecLib.ValidVecElem τ = Bool.true` (including nested combinations such as
    `Vec<VecDeque<Int>>` and `VecDeque<Vec<Int>>`). -/
def vecAndDequeAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : VecLib.ValidVecElem τ = Bool.true ∧ s = VecLib.vecSpec τ ∧ τ' = τ then
      h.2.1 ▸ VecLib.vecSemAdtEntry τ I_T
    else if h' : VecLib.ValidVecElem τ = Bool.true ∧ s = vecDequeSpec τ ∧ τ' = τ then
      h'.2.1 ▸ vecDequeSemAdtEntry τ I_T
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

theorem vecAndDequeAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (vecAndDequeAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries vecAndDequeAdtEnv

theorem vecAndDequeAdtEnv_hasVecAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    VecLib.HasVecAdtEnv (vecAndDequeAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ hτ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    VecLib.vecSpec, vecAndDequeAdtEnv]
  exact dite_eq_left_of_eq_true (eq_true ⟨hτ, rfl, rfl⟩)

theorem vecAndDequeAdtEnv_hasVecDequeAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    HasVecDequeAdtEnv (vecAndDequeAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ hτ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    vecDequeSpec, vecAndDequeAdtEnv]
  have hnot : ¬(VecLib.ValidVecElem τ = Bool.true ∧
      vecDequeSpec τ = VecLib.vecSpec τ ∧ τ = τ) := by
    rintro ⟨_, h, _⟩
    injection h with _ _ hsz
    omega
  rw [dite_eq_right_iff.mpr fun h => absurd h hnot]
  exact dite_eq_left_of_eq_true (eq_true ⟨hτ, rfl, rfl⟩)

end OpenAdt

/-! ## Section 2: Ring-Buffer Structural Heap Transition Lemmas -/

section HeapTransitions

/-- Split a non-empty spare slice of `(k + 1) * sz` cells at the front: `sz` cells + `k * sz` cells. -/
private theorem slice_split_front {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {bi : PL.BlockId} {off k sz : Nat} {cells : PL.PLVal}
    (hlen : cells.length = (k + 1) * sz) :
    (⟨bi, off⟩ ↦slice cells : IProp GF) ⊢
      ∃ (slot_vs rest : PL.PLVal),
        ⌜slot_vs.length = sz ∧ rest.length = k * sz⌝ ∗
        (⟨bi, off⟩ ↦slice slot_vs) ∗
        (⟨bi, off + sz⟩ ↦slice rest) := by
  let slot_vs := cells.take sz
  let rest := cells.drop sz
  have hmul : (k + 1) * sz = sz + k * sz := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hsl : slot_vs.length = sz := by simp [slot_vs, hlen, hmul]
  have hrl : rest.length = k * sz := by simp [rest, hlen, hmul]
  have heq : cells = slot_vs ++ rest := (List.take_append_drop sz cells).symm
  iintro Hsl
  irevert Hsl; rw [heq]; iintro Hsl
  icases (PL.Iris.pointsToSlice_append ⟨bi, off⟩ (.own 1) slot_vs rest).mp $$ Hsl
    with ⟨H0, H1⟩
  irevert H1
  rw [show (⟨bi, off⟩ : PL.Addr).shift slot_vs.length = ⟨bi, off + sz⟩ by
      simp [PL.Addr.shift, hsl]]
  iintro H1
  iexists slot_vs, rest
  iframe H0 H1
  ipureintro; exact ⟨hsl, hrl⟩

/-- Split a non-empty spare slice of `(k + 1) * sz` cells at the back: `k * sz` cells + `sz` cells. -/
private theorem slice_split_back {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {bi : PL.BlockId} {off k sz : Nat} {cells : PL.PLVal}
    (hlen : cells.length = (k + 1) * sz) :
    (⟨bi, off⟩ ↦slice cells : IProp GF) ⊢
      ∃ (init slot_vs : PL.PLVal),
        ⌜init.length = k * sz ∧ slot_vs.length = sz⌝ ∗
        (⟨bi, off⟩ ↦slice init) ∗
        (⟨bi, off + k * sz⟩ ↦slice slot_vs) := by
  let init := cells.take (k * sz)
  let slot_vs := cells.drop (k * sz)
  have hmul : (k + 1) * sz = k * sz + sz := by rw [Nat.add_mul, Nat.one_mul]
  have hil : init.length = k * sz := by simp [init, hlen, hmul]
  have hsl : slot_vs.length = sz := by simp [slot_vs, hlen, hmul]
  have heq : cells = init ++ slot_vs := (List.take_append_drop (k * sz) cells).symm
  iintro Hsl
  irevert Hsl; rw [heq]; iintro Hsl
  icases (PL.Iris.pointsToSlice_append ⟨bi, off⟩ (.own 1) init slot_vs).mp $$ Hsl
    with ⟨H0, H1⟩
  irevert H1
  rw [show (⟨bi, off⟩ : PL.Addr).shift init.length = ⟨bi, off + k * sz⟩ by
      simp [PL.Addr.shift, hil]]
  iintro H1
  iexists init, slot_vs
  iframe H0 H1
  ipureintro; exact ⟨hil, hsl⟩

/-- Join two adjacent slices at `off` and `off + vs₁.length`. -/
theorem deque_slice_join {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {bi : PL.BlockId} {off off₂ : Nat} {vs₁ vs₂ : PL.PLVal}
    (hoff : off + vs₁.length = off₂) :
    ⊢@{IProp GF}
      (⟨bi, off⟩ ↦slice vs₁) -∗
      (⟨bi, off₂⟩ ↦slice vs₂) -∗
      (⟨bi, off⟩ ↦slice (vs₁ ++ vs₂)) := by
  iintro H1 H2
  iapply (PL.Iris.pointsToSlice_append ⟨bi, off⟩ (.own 1) vs₁ vs₂).mpr
  isplitl [H1]; · iexact H1
  · rw [show (⟨bi, off⟩ : PL.Addr).shift vs₁.length = ⟨bi, off₂⟩ by
        simp [PL.Addr.shift, hoff]]
    iexact H2

private abbrev slice_join := @deque_slice_join

theorem dequeHeapOwn_extract_full_slice {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    {xs : List (VecLib.tyModel τ).LeanTy} {bi cap head : Nat} :
    dequeHeapOwn τ I_T γt xs [bi, cap, head] ⊢@{IProp GF}
      ⌜1 ≤ cap ∧ head < cap ∧ xs.length ≤ cap⌝ ∗
      (bi ↦sz (cap * τ.sizeof)) ∗
      (∃ full_cells : PL.PLVal,
        ⌜full_cells.length = cap * τ.sizeof⌝ ∗
        (⟨bi, 0⟩ ↦slice full_cells)) := by
  dsimp only [dequeHeapOwn]
  iintro ⟨%hbounds, Hsz, Hseg⟩
  rcases hbounds with ⟨hcap, hhead, hlen⟩
  isplitl []; · ipureintro; exact ⟨hcap, hhead, hlen⟩
  iframe Hsz
  by_cases hw : head + xs.length ≤ cap
  · irevert Hseg; simp only [hw, ↓reduceIte]
    iintro ⟨⟨%spareL, %hlL, HslL⟩, Hel, %spareR, %hlR, HslR⟩
    icases (VecLib.vecElemsOwnAt_extract_slice τ I_T γt bi xs (head * τ.sizeof)) $$ Hel
      with ⟨%elC, %hlE, HslE, _⟩
    ihave H01 : ⟨bi, 0⟩ ↦slice (spareL ++ elC) $$ [HslL HslE]
    · iapply (slice_join (by rw [Nat.zero_add, hlL])) $$ HslL HslE
    ihave H012 : ⟨bi, 0⟩ ↦slice ((spareL ++ elC) ++ spareR) $$ [H01 HslR]
    · iapply (slice_join (by rw [Nat.zero_add, List.length_append, hlL, hlE, Nat.add_mul])) $$ H01 HslR
    iexists ((spareL ++ elC) ++ spareR)
    iframe H012
    ipureintro
    rw [List.length_append, List.length_append, hlL, hlE, hlR, ← Nat.add_mul, ← Nat.add_mul]
    exact congrArg (· * τ.sizeof) (by omega)
  · irevert Hseg; simp only [hw, ↓reduceIte]
    iintro ⟨HelL, ⟨%spareM, %hlM, HslM⟩, HelR⟩
    icases (VecLib.vecElemsOwnAt_extract_slice τ I_T γt bi (xs.drop (cap - head)) 0) $$ HelL
      with ⟨%cL, %hlL, HslL, _⟩
    icases (VecLib.vecElemsOwnAt_extract_slice τ I_T γt bi (xs.take (cap - head))
      (head * τ.sizeof)) $$ HelR with ⟨%cR, %hlR, HslR, _⟩
    have hn₁_le : cap - head ≤ xs.length := by omega
    have hdrop_len : (xs.drop (cap - head)).length = xs.length - (cap - head) := List.length_drop
    have htake_len : (xs.take (cap - head)).length = cap - head := List.length_take_of_le hn₁_le
    rw [hdrop_len] at hlL
    rw [htake_len] at hlR
    ihave H01 : ⟨bi, 0⟩ ↦slice (cL ++ spareM) $$ [HslL HslM]
    · iapply (slice_join (by rw [Nat.zero_add, hlL])) $$ HslL HslM
    ihave H012 : ⟨bi, 0⟩ ↦slice ((cL ++ spareM) ++ cR) $$ [H01 HslR]
    · have hoff2 : 0 + (cL ++ spareM).length = head * τ.sizeof := by
        rw [Nat.zero_add, List.length_append, hlL, hlM, ← Nat.add_mul]
        exact congrArg (· * τ.sizeof) (by omega)
      iapply (slice_join hoff2) $$ H01 HslR
    iexists ((cL ++ spareM) ++ cR)
    iframe H012
    ipureintro
    rw [List.length_append, List.length_append, hlL, hlM, hlR, ← Nat.add_mul, ← Nat.add_mul]
    exact congrArg (· * τ.sizeof) (by omega)

def dequeClearPtrs : List Nat → List Nat
  | [bi, cap, _] => [bi, cap, 0]
  | _ => []

theorem dequeStackProp_clear {α : Type} {xs : List α} {ptrs : List Nat}
    (hsp : dequeStackProp xs ptrs) :
    dequeStackProp ([] : List α) (dequeClearPtrs ptrs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · rfl
  · cases hsp
  · cases hsp
  · rcases hsp with ⟨hcap, _, _⟩
    dsimp only [dequeClearPtrs, dequeStackProp, List.length]
    exact ⟨hcap, by omega, by omega⟩
  · cases hsp

theorem dequeStackCells_clear {α : Type} {xs : List α} {ptrs : List Nat}
    (hsp : dequeStackProp xs ptrs) :
    dequeStackCells (dequeClearPtrs ptrs) 0 =
      [dequeStackCell0 ptrs, dequeStackCell1 ptrs, .lit (.int 0), .lit (.int 0)] := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · rfl
  · cases hsp
  · cases hsp
  · rfl
  · cases hsp

theorem dequeHeapOwn_clear {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    {xs : List (VecLib.tyModel τ).LeanTy} {ptrs : List Nat}
    (hsp : dequeStackProp xs ptrs) :
    dequeHeapOwn τ I_T γt xs ptrs ⊢@{IProp GF}
      dequeHeapOwn τ I_T γt [] (dequeClearPtrs ptrs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | ⟨head, _ | _⟩⟩⟩
  · dsimp only [dequeClearPtrs, dequeHeapOwn]; iintro _; ipureintro; rfl
  · cases hsp
  · cases hsp
  · iintro Hh
    icases (dequeHeapOwn_extract_full_slice τ I_T γt) $$ Hh
      with ⟨%hbounds, Hsz, %full, %hfull, Hsl⟩
    rcases hbounds with ⟨hcap, _, _⟩
    dsimp only [dequeClearPtrs, dequeHeapOwn, List.length]
    simp only [Nat.zero_add, Nat.zero_le, ↓reduceIte, Nat.zero_mul, Nat.sub_zero]
    isplitl []; · ipureintro; exact ⟨hcap, by omega, trivial⟩
    iframe Hsz
    isplitl []
    · iexists []; isplitl []; · ipureintro; rfl
      rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
    isplitl []
    · dsimp only [VecLib.vecElemsOwnAt]; ipureintro; trivial
    · iexists full; iframe Hsl; ipureintro; exact hfull
  · cases hsp

theorem dequeHeapOwn_full_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    {xs : List (VecLib.tyModel τ).LeanTy} {bi cap head : Nat}
    (hfull : xs.length = cap) :
    dequeHeapOwn τ I_T γt xs [bi, cap, head] ⊢@{IProp GF}
      ⌜1 ≤ cap ∧ head < cap⌝ ∗
      (bi ↦sz (cap * τ.sizeof)) ∗
      ∃ (cells₁ cells₂ : PL.PLVal),
        ⌜cells₁.length = (cap - head) * τ.sizeof ∧ cells₂.length = head * τ.sizeof⌝ ∗
        (⟨bi, 0⟩ ↦slice cells₂) ∗
        (⟨bi, head * τ.sizeof⟩ ↦slice cells₁) ∗
        (∀ bi_new : PL.BlockId,
          (⟨bi_new, 0⟩ ↦slice cells₁) -∗
          (⟨bi_new, (cap - head) * τ.sizeof⟩ ↦slice cells₂) -∗
          VecLib.vecElemsOwnAt τ I_T γt bi_new 0 xs) := by
  dsimp only [dequeHeapOwn]
  iintro ⟨%hbounds, Hsz, Hseg⟩
  rcases hbounds with ⟨hcap, hhead, _⟩
  isplitl []; · ipureintro; exact ⟨hcap, hhead⟩
  iframe Hsz
  by_cases hw : head + xs.length ≤ cap
  · have hhead0 : head = 0 := by omega
    irevert Hseg; simp only [hw, ↓reduceIte]
    iintro ⟨_, Hel, _⟩
    subst hhead0
    irevert Hel; rw [Nat.zero_mul]; iintro Hel
    icases (VecLib.vecElemsOwnAt_extract_slice τ I_T γt bi xs 0) $$ Hel
      with ⟨%cells₁, %hl₁, Hsl₁, Hrel₁⟩
    iexists cells₁, []
    isplitl []
    · ipureintro; simp [hl₁, hfull]
    isplitl []
    · rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
    isplitl [Hsl₁]
    · iexact Hsl₁
    · iintro %bi_new Hn1 _
      iapply Hrel₁ $$ %bi_new %0 Hn1
  · irevert Hseg; simp only [hw, ↓reduceIte]
    iintro ⟨HelL, _, HelR⟩
    icases (VecLib.vecElemsOwnAt_extract_slice τ I_T γt bi (xs.take (cap - head))
      (head * τ.sizeof)) $$ HelR with ⟨%cells₁, %hl₁, Hsl₁, Hrel₁⟩
    icases (VecLib.vecElemsOwnAt_extract_slice τ I_T γt bi (xs.drop (cap - head)) 0) $$ HelL
      with ⟨%cells₂, %hl₂, Hsl₂, Hrel₂⟩
    have hn₁_le : cap - head ≤ xs.length := by omega
    have htake_len : (xs.take (cap - head)).length = cap - head := List.length_take_of_le hn₁_le
    have hdrop_len : (xs.drop (cap - head)).length = head := by
      have hd := List.length_drop (i := cap - head) (l := xs)
      omega
    rw [htake_len] at hl₁
    rw [hdrop_len] at hl₂
    iexists cells₁, cells₂
    isplitl []
    · ipureintro; exact ⟨hl₁, hl₂⟩
    iframe Hsl₂ Hsl₁
    iintro %bi_new Hn1 Hn2
    ihave He1 : VecLib.vecElemsOwnAt τ I_T γt bi_new 0 (xs.take (cap - head)) $$ [Hrel₁ Hn1]
    · iapply Hrel₁ $$ %bi_new %0 Hn1
    ihave He2 : VecLib.vecElemsOwnAt τ I_T γt bi_new ((cap - head) * τ.sizeof)
        (xs.drop (cap - head)) $$ [Hrel₂ Hn2]
    · iapply Hrel₂ $$ %bi_new %((cap - head) * τ.sizeof) Hn2
    have hsplit_xs : xs = xs.take (cap - head) ++ xs.drop (cap - head) :=
      (List.take_append_drop (cap - head) xs).symm
    conv => rhs; rw [hsplit_xs]
    iapply (VecLib.vecElemsOwnAt_append τ I_T γt bi_new
      (xs.take (cap - head)) (xs.drop (cap - head)) 0).mpr
    rw [Nat.zero_add, htake_len]
    iframe He1 He2

/-- Ring-buffer back insertion index `(head + len) mod cap` computed without division
    under `head < cap ∧ len < cap`. -/
def dequePushBackSlot (cap head len : Nat) : Nat :=
  if cap ≤ head + len then head + len - cap else head + len

theorem dequeHeapOwn_pushBack_slot {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    {xs : List (VecLib.tyModel τ).LeanTy} {bi cap head : Nat}
    (hlt : xs.length < cap) :
    dequeHeapOwn τ I_T γt xs [bi, cap, head] ⊢@{IProp GF}
      ⌜1 ≤ cap ∧ head < cap⌝ ∗
      ∃ slot_vs : PL.PLVal,
        ⌜slot_vs.length = τ.sizeof⌝ ∗
        (⟨bi, dequePushBackSlot cap head xs.length * τ.sizeof⟩ ↦slice slot_vs) ∗
        (∀ y : (VecLib.tyModel τ).LeanTy,
          VecLib.vecElemOwnAt τ I_T γt bi (dequePushBackSlot cap head xs.length * τ.sizeof) y -∗
          dequeHeapOwn τ I_T γt (xs ++ [y]) [bi, cap, head]) := by
  dsimp only [dequeHeapOwn]
  iintro ⟨%hbounds, Hsz, Hseg⟩
  rcases hbounds with ⟨hcap, hhead, _⟩
  isplitl []; · ipureintro; exact ⟨hcap, hhead⟩
  by_cases hlt_sum : head + xs.length < cap
  · have hw : head + xs.length ≤ cap := by omega
    have hnwrap : ¬(cap ≤ head + xs.length) := by omega
    irevert Hseg; simp only [hw, ↓reduceIte]
    iintro ⟨HspL, Hel, %spareR, %hlR, HslR⟩
    have hk : cap - (head + xs.length) = (cap - (head + (xs.length + 1))) + 1 := by omega
    rw [hk] at hlR
    icases (slice_split_front hlR) $$ HslR with ⟨%slot_vs, %spareR', ⟨%hsl, %hr'⟩, Hslot, HspR'⟩
    have hslot_eq : dequePushBackSlot cap head xs.length = head + xs.length := by
      simp [dequePushBackSlot, hnwrap]
    rw [hslot_eq]
    iexists slot_vs
    isplitl []; · ipureintro; exact hsl
    iframe Hslot
    iintro %y Hy
    have hlen_app : (xs ++ [y]).length = xs.length + 1 := by simp
    have hw' : head + (xs ++ [y]).length ≤ cap := by omega
    rw [ite_eq_left hw']
    isplitl []; · ipureintro; exact ⟨hcap, hhead, by omega⟩
    iframe Hsz HspL
    isplitl [Hel Hy]
    · iapply (VecLib.vecElemsOwnAt_append τ I_T γt bi xs [y] (head * τ.sizeof)).mpr
      isplitl [Hel]; · iexact Hel
      · rw [show head * τ.sizeof + xs.length * τ.sizeof = (head + xs.length) * τ.sizeof by
            rw [Nat.add_mul]]
        dsimp only [VecLib.vecElemsOwnAt]
        iframe Hy
    · iexists spareR'
      rw [hlen_app]
      isplitl []; · ipureintro; exact hr'
      irevert HspR'
      rw [show (head + xs.length) * τ.sizeof + τ.sizeof = (head + (xs.length + 1)) * τ.sizeof by
          rw [← Nat.add_assoc, ← Nat.succ_mul]]
      iintro HspR'; iexact HspR'
  · by_cases heq_sum : head + xs.length = cap
    · have hw : head + xs.length ≤ cap := by omega
      have hhead_pos : 1 ≤ head := by omega
      irevert Hseg; simp only [hw, ↓reduceIte]
      iintro ⟨⟨%spareL, %hlL, HslL⟩, Hel, _⟩
      have hk : head = (head - 1) + 1 := by omega
      have hlL' : spareL.length = ((head - 1) + 1) * τ.sizeof := by rwa [← hk]
      icases (slice_split_front hlL') $$ HslL with ⟨%slot_vs, %spareM, ⟨%hsl, %hm⟩, Hslot, HspM⟩
      have hslot_eq : dequePushBackSlot cap head xs.length = 0 := by
        simp [dequePushBackSlot, heq_sum]
      rw [hslot_eq, Nat.zero_mul]
      iexists slot_vs
      isplitl []; · ipureintro; exact hsl
      iframe Hslot
      iintro %y Hy
      have hlen_app : (xs ++ [y]).length = xs.length + 1 := by simp
      have hw' : ¬(head + (xs ++ [y]).length ≤ cap) := by omega
      rw [ite_eq_right hw']
      isplitl []; · ipureintro; exact ⟨hcap, hhead, by omega⟩
      iframe Hsz
      have hn₁_eq : cap - head = xs.length := by omega
      rw [hn₁_eq, List.drop_left, List.take_left, hlen_app,
        show (xs.length + 1) - xs.length = 1 by omega]
      isplitl [Hy]
      · dsimp only [VecLib.vecElemsOwnAt]
        iframe Hy
      isplitl [HspM]
      · iexists spareM
        isplitl []; · ipureintro; exact hm
        irevert HspM; rw [Nat.zero_add]; iintro HspM
        rw [Nat.one_mul]
        iexact HspM
      · iexact Hel
    · have hw : ¬(head + xs.length ≤ cap) := by omega
      have hwrap : cap ≤ head + xs.length := by omega
      irevert Hseg; simp only [hw, ↓reduceIte]
      iintro ⟨HelL, ⟨%spareM, %hlM, HslM⟩, HelR⟩
      have hslot_eq : dequePushBackSlot cap head xs.length = xs.length - (cap - head) := by
        have h1 : head + xs.length - cap = xs.length - (cap - head) := by omega
        simpa [dequePushBackSlot, hwrap] using h1
      have hk : head - (xs.length - (cap - head)) =
          (head - ((xs.length + 1) - (cap - head))) + 1 := by omega
      have hlM' : spareM.length =
          ((head - ((xs.length + 1) - (cap - head))) + 1) * τ.sizeof := by
        rwa [← hk]
      icases (slice_split_front hlM') $$ HslM with ⟨%slot_vs, %spareM', ⟨%hsl, %hm'⟩, Hslot, HspM'⟩
      rw [hslot_eq]
      iexists slot_vs
      isplitl []; · ipureintro; exact hsl
      iframe Hslot
      iintro %y Hy
      have hlen_app : (xs ++ [y]).length = xs.length + 1 := by simp
      have hw' : ¬(head + (xs ++ [y]).length ≤ cap) := by omega
      rw [ite_eq_right hw']
      isplitl []; · ipureintro; exact ⟨hcap, hhead, by omega⟩
      iframe Hsz
      have htake_app : (xs ++ [y]).take (cap - head) = xs.take (cap - head) :=
        List.take_append_of_le_length (by omega)
      have hdrop_app : (xs ++ [y]).drop (cap - head) = xs.drop (cap - head) ++ [y] :=
        List.drop_append_of_le_length (by omega)
      rw [htake_app, hdrop_app, hlen_app]
      iframe HelR
      isplitl [HelL Hy]
      · iapply (VecLib.vecElemsOwnAt_append τ I_T γt bi (xs.drop (cap - head)) [y] 0).mpr
        isplitl [HelL]; · iexact HelL
        · rw [Nat.zero_add, List.length_drop]
          dsimp only [VecLib.vecElemsOwnAt]
          iframe Hy
      · iexists spareM'
        isplitl []; · ipureintro; exact hm'
        irevert HspM'
        rw [show (xs.length - (cap - head)) * τ.sizeof + τ.sizeof =
              ((xs.length + 1) - (cap - head)) * τ.sizeof by
            have h1 : (xs.length + 1) - (cap - head) = (xs.length - (cap - head)) + 1 := by omega
            rw [h1, Nat.add_mul, Nat.one_mul]]
        iintro HspM'; iexact HspM'

/-- Ring-buffer front insertion head `(head - 1) mod cap` computed without division
    under `1 ≤ cap ∧ head < cap`. -/
def dequePushFrontHead (cap head : Nat) : Nat :=
  if head = 0 then cap - 1 else head - 1

theorem dequeHeapOwn_pushFront_slot {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    {xs : List (VecLib.tyModel τ).LeanTy} {bi cap head : Nat}
    (hlt : xs.length < cap) :
    dequeHeapOwn τ I_T γt xs [bi, cap, head] ⊢@{IProp GF}
      ⌜1 ≤ cap ∧ head < cap ∧ dequePushFrontHead cap head < cap⌝ ∗
      ∃ slot_vs : PL.PLVal,
        ⌜slot_vs.length = τ.sizeof⌝ ∗
        (⟨bi, dequePushFrontHead cap head * τ.sizeof⟩ ↦slice slot_vs) ∗
        (∀ y : (VecLib.tyModel τ).LeanTy,
          VecLib.vecElemOwnAt τ I_T γt bi (dequePushFrontHead cap head * τ.sizeof) y -∗
          dequeHeapOwn τ I_T γt (y :: xs) [bi, cap, dequePushFrontHead cap head]) := by
  dsimp only [dequeHeapOwn]
  iintro ⟨%hbounds, Hsz, Hseg⟩
  rcases hbounds with ⟨hcap, hhead, hlen_xs⟩
  have hnh_lt : dequePushFrontHead cap head < cap := by
    dsimp only [dequePushFrontHead]
    by_cases h0 : head = 0 <;> simp [h0] <;> omega
  isplitl []; · ipureintro; exact ⟨hcap, hhead, hnh_lt⟩
  by_cases hhead0 : head = 0
  · subst hhead0
    irevert Hseg; simp only [Nat.zero_add, hlen_xs, ↓reduceIte, Nat.zero_mul]
    iintro ⟨_, Hel, %spareR, %hlR, HslR⟩
    have hk : cap - xs.length = (cap - 1 - xs.length) + 1 := by omega
    rw [hk] at hlR
    icases (slice_split_back hlR) $$ HslR with ⟨%spareM, %slot_vs, ⟨%hm, %hsl⟩, HspM, Hslot⟩
    have hnh_eq : dequePushFrontHead cap 0 = cap - 1 := rfl
    rw [hnh_eq]
    irevert Hslot
    rw [show xs.length * τ.sizeof + (cap - 1 - xs.length) * τ.sizeof = (cap - 1) * τ.sizeof by
        rw [← Nat.add_mul]; exact congrArg (· * τ.sizeof) (by omega)]
    iintro Hslot
    iexists slot_vs
    isplitl []; · ipureintro; exact hsl
    iframe Hslot
    iintro %y Hy
    cases xs with
    | nil =>
      dsimp only [List.length] at hm ⊢
      have hw' : (cap - 1) + 1 ≤ cap := by omega
      rw [ite_eq_left hw']
      isplitl []; · ipureintro; exact ⟨hcap, by omega, by omega⟩
      iframe Hsz
      isplitl [HspM]
      · iexists spareM
        irevert HspM; rw [Nat.zero_mul]; iintro HspM
        iframe HspM; ipureintro; simpa using hm
      isplitl [Hy]
      · dsimp only [VecLib.vecElemsOwnAt]; iframe Hy
      · iexists []
        isplitl []; · ipureintro; rw [List.length_nil, show cap - (cap - 1 + 1) = 0 by omega,
          Nat.zero_mul]
        rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
    | cons x₀ xs' =>
      dsimp only [List.length] at hlt ⊢
      have hw' : ¬((cap - 1) + (xs'.length + 1 + 1) ≤ cap) := by omega
      rw [ite_eq_right hw']
      isplitl []; · ipureintro; exact ⟨hcap, by omega, by omega⟩
      iframe Hsz
      have hn₁' : cap - (cap - 1) = 1 := by omega
      rw [hn₁']
      dsimp only [List.drop, List.take]
      isplitl [Hel]; · iexact Hel
      isplitl [HspM]
      · iexists spareM
        rw [show (xs'.length + 1 + 1) - 1 = (x₀ :: xs').length by simp]
        iframe HspM; ipureintro; exact hm
      · dsimp only [VecLib.vecElemsOwnAt]; iframe Hy
  · have hnh_eq : dequePushFrontHead cap head = head - 1 := by
      simp [dequePushFrontHead, hhead0]
    rw [hnh_eq]
    by_cases hw : head + xs.length ≤ cap
    · irevert Hseg; simp only [hw, ↓reduceIte]
      iintro ⟨⟨%spareL, %hlL, HslL⟩, Hel, HspR⟩
      have hk : head = (head - 1) + 1 := by omega
      have hlL' : spareL.length = ((head - 1) + 1) * τ.sizeof := by rwa [← hk]
      icases (slice_split_back hlL') $$ HslL with ⟨%spareL', %slot_vs, ⟨%hl', %hsl⟩, HspL', Hslot⟩
      irevert Hslot; rw [Nat.zero_add]; iintro Hslot
      iexists slot_vs
      isplitl []; · ipureintro; exact hsl
      iframe Hslot
      iintro %y Hy
      dsimp only [List.length]
      have hw' : (head - 1) + (xs.length + 1) ≤ cap := by omega
      rw [ite_eq_left hw']
      isplitl []; · ipureintro; exact ⟨hcap, by omega, by omega⟩
      iframe Hsz
      isplitl [HspL']
      · iexists spareL'; iframe HspL'; ipureintro; exact hl'
      isplitl [Hy Hel]
      · dsimp only [VecLib.vecElemsOwnAt]
        isplitl [Hy]; · iexact Hy
        rw [show (head - 1) * τ.sizeof + τ.sizeof = head * τ.sizeof by
            calc (head - 1) * τ.sizeof + τ.sizeof
                = ((head - 1) + 1) * τ.sizeof := by rw [Nat.add_mul, Nat.one_mul]
              _ = head * τ.sizeof := by rw [← hk]]
        iexact Hel
      · rw [show (head - 1) + (xs.length + 1) = head + xs.length by omega]
        iexact HspR
    · irevert Hseg; simp only [hw, ↓reduceIte]
      iintro ⟨HelL, ⟨%spareM, %hlM, HslM⟩, HelR⟩
      have hk : head - (xs.length - (cap - head)) =
          ((head - 1) - (xs.length - (cap - head))) + 1 := by omega
      have hlM' : spareM.length =
          (((head - 1) - (xs.length - (cap - head))) + 1) * τ.sizeof := by
        rwa [← hk]
      icases (slice_split_back hlM') $$ HslM with ⟨%spareM', %slot_vs, ⟨%hm', %hsl⟩, HspM', Hslot⟩
      irevert Hslot
      rw [show (xs.length - (cap - head)) * τ.sizeof +
              ((head - 1) - (xs.length - (cap - head))) * τ.sizeof =
            (head - 1) * τ.sizeof by
          rw [← Nat.add_mul]; exact congrArg (· * τ.sizeof) (by omega)]
      iintro Hslot
      iexists slot_vs
      isplitl []; · ipureintro; exact hsl
      iframe Hslot
      iintro %y Hy
      dsimp only [List.length]
      have hw' : ¬((head - 1) + (xs.length + 1) ≤ cap) := by omega
      rw [ite_eq_right hw']
      isplitl []; · ipureintro; exact ⟨hcap, by omega, by omega⟩
      iframe Hsz
      have hn₁' : cap - (head - 1) = (cap - head) + 1 := by omega
      rw [hn₁']
      dsimp only [List.drop, List.take]
      rw [show (xs.length + 1) - ((cap - head) + 1) = xs.length - (cap - head) by omega]
      isplitl [HelL]; · iexact HelL
      isplitl [HspM']
      · iexists spareM'; iframe HspM'; ipureintro; exact hm'
      · dsimp only [VecLib.vecElemsOwnAt]
        isplitl [Hy]; · iexact Hy
        rw [show (head - 1) * τ.sizeof + τ.sizeof = head * τ.sizeof by
            have hk2 : (head - 1) + 1 = head := by omega
            calc (head - 1) * τ.sizeof + τ.sizeof
                = ((head - 1) + 1) * τ.sizeof := by rw [Nat.add_mul, Nat.one_mul]
              _ = head * τ.sizeof := by rw [hk2]]
        iexact HelR

/-- Ring-buffer front pop head `(head + 1) mod cap` computed without division
    under `head < cap`. -/
def dequePopFrontHead (cap head : Nat) : Nat :=
  if head + 1 = cap then 0 else head + 1

theorem dequeHeapOwn_popFront_slot {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    {y : (VecLib.tyModel τ).LeanTy} {xs' : List (VecLib.tyModel τ).LeanTy}
    {bi cap head : Nat} :
    dequeHeapOwn τ I_T γt (y :: xs') [bi, cap, head] ⊢@{IProp GF}
      ⌜1 ≤ cap ∧ head < cap ∧ dequePopFrontHead cap head < cap ∧ xs'.length ≤ cap⌝ ∗
      VecLib.vecElemOwnAt τ I_T γt bi (head * τ.sizeof) y ∗
      (∀ vs_y : PL.PLVal,
        ⌜vs_y.length = τ.sizeof⌝ -∗
        (⟨bi, head * τ.sizeof⟩ ↦slice vs_y) -∗
        dequeHeapOwn τ I_T γt xs' [bi, cap, dequePopFrontHead cap head]) := by
  dsimp only [dequeHeapOwn, List.length]
  iintro ⟨%hbounds, Hsz, Hseg⟩
  rcases hbounds with ⟨hcap, hhead, hlen⟩
  have hnh_lt : dequePopFrontHead cap head < cap := by
    dsimp only [dequePopFrontHead]
    by_cases h1 : head + 1 = cap <;> simp [h1] <;> omega
  isplitl []; · ipureintro; exact ⟨hcap, hhead, hnh_lt, by omega⟩
  by_cases hlast : head + 1 = cap
  · have hnh_eq : dequePopFrontHead cap head = 0 := by simp [dequePopFrontHead, hlast]
    rw [hnh_eq]
    cases xs' with
    | nil =>
      have hw : head + (0 + 1) ≤ cap := by omega
      irevert Hseg; simp only [List.length_nil, hw, ↓reduceIte]
      dsimp only [VecLib.vecElemsOwnAt]
      iintro ⟨⟨%spareL, %hlL, HslL⟩, ⟨Hy, _⟩, _⟩
      iframe Hy
      iintro %vs_y %hvy Hsl_y
      simp only [Nat.zero_add, Nat.zero_le, ↓reduceIte, Nat.zero_mul, Nat.sub_zero]
      isplitl []; · ipureintro; exact ⟨hcap, by omega, trivial⟩
      iframe Hsz
      isplitl []
      · iexists []; isplitl []; · ipureintro; rfl
        rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
      isplitl []
      · ipureintro; trivial
      · ihave Hfull : ⟨bi, 0⟩ ↦slice (spareL ++ vs_y) $$ [HslL Hsl_y]
        · iapply (slice_join (by rw [Nat.zero_add, hlL])) $$ HslL Hsl_y
        iexists (spareL ++ vs_y)
        iframe Hfull
        ipureintro
        rw [List.length_append, hlL, hvy, ← hlast, Nat.add_mul, Nat.one_mul]
    | cons x₁ xs'' =>
      dsimp only [List.length] at hlen ⊢
      have hw : ¬(head + (xs''.length + 1 + 1) ≤ cap) := by omega
      irevert Hseg; simp only [hw, ↓reduceIte]
      have hn₁ : cap - head = 1 := by omega
      rw [hn₁]
      dsimp only [List.drop, List.take, VecLib.vecElemsOwnAt]
      iintro ⟨HelL, ⟨%spareM, %hlM, HslM⟩, ⟨Hy, _⟩⟩
      iframe Hy
      iintro %vs_y %hvy Hsl_y
      have hw' : 0 + (xs''.length + 1) ≤ cap := by omega
      rw [ite_eq_left hw']
      isplitl []; · ipureintro; exact ⟨hcap, by omega, by omega⟩
      iframe Hsz
      simp only [Nat.zero_mul, Nat.zero_add]
      isplitl []
      · iexists []; isplitl []; · ipureintro; rfl
        rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
      iframe HelL
      rw [show (xs''.length + 1 + 1) - 1 = xs''.length + 1 by omega] at hlM
      irevert HslM
      rw [show (xs''.length + 1 + 1) - 1 = xs''.length + 1 by omega]
      iintro HslM
      ihave HspR : ⟨bi, (xs''.length + 1) * τ.sizeof⟩ ↦slice (spareM ++ vs_y) $$ [HslM Hsl_y]
      · have hoff : (xs''.length + 1) * τ.sizeof + spareM.length = head * τ.sizeof := by
          rw [hlM, ← Nat.add_mul]; exact congrArg (· * τ.sizeof) (by omega)
        iapply (slice_join hoff) $$ HslM Hsl_y
      iexists (spareM ++ vs_y)
      iframe HspR
      ipureintro
      rw [List.length_append, hlM, hvy]
      calc (head - (xs''.length + 1)) * τ.sizeof + τ.sizeof
          = ((head - (xs''.length + 1)) + 1) * τ.sizeof := by rw [Nat.add_mul, Nat.one_mul]
        _ = (cap - (xs''.length + 1)) * τ.sizeof := congrArg (· * τ.sizeof) (by omega)
  · have hnh_eq : dequePopFrontHead cap head = head + 1 := by simp [dequePopFrontHead, hlast]
    rw [hnh_eq]
    by_cases hw : head + (xs'.length + 1) ≤ cap
    · irevert Hseg; simp only [hw, ↓reduceIte]
      dsimp only [VecLib.vecElemsOwnAt]
      iintro ⟨⟨%spareL, %hlL, HslL⟩, ⟨Hy, Hel⟩, HspR⟩
      iframe Hy
      iintro %vs_y %hvy Hsl_y
      have hw' : (head + 1) + xs'.length ≤ cap := by omega
      rw [ite_eq_left hw']
      isplitl []; · ipureintro; exact ⟨hcap, by omega, by omega⟩
      iframe Hsz
      isplitl [HslL Hsl_y]
      · ihave HspL' : ⟨bi, 0⟩ ↦slice (spareL ++ vs_y) $$ [HslL Hsl_y]
        · iapply (slice_join (by rw [Nat.zero_add, hlL])) $$ HslL Hsl_y
        iexists (spareL ++ vs_y)
        iframe HspL'
        ipureintro; rw [List.length_append, hlL, hvy, Nat.add_mul, Nat.one_mul]
      isplitl [Hel]
      · irevert Hel
        rw [show head * τ.sizeof + τ.sizeof = (head + 1) * τ.sizeof by
            rw [Nat.add_mul, Nat.one_mul]]
        iintro Hel; iexact Hel
      · rw [show (head + 1) + xs'.length = head + (xs'.length + 1) by omega]
        iexact HspR
    · irevert Hseg; simp only [hw, ↓reduceIte]
      have hn₁_succ : cap - head = (cap - (head + 1)) + 1 := by omega
      rw [hn₁_succ]
      dsimp only [List.drop, List.take, VecLib.vecElemsOwnAt]
      iintro ⟨HelL, ⟨%spareM, %hlM, HslM⟩, ⟨Hy, HelR⟩⟩
      iframe Hy
      iintro %vs_y %hvy Hsl_y
      have hw' : ¬((head + 1) + xs'.length ≤ cap) := by omega
      rw [ite_eq_right hw']
      isplitl []; · ipureintro; exact ⟨hcap, by omega, by omega⟩
      iframe Hsz HelL
      have hdiff_eq : (xs'.length + 1) - ((cap - (head + 1)) + 1) =
          xs'.length - (cap - (head + 1)) := by omega
      rw [hdiff_eq] at hlM
      irevert HslM; rw [hdiff_eq]; iintro HslM
      isplitl [HslM Hsl_y]
      · ihave HspM' : ⟨bi, (xs'.length - (cap - (head + 1))) * τ.sizeof⟩ ↦slice (spareM ++ vs_y)
            $$ [HslM Hsl_y]
        · have hoff : (xs'.length - (cap - (head + 1))) * τ.sizeof + spareM.length =
              head * τ.sizeof := by
            rw [hlM, ← Nat.add_mul]; exact congrArg (· * τ.sizeof) (by omega)
          iapply (slice_join hoff) $$ HslM Hsl_y
        iexists (spareM ++ vs_y)
        iframe HspM'
        ipureintro
        rw [List.length_append, hlM, hvy]
        calc (head - (xs'.length - (cap - (head + 1)))) * τ.sizeof + τ.sizeof
            = ((head - (xs'.length - (cap - (head + 1)))) + 1) * τ.sizeof := by
                rw [Nat.add_mul, Nat.one_mul]
          _ = ((head + 1) - (xs'.length - (cap - (head + 1)))) * τ.sizeof :=
                congrArg (· * τ.sizeof) (by omega)
      · irevert HelR
        rw [show head * τ.sizeof + τ.sizeof = (head + 1) * τ.sizeof by
            rw [Nat.add_mul, Nat.one_mul]]
        iintro HelR; iexact HelR

private theorem list_dropLast_append_getLast {α : Type} :
    ∀ (xs : List α) (h : xs ≠ []), xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: zs, _ => congrArg (x :: ·) (list_dropLast_append_getLast (y :: zs) (by simp))

theorem dequeHeapOwn_popBack_slot {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    {xs : List (VecLib.tyModel τ).LeanTy} (hne : xs ≠ [])
    {bi cap head : Nat} :
    dequeHeapOwn τ I_T γt xs [bi, cap, head] ⊢@{IProp GF}
      ⌜1 ≤ cap ∧ head < cap ∧ xs.dropLast.length ≤ cap⌝ ∗
      VecLib.vecElemOwnAt τ I_T γt bi
        (dequePushBackSlot cap head (xs.length - 1) * τ.sizeof) (xs.getLast hne) ∗
      (∀ vs_y : PL.PLVal,
        ⌜vs_y.length = τ.sizeof⌝ -∗
        (⟨bi, dequePushBackSlot cap head (xs.length - 1) * τ.sizeof⟩ ↦slice vs_y) -∗
        dequeHeapOwn τ I_T γt xs.dropLast [bi, cap, head]) := by
  have hxs_eq : xs = xs.dropLast ++ [xs.getLast hne] :=
    (list_dropLast_append_getLast xs hne).symm
  have hlen_xs : xs.length = xs.dropLast.length + 1 := by
    conv => lhs; rw [hxs_eq]
    simp
  have hlen_sub : xs.length - 1 = xs.dropLast.length := by omega
  rw [hlen_sub]
  dsimp only [dequeHeapOwn]
  iintro ⟨%hbounds, Hsz, Hseg⟩
  rcases hbounds with ⟨hcap, hhead, hlen⟩
  isplitl []; · ipureintro; exact ⟨hcap, hhead, by omega⟩
  by_cases hw : head + xs.length ≤ cap
  · irevert Hseg; simp only [hw, ↓reduceIte]
    iintro ⟨HspL, Hel, %spareR, %hlR, HslR⟩
    have hnwrap : ¬(cap ≤ head + xs.dropLast.length) := by omega
    have hslot_eq : dequePushBackSlot cap head xs.dropLast.length = head + xs.dropLast.length := by
      dsimp only [dequePushBackSlot]; exact ite_eq_right hnwrap
    rw [hslot_eq]
    ihave Hel_split : VecLib.vecElemsOwnAt τ I_T γt bi (head * τ.sizeof)
        (xs.dropLast ++ [xs.getLast hne]) $$ [Hel]
    · rw [← hxs_eq]; iexact Hel
    icases (VecLib.vecElemsOwnAt_append τ I_T γt bi xs.dropLast [xs.getLast hne]
      (head * τ.sizeof)).mp $$ Hel_split with ⟨Hel', Hy_list⟩
    irevert Hy_list; dsimp only [VecLib.vecElemsOwnAt]
    rw [show head * τ.sizeof + xs.dropLast.length * τ.sizeof =
          (head + xs.dropLast.length) * τ.sizeof by rw [Nat.add_mul]]
    iintro ⟨Hy, _⟩
    iframe Hy
    iintro %vs_y %hvy Hsl_y
    have hw' : head + xs.dropLast.length ≤ cap := by omega
    rw [ite_eq_left hw']
    isplitl []; · ipureintro; exact ⟨hcap, hhead, by omega⟩
    iframe Hsz HspL Hel'
    rw [hlen_xs] at hlR
    irevert HslR; rw [hlen_xs]; iintro HslR
    ihave HspR' : ⟨bi, (head + xs.dropLast.length) * τ.sizeof⟩ ↦slice (vs_y ++ spareR)
        $$ [Hsl_y HslR]
    · have hoff : (head + xs.dropLast.length) * τ.sizeof + vs_y.length =
          (head + (xs.dropLast.length + 1)) * τ.sizeof := by
        rw [hvy, ← Nat.add_assoc, ← Nat.succ_mul]
      iapply (slice_join hoff) $$ Hsl_y HslR
    iexists (vs_y ++ spareR)
    iframe HspR'
    ipureintro
    rw [List.length_append, hvy, hlR]
    calc τ.sizeof + (cap - (head + (xs.dropLast.length + 1))) * τ.sizeof
        = (1 + (cap - (head + (xs.dropLast.length + 1)))) * τ.sizeof := by
            rw [Nat.add_mul, Nat.one_mul]
      _ = (cap - (head + xs.dropLast.length)) * τ.sizeof :=
            congrArg (· * τ.sizeof) (by omega)
  · irevert Hseg; simp only [hw, ↓reduceIte]
    iintro ⟨HelL, ⟨%spareM, %hlM, HslM⟩, HelR⟩
    by_cases heq_sum : head + xs.dropLast.length = cap
    · have hslot_eq : dequePushBackSlot cap head xs.dropLast.length = 0 := by
        dsimp only [dequePushBackSlot]; rw [ite_eq_left (by omega)]; omega
      rw [hslot_eq, Nat.zero_mul]
      have hn₁_eq : cap - head = xs.dropLast.length := by omega
      have hdrop_y : xs.drop (cap - head) = [xs.getLast hne] := by
        conv => lhs; rw [hxs_eq, hn₁_eq]
        exact List.drop_left
      have htake_y : xs.take (cap - head) = xs.dropLast := by
        conv => lhs; rw [hxs_eq, hn₁_eq]
        exact List.take_left
      irevert HelL HelR
      rw [hdrop_y, htake_y]
      dsimp only [VecLib.vecElemsOwnAt]
      iintro ⟨Hy, _⟩ Hel'
      iframe Hy
      iintro %vs_y %hvy Hsl_y
      have hw' : head + xs.dropLast.length ≤ cap := by omega
      rw [ite_eq_left hw']
      isplitl []; · ipureintro; exact ⟨hcap, hhead, by omega⟩
      iframe Hsz Hel'
      rw [hn₁_eq, hlen_xs,
        show (xs.dropLast.length + 1) - xs.dropLast.length = 1 by omega] at hlM
      irevert HslM
      rw [hn₁_eq, hlen_xs,
        show (xs.dropLast.length + 1) - xs.dropLast.length = 1 by omega]
      iintro HslM
      isplitl [Hsl_y HslM]
      · ihave HspL' : ⟨bi, 0⟩ ↦slice (vs_y ++ spareM) $$ [Hsl_y HslM]
        · iapply (slice_join (by rw [Nat.zero_add, hvy, Nat.one_mul])) $$ Hsl_y HslM
        iexists (vs_y ++ spareM)
        iframe HspL'
        ipureintro
        rw [List.length_append, hvy, hlM]
        calc τ.sizeof + (head - 1) * τ.sizeof
            = (1 + (head - 1)) * τ.sizeof := by rw [Nat.add_mul, Nat.one_mul]
          _ = head * τ.sizeof := congrArg (· * τ.sizeof) (by omega)
      · iexists []
        isplitl []; · ipureintro; rw [List.length_nil, heq_sum, Nat.sub_self, Nat.zero_mul]
        rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
    · have hw' : ¬(head + xs.dropLast.length ≤ cap) := by omega
      have hwrap : cap ≤ head + xs.dropLast.length := by omega
      have hslot_eq : dequePushBackSlot cap head xs.dropLast.length =
          xs.dropLast.length - (cap - head) := by
        dsimp only [dequePushBackSlot]; rw [ite_eq_left hwrap]; omega
      rw [hslot_eq]
      have htake_eq : xs.take (cap - head) = xs.dropLast.take (cap - head) := by
        conv => lhs; rw [hxs_eq]
        exact List.take_append_of_le_length (by omega)
      have hdrop_eq : xs.drop (cap - head) =
          xs.dropLast.drop (cap - head) ++ [xs.getLast hne] := by
        conv => lhs; rw [hxs_eq]
        exact List.drop_append_of_le_length (by omega)
      irevert HelL HelR
      rw [htake_eq, hdrop_eq]
      iintro HelL HelR
      icases (VecLib.vecElemsOwnAt_append τ I_T γt bi (xs.dropLast.drop (cap - head))
        [xs.getLast hne] 0).mp $$ HelL with ⟨HelL', Hy_list⟩
      irevert Hy_list; dsimp only [VecLib.vecElemsOwnAt]
      rw [Nat.zero_add, List.length_drop]
      iintro ⟨Hy, _⟩
      iframe Hy
      iintro %vs_y %hvy Hsl_y
      rw [ite_eq_right hw']
      isplitl []; · ipureintro; exact ⟨hcap, hhead, by omega⟩
      iframe Hsz HelL' HelR
      rw [hlen_xs] at hlM
      irevert HslM; rw [hlen_xs]; iintro HslM
      ihave HspM' : ⟨bi, (xs.dropLast.length - (cap - head)) * τ.sizeof⟩ ↦slice (vs_y ++ spareM)
          $$ [Hsl_y HslM]
      · have hoff : (xs.dropLast.length - (cap - head)) * τ.sizeof + vs_y.length =
            ((xs.dropLast.length + 1) - (cap - head)) * τ.sizeof := by
          have h1 : (xs.dropLast.length + 1) - (cap - head) =
              (xs.dropLast.length - (cap - head)) + 1 := by omega
          rw [hvy, h1, Nat.add_mul, Nat.one_mul]
        iapply (slice_join hoff) $$ Hsl_y HslM
      iexists (vs_y ++ spareM)
      iframe HspM'
      ipureintro
      rw [List.length_append, hvy, hlM]
      calc τ.sizeof + (head - ((xs.dropLast.length + 1) - (cap - head))) * τ.sizeof
          = (1 + (head - ((xs.dropLast.length + 1) - (cap - head)))) * τ.sizeof := by
              rw [Nat.add_mul, Nat.one_mul]
        _ = (head - (xs.dropLast.length - (cap - head))) * τ.sizeof :=
              congrArg (· * τ.sizeof) (by omega)

end HeapTransitions

/-! ## Section 3: Parametric Signatures, `PL` Implementations, `ITree` Models, & `WellFormed` -/

section SignaturesAndSpecs

def dequeNewSigOf (τ : LLBC.Ty) (name : String := "deque_new") : LLBC.FunSig :=
  { name, regions := [], params := [], retTy := .adt (vecDequeSpec τ) }

def dequeLenSigOf (τ : LLBC.Ty) (name : String := "deque_len") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .ref 0 (.adt (vecDequeSpec τ)))], retTy := .int }

def dequeIsEmptySigOf (τ : LLBC.Ty) (name : String := "deque_is_empty") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .ref 0 (.adt (vecDequeSpec τ)))], retTy := .bool }

def dequePushBackSigOf (τ : LLBC.Ty) (name : String := "deque_push_back") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecDequeSpec τ))), ("x", τ)], retTy := .unit }

def dequePushFrontSigOf (τ : LLBC.Ty) (name : String := "deque_push_front") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecDequeSpec τ))), ("x", τ)], retTy := .unit }

def dequePopFrontSigOf (τ : LLBC.Ty) (name : String := "deque_pop_front") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecDequeSpec τ)))], retTy := .sum .unit τ }

def dequePopBackSigOf (τ : LLBC.Ty) (name : String := "deque_pop_back") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecDequeSpec τ)))], retTy := .sum .unit τ }

def dequeClearSigOf (τ : LLBC.Ty) (name : String := "deque_clear") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecDequeSpec τ)))], retTy := .unit }

def dequeFreeSigOf (τ : LLBC.Ty) (name : String := "deque_free") : LLBC.FunSig :=
  { name, regions := [], params := [("v", .adt (vecDequeSpec τ))], retTy := .unit }

@[reducible] def dequeSwapSigOf (τ : LLBC.Ty) (name : String := "deque_swap") : LLBC.FunSig :=
  MemSwapLib.memSwapSigOf (.adt (vecDequeSpec τ)) name

/-! ### `PL` Statements & Function Declarations (with Shared `dequeEnsureSparePL`) -/

def dequeNewPLDeclOf (_τ : LLBC.Ty) (name : String := "deque_new") : PL.FunDecl :=
  { name, params := [], locals := [], retVar := "ret", retSz := 4,
    body := .seq (.assign (.var "ret")
      (.op (.pair (.lit (.int 0))
        (.pair (.lit (.int 0)) (.pair (.lit (.int 0)) (.lit (.int 0))))))) .ret }

def dequeLenPLDeclOf (_τ : LLBC.Ty) (name : String := "deque_len") : PL.FunDecl :=
  { name, params := ["v"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.deref (.var "v")) 3) 1))) .ret }

def dequeIsEmptyPLDeclOf (_τ : LLBC.Ty) (name : String := "deque_is_empty") : PL.FunDecl :=
  { name, params := ["v"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret")
      (.binop .eq (.copy (.proj (.deref (.var "v")) 3) 1) (.lit (.int 0)))) .ret }

def dequeClearPLDeclOf (_τ : LLBC.Ty) (name : String := "deque_clear") : PL.FunDecl :=
  { name, params := ["v"], locals := [], retVar := "ret", retSz := 1,
    body :=
      .seq (.assign (.proj (.deref (.var "v")) 2) (.op (.lit (.int 0))))
        (.seq (.assign (.proj (.deref (.var "v")) 3) (.op (.lit (.int 0))))
          (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)) }

def dequeFreePLDeclOf (_τ : LLBC.Ty) (name : String := "deque_free") : PL.FunDecl :=
  { name, params := ["v"], locals := [("cap", 1), ("buf", 1)], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "cap") (.op (.copy (.proj (.var "v") 1) 1)))
      (.seq (.ite (.copy (.var "cap") 1)
          (.seq (.assign (.var "buf") (.op (.copy (.proj (.var "v") 0) 1)))
            (.free (.copy (.var "buf") 1))) .skip)
        (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)) }

/-- Generic contiguous element copy loop copying `cnt` elements (`τ.sizeof` cells each)
    from `src_base + i * τ.sizeof` to `dst_base + i * τ.sizeof` for `i = 0 .. cnt`. -/
def dequeCopyLoopStmt (τ : LLBC.Ty) : PL.Stmt :=
  .loop
    (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "i") 1) (.copy (.var "cnt") 1)))
      (.ite (.copy (.var "cond") 1)
        (.brk 0)
        (.seq (.assign (.var "off")
            (.binop .mul (.copy (.var "i") 1) (.lit (.int (τ.sizeof : Int)))))
          (.seq (.assign (.var "src_ptr")
              (.binop .add (.copy (.var "src_base") 1) (.copy (.var "off") 1)))
            (.seq (.assign (.var "dst_ptr")
                (.binop .add (.copy (.var "dst_base") 1) (.copy (.var "off") 1)))
              (.seq (.assign (.deref (.var "dst_ptr"))
                  (.op (.copy (.deref (.var "src_ptr")) τ.sizeof)))
                (.seq (.assign (.var "i") (.binop .add (.copy (.var "i") 1) (.lit (.int 1))))
                  (.cont 0))))))))

/-- Initial 1-element allocation branch when `cap == 0` (`len == 0`). -/
def dequeAllocOneBranchPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.allocDyn (.var "new_buf") (.lit (.int (τ.sizeof : Int))))
    (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
      (.seq (.assign (.proj (.deref (.var "v")) 1) (.op (.lit (.int 1))))
        (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.lit (.int 0))))
          (.seq (.assign (.var "buf") (.op (.copy (.var "new_buf") 1)))
            (.seq (.assign (.var "cap") (.op (.lit (.int 1))))
              (.assign (.var "head") (.op (.lit (.int 0)))))))))

def dequeGrowAllocPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "new_cap") (.binop .mul (.copy (.var "cap") 1) (.lit (.int 2))))
    (.seq (.assign (.var "alloc_sz")
        (.binop .mul (.copy (.var "new_cap") 1) (.lit (.int (τ.sizeof : Int)))))
      (.allocDyn (.var "new_buf") (.copy (.var "alloc_sz") 1)))

def dequeGrowCopy1PL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "n1") (.binop .sub (.copy (.var "cap") 1) (.copy (.var "head") 1)))
    (.seq (.assign (.var "off")
        (.binop .mul (.copy (.var "head") 1) (.lit (.int (τ.sizeof : Int)))))
      (.seq (.assign (.var "src_base")
          (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
        (.seq (.assign (.var "dst_base") (.op (.copy (.var "new_buf") 1)))
          (.seq (.assign (.var "cnt") (.op (.copy (.var "n1") 1)))
            (.seq (.assign (.var "i") (.op (.lit (.int 0))))
              (dequeCopyLoopStmt τ))))))

def dequeGrowCopy2PL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "src_base") (.op (.copy (.var "buf") 1)))
    (.seq (.assign (.var "off")
        (.binop .mul (.copy (.var "n1") 1) (.lit (.int (τ.sizeof : Int)))))
      (.seq (.assign (.var "dst_base")
          (.binop .add (.copy (.var "new_buf") 1) (.copy (.var "off") 1)))
        (.seq (.assign (.var "cnt") (.op (.copy (.var "head") 1)))
          (.seq (.assign (.var "i") (.op (.lit (.int 0))))
            (dequeCopyLoopStmt τ)))))

def dequeGrowFinishPL : PL.Stmt :=
  .seq (.free (.copy (.var "buf") 1))
    (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
      (.seq (.assign (.proj (.deref (.var "v")) 1) (.op (.copy (.var "new_cap") 1)))
        (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.lit (.int 0))))
          (.seq (.assign (.var "buf") (.op (.copy (.var "new_buf") 1)))
            (.seq (.assign (.var "cap") (.op (.copy (.var "new_cap") 1)))
              (.assign (.var "head") (.op (.lit (.int 0)))))))))

/-- Capacity-doubling 2-segment linearization branch when `1 ≤ cap` and `len == cap`:
    copies `n1 = cap - head` elements from `[head .. cap)` to `new_buf[0 .. n1)`,
    then `head` elements from `[0 .. head)` to `new_buf[n1 .. cap)`, frees `buf`,
    and sets `(*v).0..2` and locals `(buf, cap, head)` to `(new_buf, 2 * cap, 0)`. -/
def dequeGrowBranchPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (dequeGrowAllocPL τ)
    (.seq (dequeGrowCopy1PL τ)
      (.seq (dequeGrowCopy2PL τ) dequeGrowFinishPL))

/-- Shared capacity-ensuring prefix used by both `deque_push_back` and `deque_push_front`.
    Establishes `1 ≤ cap ∧ head < cap ∧ len < cap` with `(buf, cap, head, len)` in locals
    matching `(*v).0..3`. -/
def dequeEnsureSparePL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
    (.seq (.assign (.var "cap") (.op (.copy (.proj (.deref (.var "v")) 1) 1)))
      (.seq (.assign (.var "head") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
        (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 3) 1)))
          (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "len") 1) (.copy (.var "cap") 1)))
            (.ite (.copy (.var "cond") 1)
              (.ite (.copy (.var "cap") 1)
                (dequeGrowBranchPL τ)
                (dequeAllocOneBranchPL τ))
              .skip)))))

def dequePushBackTailPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "sum") (.binop .add (.copy (.var "head") 1) (.copy (.var "len") 1)))
    (.seq (.assign (.var "cond") (.binop .le (.copy (.var "cap") 1) (.copy (.var "sum") 1)))
      (.seq
        (.ite (.copy (.var "cond") 1)
          (.assign (.var "slot") (.binop .sub (.copy (.var "sum") 1) (.copy (.var "cap") 1)))
          (.assign (.var "slot") (.op (.copy (.var "sum") 1))))
        (.seq (.assign (.var "off")
            (.binop .mul (.copy (.var "slot") 1) (.lit (.int (τ.sizeof : Int)))))
          (.seq (.assign (.var "elem_ptr")
              (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
            (.seq (.assign (.deref (.var "elem_ptr")) (.op (.copy (.var "x") τ.sizeof)))
              (.seq (.assign (.var "new_len") (.binop .add (.copy (.var "len") 1) (.lit (.int 1))))
                (.seq (.assign (.proj (.deref (.var "v")) 3) (.op (.copy (.var "new_len") 1)))
                  (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret))))))))

def dequePushBackPLDeclOf (τ : LLBC.Ty) (name : String := "deque_push_back") : PL.FunDecl :=
  { name
    params := ["v", "x"]
    locals := [("buf", 1), ("cap", 1), ("head", 1), ("len", 1), ("cond", 1),
               ("new_cap", 1), ("alloc_sz", 1), ("new_buf", 1), ("n1", 1),
               ("src_base", 1), ("dst_base", 1), ("cnt", 1), ("i", 1), ("off", 1),
               ("src_ptr", 1), ("dst_ptr", 1), ("sum", 1), ("slot", 1),
               ("elem_ptr", 1), ("new_len", 1)]
    retVar := "ret"
    retSz := 1
    body := .seq (dequeEnsureSparePL τ) (dequePushBackTailPL τ) }

def dequePushFrontTailPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "cond") (.binop .eq (.copy (.var "head") 1) (.lit (.int 0))))
    (.seq
      (.ite (.copy (.var "cond") 1)
        (.assign (.var "new_head") (.binop .sub (.copy (.var "cap") 1) (.lit (.int 1))))
        (.assign (.var "new_head") (.binop .sub (.copy (.var "head") 1) (.lit (.int 1)))))
      (.seq (.assign (.var "off")
          (.binop .mul (.copy (.var "new_head") 1) (.lit (.int (τ.sizeof : Int)))))
        (.seq (.assign (.var "elem_ptr")
            (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
          (.seq (.assign (.deref (.var "elem_ptr")) (.op (.copy (.var "x") τ.sizeof)))
            (.seq (.assign (.var "new_len") (.binop .add (.copy (.var "len") 1) (.lit (.int 1))))
              (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.copy (.var "new_head") 1)))
                (.seq (.assign (.proj (.deref (.var "v")) 3) (.op (.copy (.var "new_len") 1)))
                  (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret))))))))

def dequePushFrontPLDeclOf (τ : LLBC.Ty) (name : String := "deque_push_front") : PL.FunDecl :=
  { name
    params := ["v", "x"]
    locals := [("buf", 1), ("cap", 1), ("head", 1), ("len", 1), ("cond", 1),
               ("new_cap", 1), ("alloc_sz", 1), ("new_buf", 1), ("n1", 1),
               ("src_base", 1), ("dst_base", 1), ("cnt", 1), ("i", 1), ("off", 1),
               ("src_ptr", 1), ("dst_ptr", 1), ("new_head", 1), ("elem_ptr", 1),
               ("new_len", 1)]
    retVar := "ret"
    retSz := 1
    body := .seq (dequeEnsureSparePL τ) (dequePushFrontTailPL τ) }

def dequePopFrontPLDeclOf (τ : LLBC.Ty) (name : String := "deque_pop_front") : PL.FunDecl :=
  { name
    params := ["v"]
    locals := [("len", 1), ("buf", 1), ("cap", 1), ("head", 1), ("off", 1),
               ("elem_ptr", 1), ("next_h", 1), ("wrap", 1), ("new_head", 1), ("new_len", 1)]
    retVar := "ret"
    retSz := (LLBC.Ty.sum .unit τ).sizeof
    body :=
      .seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 3) 1)))
        (.seq
          (.ite (.copy (.var "len") 1)
            (.seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
              (.seq (.assign (.var "cap") (.op (.copy (.proj (.deref (.var "v")) 1) 1)))
                (.seq (.assign (.var "head") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
                  (.seq (.assign (.var "off")
                      (.binop .mul (.copy (.var "head") 1) (.lit (.int (τ.sizeof : Int)))))
                    (.seq (.assign (.var "elem_ptr")
                        (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
                      (.seq (.assign (.var "next_h")
                          (.binop .add (.copy (.var "head") 1) (.lit (.int 1))))
                        (.seq (.assign (.var "wrap")
                            (.binop .eq (.copy (.var "next_h") 1) (.copy (.var "cap") 1)))
                          (.seq
                            (.ite (.copy (.var "wrap") 1)
                              (.assign (.var "new_head") (.op (.lit (.int 0))))
                              (.assign (.var "new_head") (.op (.copy (.var "next_h") 1))))
                            (.seq (.assign (.var "new_len")
                                (.binop .sub (.copy (.var "len") 1) (.lit (.int 1))))
                              (.seq (.assign (.proj (.deref (.var "v")) 2)
                                  (.op (.copy (.var "new_head") 1)))
                                (.seq (.assign (.proj (.deref (.var "v")) 3)
                                    (.op (.copy (.var "new_len") 1)))
                                  (.assign (.var "ret")
                                    (.op (.right (.copy (.deref (.var "elem_ptr")) τ.sizeof)
                                      1))))))))))))))
            (.assign (.var "ret") (.op (.left (.lit .unit) τ.sizeof))))
          .ret) }

def dequePopBackPLDeclOf (τ : LLBC.Ty) (name : String := "deque_pop_back") : PL.FunDecl :=
  { name
    params := ["v"]
    locals := [("len", 1), ("buf", 1), ("cap", 1), ("head", 1), ("new_len", 1),
               ("sum", 1), ("wrap", 1), ("slot", 1), ("off", 1), ("elem_ptr", 1)]
    retVar := "ret"
    retSz := (LLBC.Ty.sum .unit τ).sizeof
    body :=
      .seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 3) 1)))
        (.seq
          (.ite (.copy (.var "len") 1)
            (.seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
              (.seq (.assign (.var "cap") (.op (.copy (.proj (.deref (.var "v")) 1) 1)))
                (.seq (.assign (.var "head") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
                  (.seq (.assign (.var "new_len")
                      (.binop .sub (.copy (.var "len") 1) (.lit (.int 1))))
                    (.seq (.assign (.var "sum")
                        (.binop .add (.copy (.var "head") 1) (.copy (.var "new_len") 1)))
                      (.seq (.assign (.var "wrap")
                          (.binop .le (.copy (.var "cap") 1) (.copy (.var "sum") 1)))
                        (.seq
                          (.ite (.copy (.var "wrap") 1)
                            (.assign (.var "slot")
                              (.binop .sub (.copy (.var "sum") 1) (.copy (.var "cap") 1)))
                            (.assign (.var "slot") (.op (.copy (.var "sum") 1))))
                          (.seq (.assign (.var "off")
                              (.binop .mul (.copy (.var "slot") 1)
                                (.lit (.int (τ.sizeof : Int)))))
                            (.seq (.assign (.var "elem_ptr")
                                (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
                              (.seq (.assign (.proj (.deref (.var "v")) 3)
                                  (.op (.copy (.var "new_len") 1)))
                                (.assign (.var "ret")
                                  (.op (.right (.copy (.deref (.var "elem_ptr")) τ.sizeof)
                                    1)))))))))))))
            (.assign (.var "ret") (.op (.left (.lit .unit) τ.sizeof))))
          .ret) }

/-! ### Signature & `EraseReturn` Lemmas for Parametric `τ` -/

theorem vecDequeSpec_hasMutBorrows_false {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) :
    (LLBCSharp.Ty.adt (vecDequeSpec τ)).hasMutBorrows = Bool.false :=
  LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false
    (ValidVecElem.hasBorrows_vecDequeSpec hτ)

theorem dequeLenSig_noMut {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) :
    (dequeLenSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [dequeLenSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  exact vecDequeSpec_hasMutBorrows_false hτ

theorem dequeIsEmptySig_noMut {τ : LLBC.Ty} (hτ : VecLib.ValidVecElem τ = Bool.true)
    (name : String) :
    (dequeIsEmptySigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [dequeIsEmptySigOf, LLBC.FunSig.toSymbolicStub]
  simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  exact vecDequeSpec_hasMutBorrows_false hτ

theorem dequePushBackSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (dequePushBackSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [dequePushBackSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem dequePushFrontSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (dequePushFrontSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [dequePushFrontSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem dequePopFrontSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (dequePopFrontSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem dequePopBackSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (dequePopBackSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [dequePopBackSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem dequeClearSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (dequeClearSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [dequeClearSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem dequePushBackSig_backOutDataTysAt {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) (name : String) :
    (dequePushBackSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "VecDeque" (.list (VecLib.tyModel τ))] := by
  have hnb_τ := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ
  simp only [dequePushBackSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecDequeSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model,
    LLBCSharp.IrisWP.Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false 0 hnb_τ,
    LLBCSharp.Ty.projMutDataTysAt,
    LLBCSharp.IrisWP.Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false 0
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb_τ),
    List.append_nil]

theorem dequePushFrontSig_backOutDataTysAt {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) (name : String) :
    (dequePushFrontSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "VecDeque" (.list (VecLib.tyModel τ))] := by
  have hnb_τ := VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ
  simp only [dequePushFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecDequeSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model,
    LLBCSharp.IrisWP.Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false 0 hnb_τ,
    LLBCSharp.Ty.projMutDataTysAt,
    LLBCSharp.IrisWP.Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false 0
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb_τ),
    List.append_nil]

theorem dequePopFrontSig_backOutDataTysAt {τ : LLBC.Ty}
    (_hτ : VecLib.ValidVecElem τ = Bool.true) (name : String) :
    (dequePopFrontSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "VecDeque" (.list (VecLib.tyModel τ))] := by
  simp only [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecDequeSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBCSharp.Ty.projMutDataTysAt,
    List.append_nil]

theorem dequePopFrontSig_retMutDataTysAt {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) (name : String) :
    (dequePopFrontSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0 = [] := by
  have hnb_ret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ]
  dsimp only [dequePopFrontSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
  simp only [LLBCSharp.Ty.mutBorrowDataTysAt,
    LLBCSharp.IrisWP.Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false 0 hnb_ret,
    LLBCSharp.IrisWP.Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false 0
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb_ret),
    List.append_nil]

theorem dequePopBackSig_backOutDataTysAt {τ : LLBC.Ty}
    (_hτ : VecLib.ValidVecElem τ = Bool.true) (name : String) :
    (dequePopBackSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "VecDeque" (.list (VecLib.tyModel τ))] := by
  simp only [dequePopBackSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecDequeSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBCSharp.Ty.projMutDataTysAt,
    List.append_nil]

theorem dequePopBackSig_retMutDataTysAt {τ : LLBC.Ty}
    (hτ : VecLib.ValidVecElem τ = Bool.true) (name : String) :
    (dequePopBackSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0 = [] := by
  have hnb_ret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, VecLib.ValidVecElem.hasBorrows_toSymbolicTy hτ]
  dsimp only [dequePopBackSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
  simp only [LLBCSharp.Ty.mutBorrowDataTysAt,
    LLBCSharp.IrisWP.Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false 0 hnb_ret,
    LLBCSharp.IrisWP.Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false 0
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb_ret),
    List.append_nil]

theorem dequeClearSig_backOutDataTysAt {τ : LLBC.Ty}
    (_hτ : VecLib.ValidVecElem τ = Bool.true) (name : String) :
    (dequeClearSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "VecDeque" (.list (VecLib.tyModel τ))] := by
  simp only [dequeClearSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecDequeSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBCSharp.Ty.projMutDataTysAt,
    List.append_nil]

/-! ### Pure `ITree` `Core` & `FnLean` Models -/

def dequeNewCore (τ : LLBC.Ty) :
    Unit → ITree (BaseE ⊕ₑ EmptyE) (List (VecLib.tyModel τ).LeanTy) :=
  fun _ => .ret []

def dequeLenCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def dequeIsEmptyCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy → ITree (BaseE ⊕ₑ EmptyE) Bool :=
  fun xs => .ret xs.isEmpty

def dequePushBackCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) →
      ITree (BaseE ⊕ₑ EmptyE)
        (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (VecLib.tyModel τ).LeanTy))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [VecLib.elemToModel τ x]))

def dequePushFrontCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) →
      ITree (BaseE ⊕ₑ EmptyE)
        (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (VecLib.tyModel τ).LeanTy))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (VecLib.elemToModel τ x :: xs))

def dequePopFrontCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) ×
          (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (VecLib.tyModel τ).LeanTy))) :=
  fun xs =>
    match xs with
    | [] => .ret (.inl (), fun _ => .ret [])
    | x :: xs' => .ret (.inr (VecLib.modelToElem τ x), fun _ => .ret xs')

def dequePopBackCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) ×
          (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (VecLib.tyModel τ).LeanTy))) :=
  fun xs =>
    if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (VecLib.modelToElem τ (xs.getLast h)), fun _ => .ret xs.dropLast)

def dequeClearCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy →
      ITree (BaseE ⊕ₑ EmptyE)
        (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (VecLib.tyModel τ).LeanTy))) :=
  fun _ => .ret ((), fun _ => .ret [])

def dequeFreeCore (τ : LLBC.Ty) :
    List (VecLib.tyModel τ).LeanTy → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

def dequeNewFnOf (τ : LLBC.Ty) (name : String := "deque_new") :
    LLBCSharp.FnLean EmptyE (dequeNewSigOf τ name).toSymbolicStub :=
  fun u =>
    cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
        (UnsafeAutomation.eraseReturn_noRegions (E := EmptyE) rfl).symm)
      (dequeNewCore τ u)

def dequeLenFnOf (τ : LLBC.Ty) (name : String := "deque_len") :
    LLBCSharp.FnLean EmptyE (dequeLenSigOf τ name).toSymbolicStub :=
  fun xs =>
    if hτ : VecLib.ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (by rw [LLBCSharp.EraseReturn,
                UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                  (dequeLenSig_noMut hτ name)]
              rfl))
        (dequeLenCore τ xs)
    else
      ITree.abort

def dequeIsEmptyFnOf (τ : LLBC.Ty) (name : String := "deque_is_empty") :
    LLBCSharp.FnLean EmptyE (dequeIsEmptySigOf τ name).toSymbolicStub :=
  fun xs =>
    if hτ : VecLib.ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (by rw [LLBCSharp.EraseReturn,
                UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                  (dequeIsEmptySig_noMut hτ name)]
              rfl))
        (dequeIsEmptyCore τ xs)
    else
      ITree.abort

def dequePushBackFnOf (τ : LLBC.Ty) (name : String := "deque_push_back") :
    LLBCSharp.FnLean EmptyE (dequePushBackSigOf τ name).toSymbolicStub :=
  fun args =>
    if hτ : VecLib.ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePushBackSig_hasNonStaticMut τ name) rfl rfl
            (dequePushBackSig_backOutDataTysAt hτ name)).symm)
        (dequePushBackCore τ args)
    else
      ITree.abort

def dequePushFrontFnOf (τ : LLBC.Ty) (name : String := "deque_push_front") :
    LLBCSharp.FnLean EmptyE (dequePushFrontSigOf τ name).toSymbolicStub :=
  fun args =>
    if hτ : VecLib.ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePushFrontSig_hasNonStaticMut τ name) rfl rfl
            (dequePushFrontSig_backOutDataTysAt hτ name)).symm)
        (dequePushFrontCore τ args)
    else
      ITree.abort

def dequePopFrontFnOf (τ : LLBC.Ty) (name : String := "deque_pop_front") :
    LLBCSharp.FnLean EmptyE (dequePopFrontSigOf τ name).toSymbolicStub :=
  fun xs =>
    if hτ : VecLib.ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePopFrontSig_hasNonStaticMut τ name) rfl
            (dequePopFrontSig_retMutDataTysAt hτ name)
            (dequePopFrontSig_backOutDataTysAt hτ name)).symm)
        (dequePopFrontCore τ xs)
    else
      ITree.abort

def dequePopBackFnOf (τ : LLBC.Ty) (name : String := "deque_pop_back") :
    LLBCSharp.FnLean EmptyE (dequePopBackSigOf τ name).toSymbolicStub :=
  fun xs =>
    if hτ : VecLib.ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequePopBackSig_hasNonStaticMut τ name) rfl
            (dequePopBackSig_retMutDataTysAt hτ name)
            (dequePopBackSig_backOutDataTysAt hτ name)).symm)
        (dequePopBackCore τ xs)
    else
      ITree.abort

def dequeClearFnOf (τ : LLBC.Ty) (name : String := "deque_clear") :
    LLBCSharp.FnLean EmptyE (dequeClearSigOf τ name).toSymbolicStub :=
  fun xs =>
    if hτ : VecLib.ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (dequeClearSig_hasNonStaticMut τ name) rfl rfl
            (dequeClearSig_backOutDataTysAt hτ name)).symm)
        (dequeClearCore τ xs)
    else
      ITree.abort

def dequeFreeFnOf (τ : LLBC.Ty) (name : String := "deque_free") :
    LLBCSharp.FnLean EmptyE (dequeFreeSigOf τ name).toSymbolicStub :=
  fun xs =>
    cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
        (UnsafeAutomation.eraseReturn_noRegions (E := EmptyE) rfl).symm)
      (dequeFreeCore τ xs)

theorem dequeNewCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequeNewCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem dequeLenCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequeLenCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem dequeIsEmptyCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequeIsEmptyCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem dequePushBackCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequePushBackCore τ) :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem dequePushFrontCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequePushFrontCore τ) :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem dequePopFrontCore_noUnwind (τ : LLBC.Ty)
    [LLBCSharp.HasDeepNoUnwind (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))]
    (helem : ∀ x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ),
      LLBCSharp.HasDeepNoUnwind.deepNoUnwind x := by intro; trivial) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequePopFrontCore τ) := by
  intro xs
  cases xs with
  | nil => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  | cons _ _ => exact LLBCSharp.noUnwindWith_ret ⟨helem _, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem dequePopBackCore_noUnwind (τ : LLBC.Ty)
    [LLBCSharp.HasDeepNoUnwind (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))]
    (helem : ∀ x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ),
      LLBCSharp.HasDeepNoUnwind.deepNoUnwind x := by intro; trivial) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequePopBackCore τ) := by
  intro xs
  dsimp only [dequePopBackCore]
  split
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  · exact LLBCSharp.noUnwindWith_ret ⟨helem _, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem dequeClearCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequeClearCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem dequeFreeCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (dequeFreeCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

/-! ### `ExternFun` Packagers (`*ExternOf`) & `WellFormed` Proofs -/

abbrev dequeNewExternOf (τ : LLBC.Ty) (name : String := "deque_new") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequeNewSigOf τ name) (dequeNewPLDeclOf τ name) (dequeNewFnOf τ name)

abbrev dequeLenExternOf (τ : LLBC.Ty) (name : String := "deque_len") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequeLenSigOf τ name) (dequeLenPLDeclOf τ name) (dequeLenFnOf τ name)

abbrev dequeIsEmptyExternOf (τ : LLBC.Ty) (name : String := "deque_is_empty") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequeIsEmptySigOf τ name) (dequeIsEmptyPLDeclOf τ name)
    (dequeIsEmptyFnOf τ name)

abbrev dequePushBackExternOf (τ : LLBC.Ty) (name : String := "deque_push_back") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequePushBackSigOf τ name) (dequePushBackPLDeclOf τ name)
    (dequePushBackFnOf τ name)

abbrev dequePushFrontExternOf (τ : LLBC.Ty) (name : String := "deque_push_front") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequePushFrontSigOf τ name) (dequePushFrontPLDeclOf τ name)
    (dequePushFrontFnOf τ name)

abbrev dequePopFrontExternOf (τ : LLBC.Ty) (name : String := "deque_pop_front") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequePopFrontSigOf τ name) (dequePopFrontPLDeclOf τ name)
    (dequePopFrontFnOf τ name)

abbrev dequePopBackExternOf (τ : LLBC.Ty) (name : String := "deque_pop_back") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequePopBackSigOf τ name) (dequePopBackPLDeclOf τ name)
    (dequePopBackFnOf τ name)

abbrev dequeClearExternOf (τ : LLBC.Ty) (name : String := "deque_clear") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequeClearSigOf τ name) (dequeClearPLDeclOf τ name) (dequeClearFnOf τ name)

abbrev dequeFreeExternOf (τ : LLBC.Ty) (name : String := "deque_free") : ExternFun EmptyE :=
  ExternFun.ofFnLean (dequeFreeSigOf τ name) (dequeFreePLDeclOf τ name) (dequeFreeFnOf τ name)

/-- `deque_swap` thin wrapper over `MemSwapLib.memSwapExternOf (.adt (vecDequeSpec τ))`. -/
@[reducible] def dequeSwapExternOf {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "deque_swap") : ExternFun Eff :=
  MemSwapLib.memSwapExternOf (.adt (vecDequeSpec τ)) name

/-- Bundle all 10 `VecDeque<τ>` externs (9 ring-buffer operations + `deque_swap`)
    with optional custom function names. -/
def dequeExternFunsOf (τ : LLBC.Ty)
    (newName : String := "deque_new")
    (lenName : String := "deque_len")
    (isEmptyName : String := "deque_is_empty")
    (pushBackName : String := "deque_push_back")
    (pushFrontName : String := "deque_push_front")
    (popFrontName : String := "deque_pop_front")
    (popBackName : String := "deque_pop_back")
    (clearName : String := "deque_clear")
    (freeName : String := "deque_free")
    (swapName : String := "deque_swap") : List (ExternFun EmptyE) :=
  [dequeNewExternOf τ newName, dequeLenExternOf τ lenName,
   dequeIsEmptyExternOf τ isEmptyName, dequePushBackExternOf τ pushBackName,
   dequePushFrontExternOf τ pushFrontName, dequePopFrontExternOf τ popFrontName,
   dequePopBackExternOf τ popBackName, dequeClearExternOf τ clearName,
   dequeFreeExternOf τ freeName, dequeSwapExternOf τ swapName]

theorem dequeNew_wellFormed (τ : LLBC.Ty) (name : String := "deque_new") :
    (dequeNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequeNewExternOf, ExternFun.ofFnLean, dequeNewSigOf, dequeNewPLDeclOf, List.map];
     decide)

theorem dequeLen_wellFormed (τ : LLBC.Ty) (name : String := "deque_len") :
    (dequeLenExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequeLenExternOf, ExternFun.ofFnLean, dequeLenSigOf, dequeLenPLDeclOf, List.map];
     decide)

theorem dequeIsEmpty_wellFormed (τ : LLBC.Ty) (name : String := "deque_is_empty") :
    (dequeIsEmptyExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequeIsEmptyExternOf, ExternFun.ofFnLean, dequeIsEmptySigOf,
      dequeIsEmptyPLDeclOf, List.map]; decide)

theorem dequePushBack_wellFormed (τ : LLBC.Ty) (name : String := "deque_push_back") :
    (dequePushBackExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequePushBackExternOf, ExternFun.ofFnLean, dequePushBackSigOf,
      dequePushBackPLDeclOf, List.map]; decide)

theorem dequePushFront_wellFormed (τ : LLBC.Ty) (name : String := "deque_push_front") :
    (dequePushFrontExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequePushFrontExternOf, ExternFun.ofFnLean, dequePushFrontSigOf,
      dequePushFrontPLDeclOf, List.map]; decide)

theorem dequePopFront_wellFormed (τ : LLBC.Ty) (name : String := "deque_pop_front") :
    (dequePopFrontExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequePopFrontExternOf, ExternFun.ofFnLean, dequePopFrontSigOf,
      dequePopFrontPLDeclOf, List.map]; decide)

theorem dequePopBack_wellFormed (τ : LLBC.Ty) (name : String := "deque_pop_back") :
    (dequePopBackExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequePopBackExternOf, ExternFun.ofFnLean, dequePopBackSigOf,
      dequePopBackPLDeclOf, List.map]; decide)

theorem dequeClear_wellFormed (τ : LLBC.Ty) (name : String := "deque_clear") :
    (dequeClearExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequeClearExternOf, ExternFun.ofFnLean, dequeClearSigOf, dequeClearPLDeclOf,
      List.map]; decide)

theorem dequeFree_wellFormed (τ : LLBC.Ty) (name : String := "deque_free") :
    (dequeFreeExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [dequeFreeExternOf, ExternFun.ofFnLean, dequeFreeSigOf, dequeFreePLDeclOf,
      List.map]; decide)

theorem dequeSwap_wellFormed {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "deque_swap") :
    (dequeSwapExternOf (Eff := Eff) τ name).WellFormed :=
  MemSwapLib.memSwapExternOf_wellFormed (.adt (vecDequeSpec τ)) name

end SignaturesAndSpecs

/-! ## Section 4: Low-Level `PL` Body Weakest Preconditions -/

section PLBodyWPs

theorem pointsToSlice_quad_elim {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ c₃ : PL.Cell) :
    (a ↦slice{dq} [c₀, c₁, c₂, c₃] : IProp GF) ⊢
      (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗
      (a.shift 2 ↦cell{dq} c₂) ∗ (a.shift 3 ↦cell{dq} c₃) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq,
    PL.Addr.shift_shift, show (1 : Nat) + 1 = 2 from rfl,
    PL.Addr.shift_shift, show (2 : Nat) + 1 = 3 from rfl]

theorem pointsToSlice_quad_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ c₃ : PL.Cell) :
    (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗
    (a.shift 2 ↦cell{dq} c₂) ∗ (a.shift 3 ↦cell{dq} c₃) ⊢
      (a ↦slice{dq} [c₀, c₁, c₂, c₃] : IProp GF) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq,
    PL.Addr.shift_shift, show (1 : Nat) + 1 = 2 from rfl,
    PL.Addr.shift_shift, show (2 : Nat) + 1 = 3 from rfl]

theorem wp_dequeNew_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {retBlock : PL.BlockId}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 4) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot, .bot, .bot]) -∗
      ▷ Φ (.val [.lit (.int 0), .lit (.int 0), .lit (.int 0), .lit (.int 0)]) -∗
      WP (PL.Iris.Expr.callWrap [] retBlock 4
          (PL.Iris.toRuntimeStmt calleeEnv (dequeNewPLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl HΦ
  dsimp only [dequeNewPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hret]; dsimp only
  pl_steps
  iexact HΦ

theorem wp_dequeLen_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v retBlock : PL.BlockId} {a : PL.Addr}
    {q : Qp} {c₀ c₁ c₂ : PL.Cell} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_v, [.ptr a])] -∗
      (a ↦slice{.own q} [c₀, c₁, c₂, .lit (.int (len_xs : Int))]) -∗
      ((a ↦slice{.own q} [c₀, c₁, c₂, .lit (.int (len_xs : Int))]) -∗
        Φ (.val [.lit (.int (len_xs : Int))])) -∗
      WP (PL.Iris.Expr.callWrap [b_v] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (dequeLenPLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, _⟩ Ha_sl HΦ
  dsimp only [dequeLenPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hret]; dsimp only
  pl_steps
  iapply HΦ $$ Ha_sl

theorem wp_dequeIsEmpty_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v retBlock : PL.BlockId} {a : PL.Addr}
    {q : Qp} {c₀ c₁ c₂ : PL.Cell} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_v, [.ptr a])] -∗
      (a ↦slice{.own q} [c₀, c₁, c₂, .lit (.int (len_xs : Int))]) -∗
      ((a ↦slice{.own q} [c₀, c₁, c₂, .lit (.int (len_xs : Int))]) -∗
        Φ (.val [.lit (.int (if (len_xs : Int) = 0 then 1 else 0))])) -∗
      WP (PL.Iris.Expr.callWrap [b_v] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (dequeIsEmptyPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, _⟩ Ha_sl HΦ
  dsimp only [dequeIsEmptyPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  pl_steps
  iapply HΦ $$ Ha_sl

theorem wp_dequeClear_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v retBlock : PL.BlockId} {a : PL.Addr}
    {c₀ c₁ c₂ c₃ : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_v, [.ptr a])] -∗
      (a ↦slice [c₀, c₁, c₂, c₃]) -∗
      ((a ↦slice [c₀, c₁, .lit (.int 0), .lit (.int 0)]) -∗
        Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap [b_v] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (dequeClearPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, _⟩ Ha_sl HΦ
  icases (pointsToSlice_quad_elim a (.own 1) c₀ c₁ c₂ c₃) $$ Ha_sl with ⟨Ha0, Ha1, Ha2, Ha3⟩
  dsimp only [dequeClearPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hret]; dsimp only
  pl_steps
  ihave Ha_new : a ↦slice [c₀, c₁, .lit (.int 0), .lit (.int 0)] $$ [Ha0 Ha1 Ha2 Ha3]
  · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
  iapply HΦ $$ Ha_new

theorem wp_dequeFree_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock : PL.BlockId}
    {c₀ c₂ c₃ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [c₀, .lit (.int 0), c₂, c₃]), (b_cap, [.bot]), (b_buf, [.bot])] -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (dequeFreePLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩ HΦ
  dsimp only [dequeFreePLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  pl_steps
  iexact HΦ

theorem wp_dequeFree_pl_body_buf {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock bi : PL.BlockId}
    {cap bsz : Nat} {c₂ c₃ : PL.Cell} {buf_cells : PL.PLVal}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hcap_pos : 1 ≤ cap) (hlen_buf : buf_cells.length = bsz)
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), c₂, c₃]),
         (b_cap, [.bot]), (b_buf, [.bot])] -∗
      (bi ↦sz bsz) -∗
      (⟨bi, 0⟩ ↦slice buf_cells) -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (dequeFreePLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩
    Hbi_sz Hbi_sl HΦ
  dsimp only [dequeFreePLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hbuf, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  pl_steps
  iexact HΦ

theorem wp_dequePopFront_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_off b_elemPtr b_nextH b_wrap b_newHead b_newLen
     retBlock : PL.BlockId}
    {a : PL.Addr} {c₀ c₁ c₂ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hlen : calleeEnv "len" = some b_len)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot]), (b_nextH, [.bot]),
         (b_wrap, [.bot]), (b_newHead, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [c₀, c₁, c₂, .lit (.int 0)]) -∗
      ((a ↦slice [c₀, c₁, c₂, .lit (.int 0)]) -∗
        Φ (.val (.false :: .lit .unit :: List.replicate (τ.sizeof - 1) .bot))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_off, b_elemPtr, b_nextH,
           b_wrap, b_newHead, b_newLen]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopFrontPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  have hpos := τ.sizeof_pos
  have hmax : max 1 τ.sizeof = τ.sizeof := Nat.max_eq_right hpos
  have hret_sz : (LLBC.Ty.sum .unit τ).sizeof = 1 + τ.sizeof := by
    simp [LLBC.Ty.sizeof, hmax]
  have hne_ret : List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  have hlen_val :
      ([PL.Cell.false, .lit .unit] ++ List.replicate (τ.sizeof - 1) PL.Cell.bot).length =
        (List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot).length := by
    simp [hret_sz]; omega
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hbhead_sz, Hbhead_sl, Hboff_sz, Hboff_sl, Hbelem_sz, Hbelem_sl, Hbnh_sz, Hbnh_sl,
     Hbw_sz, Hbw_sl, Hbnhead_sz, Hbnhead_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl HΦ
  dsimp only [dequePopFrontPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof]
  rw [hv, hlen, hret, hmax]; dsimp only
  pl_steps
  iapply HΦ $$ Ha_sl

theorem wp_dequePopFront_pl_body_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_off b_elemPtr b_nextH b_wrap b_newHead b_newLen
     retBlock bi : PL.BlockId}
    {a : PL.Addr} {cap head new_len : Nat} {vs_first : PL.PLVal}
    (hlen_first : vs_first.length = τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hhead : calleeEnv "head" = some b_head) (hoff : calleeEnv "off" = some b_off)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnh : calleeEnv "next_h" = some b_nextH)
    (hwrap : calleeEnv "wrap" = some b_wrap) (hnhead : calleeEnv "new_head" = some b_newHead)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot]), (b_nextH, [.bot]),
         (b_wrap, [.bot]), (b_newHead, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (head : Int)),
                 .lit (.int ((new_len + 1 : Nat) : Int))]) -∗
      (⟨bi, head * τ.sizeof⟩ ↦slice vs_first) -∗
      ((a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)),
                  .lit (.int ((dequePopFrontHead cap head : Nat) : Int)),
                  .lit (.int (new_len : Int))]) -∗
        (⟨bi, head * τ.sizeof⟩ ↦slice vs_first) -∗
        Φ (.val (.true :: vs_first))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_off, b_elemPtr, b_nextH,
           b_wrap, b_newHead, b_newLen]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopFrontPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  have hpos := τ.sizeof_pos
  have hmax1 : max 1 τ.sizeof = τ.sizeof := Nat.max_eq_right hpos
  have hmax2 : max τ.sizeof 1 = τ.sizeof := Nat.max_eq_left hpos
  have hret_sz : (LLBC.Ty.sum .unit τ).sizeof = 1 + τ.sizeof := by
    simp [LLBC.Ty.sizeof, hmax1]
  have hne_first : vs_first ≠ [] := by intro h; subst h; simp at hlen_first; omega
  have hne_ret : List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  have hlen_val :
      (PL.Cell.true :: vs_first).length =
        (List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot).length := by
    simp [hret_sz, hlen_first]; omega
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hbhead_sz, Hbhead_sl, Hboff_sz, Hboff_sl, Hbelem_sz, Hbelem_sl, Hbnh_sz, Hbnh_sl,
     Hbw_sz, Hbw_sl, Hbnhead_sz, Hbnhead_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl Hfirst HΦ
  icases (pointsToSlice_quad_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (head : Int))) (.lit (.int ((new_len + 1 : Nat) : Int)))) $$ Ha_sl
    with ⟨Ha0, Ha1, Ha2, Ha3⟩
  dsimp only [dequePopFrontPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof]
  rw [hv, hlen, hbuf, hcap, hhead, hoff, helem, hnh, hwrap, hnhead, hnl, hret,
    hmax2, Nat.sub_self, List.replicate_zero]
  dsimp only
  pl_steps
  try rw [PL.Addr.shift_zero]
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
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (head : Int) + 1 = ((head + 1 : Nat) : Int) by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  by_cases hlast : head + 1 = cap
  · have heq_int : ((head + 1 : Nat) : Int) = (cap : Int) := by omega
    simp only [heq_int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((new_len + 1 : Nat) : Int) - 1 = (new_len : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    rw [List.append_nil]
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)),
        .lit (.int ((dequePopFrontHead cap head : Nat) : Int)),
        .lit (.int (new_len : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · simp only [dequePopFrontHead, hlast, ↓reduceIte]
      iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ Ha_new Hfirst
  · have hne_int : ((head + 1 : Nat) : Int) ≠ (cap : Int) := by omega
    simp only [hne_int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((new_len + 1 : Nat) : Int) - 1 = (new_len : Int) by omega]
    dsimp only [PL.PLVal.int]
    pl_steps
    rw [List.append_nil]
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)),
        .lit (.int ((dequePopFrontHead cap head : Nat) : Int)),
        .lit (.int (new_len : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · simp only [dequePopFrontHead, hlast, ↓reduceIte]
      iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ Ha_new Hfirst

theorem wp_dequePopBack_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_newLen b_sum b_wrap b_slot b_off b_elemPtr
     retBlock : PL.BlockId}
    {a : PL.Addr} {c₀ c₁ c₂ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hlen : calleeEnv "len" = some b_len)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_newLen, [.bot]), (b_sum, [.bot]), (b_wrap, [.bot]),
         (b_slot, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice [c₀, c₁, c₂, .lit (.int 0)]) -∗
      ((a ↦slice [c₀, c₁, c₂, .lit (.int 0)]) -∗
        Φ (.val (.false :: .lit .unit :: List.replicate (τ.sizeof - 1) .bot))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_newLen, b_sum, b_wrap,
           b_slot, b_off, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopBackPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  have hpos := τ.sizeof_pos
  have hmax : max 1 τ.sizeof = τ.sizeof := Nat.max_eq_right hpos
  have hret_sz : (LLBC.Ty.sum .unit τ).sizeof = 1 + τ.sizeof := by
    simp [LLBC.Ty.sizeof, hmax]
  have hne_ret : List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  have hlen_val :
      ([PL.Cell.false, .lit .unit] ++ List.replicate (τ.sizeof - 1) PL.Cell.bot).length =
        (List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot).length := by
    simp [hret_sz]; omega
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hbhead_sz, Hbhead_sl, Hbnl_sz, Hbnl_sl, Hbsum_sz, Hbsum_sl, Hbw_sz, Hbw_sl,
     Hbslot_sz, Hbslot_sl, Hboff_sz, Hboff_sl, Hbelem_sz, Hbelem_sl, _⟩ Ha_sl HΦ
  dsimp only [dequePopBackPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof]
  rw [hv, hlen, hret, hmax]; dsimp only
  pl_steps
  iapply HΦ $$ Ha_sl

theorem wp_dequePopBack_pl_body_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_buf b_cap b_head b_newLen b_sum b_wrap b_slot b_off b_elemPtr
     retBlock bi : PL.BlockId}
    {a : PL.Addr} {cap head new_len : Nat} {vs_last : PL.PLVal}
    (hlen_last : vs_last.length = τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hhead : calleeEnv "head" = some b_head) (hnl : calleeEnv "new_len" = some b_newLen)
    (hsum : calleeEnv "sum" = some b_sum) (hwrap : calleeEnv "wrap" = some b_wrap)
    (hslot : calleeEnv "slot" = some b_slot) (hoff : calleeEnv "off" = some b_off)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_head, [.bot]), (b_newLen, [.bot]), (b_sum, [.bot]), (b_wrap, [.bot]),
         (b_slot, [.bot]), (b_off, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (head : Int)),
                 .lit (.int ((new_len + 1 : Nat) : Int))]) -∗
      (⟨bi, dequePushBackSlot cap head new_len * τ.sizeof⟩ ↦slice vs_last) -∗
      ((a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (head : Int)),
                  .lit (.int (new_len : Int))]) -∗
        (⟨bi, dequePushBackSlot cap head new_len * τ.sizeof⟩ ↦slice vs_last) -∗
        Φ (.val (.true :: vs_last))) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_len, b_buf, b_cap, b_head, b_newLen, b_sum, b_wrap,
           b_slot, b_off, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (dequePopBackPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  have hpos := τ.sizeof_pos
  have hmax1 : max 1 τ.sizeof = τ.sizeof := Nat.max_eq_right hpos
  have hmax2 : max τ.sizeof 1 = τ.sizeof := Nat.max_eq_left hpos
  have hret_sz : (LLBC.Ty.sum .unit τ).sizeof = 1 + τ.sizeof := by
    simp [LLBC.Ty.sizeof, hmax1]
  have hne_last : vs_last ≠ [] := by intro h; subst h; simp at hlen_last; omega
  have hne_ret : List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  have hlen_val :
      (PL.Cell.true :: vs_last).length =
        (List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot).length := by
    simp [hret_sz, hlen_last]; omega
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hbhead_sz, Hbhead_sl, Hbnl_sz, Hbnl_sl, Hbsum_sz, Hbsum_sl, Hbw_sz, Hbw_sl,
     Hbslot_sz, Hbslot_sl, Hboff_sz, Hboff_sl, Hbelem_sz, Hbelem_sl, _⟩ Ha_sl Hlast HΦ
  icases (pointsToSlice_quad_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (head : Int))) (.lit (.int ((new_len + 1 : Nat) : Int)))) $$ Ha_sl
    with ⟨Ha0, Ha1, Ha2, Ha3⟩
  dsimp only [dequePopBackPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof]
  rw [hv, hlen, hbuf, hcap, hhead, hnl, hsum, hwrap, hslot, hoff, helem, hret,
    hmax2, Nat.sub_self, List.replicate_zero]
  dsimp only
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show ((new_len + 1 : Nat) : Int) - 1 = (new_len : Int) by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (head : Int) + (new_len : Int) = ((head + new_len : Nat) : Int) by omega]
  try dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  by_cases hle : cap ≤ head + new_len
  · have hle_int : (cap : Int) ≤ ((head + new_len : Nat) : Int) := by omega
    have hslot_eq : dequePushBackSlot cap head new_len = head + new_len - cap := by
      simp [dequePushBackSlot, hle]
    rw [hslot_eq]
    simp only [hle_int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((head + new_len : Nat) : Int) - (cap : Int) =
        ((head + new_len - cap : Nat) : Int) by omega]
    try dsimp only [PL.PLVal.int]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((head + new_len - cap : Nat) : Int) * (τ.sizeof : Int) =
        (((head + new_len - cap) * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul (head + new_len - cap) τ.sizeof).symm]
    try dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi, 0⟩ : PL.Addr).shift ((head + new_len - cap) * τ.sizeof) =
        ⟨bi, (head + new_len - cap) * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    rw [List.append_nil]
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (head : Int)),
        .lit (.int (new_len : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ Ha_new Hlast
  · have hnle_int : ¬((cap : Int) ≤ ((head + new_len : Nat) : Int)) := by omega
    have hslot_eq : dequePushBackSlot cap head new_len = head + new_len := by
      simp [dequePushBackSlot, hle]
    rw [hslot_eq]
    simp only [hnle_int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((head + new_len : Nat) : Int) * (τ.sizeof : Int) =
        (((head + new_len) * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul (head + new_len) τ.sizeof).symm]
    try dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi, 0⟩ : PL.Addr).shift ((head + new_len) * τ.sizeof) =
        ⟨bi, (head + new_len) * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    rw [List.append_nil]
    ihave Ha_new : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (head : Int)),
        .lit (.int (new_len : Int))] $$ [Ha0 Ha1 Ha2 Ha3]
    · iapply pointsToSlice_quad_intro; iframe Ha0 Ha1 Ha2 Ha3
    iapply HΦ $$ Ha_new Hlast

theorem deque_replicate_add {α : Type} (a : α) :
    ∀ m n : Nat, List.replicate (m + n) a = List.replicate m a ++ List.replicate n a
  | 0, _ => by simp
  | m + 1, n => by rw [Nat.succ_add, List.replicate_succ, deque_replicate_add a m n,
    List.replicate_succ, List.cons_append]

theorem twp_deque_copy_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty}
    {calleeEnv : PL.Iris.VarEnv}
    {b_cond b_i b_cnt b_off b_srcBase b_srcPtr b_dstBase b_dstPtr : PL.BlockId}
    {bi_src bi_dst : PL.BlockId} {src_start dst_start : Nat}
    (hcond : calleeEnv "cond" = some b_cond) (hi : calleeEnv "i" = some b_i)
    (hcnt : calleeEnv "cnt" = some b_cnt) (hoff : calleeEnv "off" = some b_off)
    (hsrcB : calleeEnv "src_base" = some b_srcBase) (hsrc : calleeEnv "src_ptr" = some b_srcPtr)
    (hdstB : calleeEnv "dst_base" = some b_dstBase) (hdst : calleeEnv "dst_ptr" = some b_dstPtr) :
    ∀ (n_todo idx_cur cnt_total : Nat) (cells_todo : PL.PLVal),
      cnt_total = idx_cur + n_todo →
      cells_todo.length = n_todo * τ.sizeof →
      ∀ (c_cond c_off c_src c_dst : PL.Cell) {Φ : PL.Iris.RtVal → IProp GF},
    ⊢@{IProp GF}
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (idx_cur : Int))) -∗
      (⟨b_cnt, 0⟩ ↦cell .lit (.int (cnt_total : Int))) -∗ (⟨b_off, 0⟩ ↦cell c_off) -∗
      (⟨b_srcBase, 0⟩ ↦cell .ptr ⟨bi_src, src_start⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src) -∗
      (⟨b_dstBase, 0⟩ ↦cell .ptr ⟨bi_dst, dst_start⟩) -∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst) -∗
      (⟨bi_src, src_start + idx_cur * τ.sizeof⟩ ↦slice cells_todo) -∗
      (⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩ ↦slice List.replicate (n_todo * τ.sizeof) .bot) -∗
      (∀ c_off' c_src' c_dst',
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (cnt_total : Int))) -∗
        (⟨b_cnt, 0⟩ ↦cell .lit (.int (cnt_total : Int))) -∗ (⟨b_off, 0⟩ ↦cell c_off') -∗
        (⟨b_srcBase, 0⟩ ↦cell .ptr ⟨bi_src, src_start⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src') -∗
        (⟨b_dstBase, 0⟩ ↦cell .ptr ⟨bi_dst, dst_start⟩) -∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst') -∗
        (⟨bi_src, src_start + idx_cur * τ.sizeof⟩ ↦slice cells_todo) -∗
        (⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩ ↦slice cells_todo) -∗ Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequeCopyLoopStmt τ)) @ st ; E [{ Φ }] := by
  have hpos := τ.sizeof_pos
  intro n_todo
  induction n_todo with
  | zero =>
    intro idx_cur cnt_total cells_todo hlen_eq hcells c_cond c_off c_src c_dst Φ
    have hidx : idx_cur = cnt_total := by omega
    subst hidx
    have hnil : cells_todo = [] := List.eq_nil_of_length_eq_zero (by simpa using hcells)
    subst hnil
    iintro Hbcond Hbi Hbcnt Hboff HbsrcB Hbsrc HbdstB Hbdst Hsrc_sl Hdst_sl HΦ
    dsimp only [dequeCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hcnt]; dsimp only
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    simp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    irevert Hdst_sl; rw [Nat.zero_mul, List.replicate_zero]; iintro Hdst_sl
    iapply HΦ $$ %c_off %c_src %c_dst Hbcond Hbi Hbcnt Hboff HbsrcB Hbsrc HbdstB Hbdst
      Hsrc_sl Hdst_sl
  | succ m ih =>
    intro idx_cur cnt_total cells_todo hlen_eq hcells c_cond c_off c_src c_dst Φ
    let chunk := cells_todo.take τ.sizeof
    let rest := cells_todo.drop τ.sizeof
    have hsplit_c : cells_todo = chunk ++ rest := (List.take_append_drop τ.sizeof cells_todo).symm
    have hmul_succ : (m + 1) * τ.sizeof = τ.sizeof + m * τ.sizeof := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hchunk_len : chunk.length = τ.sizeof := by
      simp [chunk, hcells, hmul_succ]
    have hrest_len : rest.length = m * τ.sizeof := by
      simp [rest, hcells, hmul_succ]
    have hne_chunk : chunk ≠ [] := by intro h; rw [h] at hchunk_len; simp at hchunk_len; omega
    have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
      intro h; rw [List.replicate_eq_nil_iff] at h; omega
    have hnext_src : src_start + (idx_cur + 1) * τ.sizeof =
        src_start + idx_cur * τ.sizeof + τ.sizeof := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hnext_dst : dst_start + (idx_cur + 1) * τ.sizeof =
        dst_start + idx_cur * τ.sizeof + τ.sizeof := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    iintro Hbcond Hbi Hbcnt Hboff HbsrcB Hbsrc HbdstB Hbdst Hsrc_sl Hdst_sl HΦ
    irevert Hsrc_sl Hdst_sl
    rw [hsplit_c, hmul_succ, deque_replicate_add PL.Cell.bot τ.sizeof (m * τ.sizeof)]
    iintro Hsrc_sl Hdst_sl
    icases (PL.Iris.pointsToSlice_append ⟨bi_src, src_start + idx_cur * τ.sizeof⟩
      (.own 1) chunk rest).mp $$ Hsrc_sl with ⟨Hsrc0, Hsrc_rest⟩
    icases (PL.Iris.pointsToSlice_append ⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩ (.own 1)
      (List.replicate τ.sizeof .bot) (List.replicate (m * τ.sizeof) .bot)).mp
      $$ Hdst_sl with ⟨Hdst0, Hdst_rest⟩
    irevert Hsrc_rest Hdst_rest
    rw [show (⟨bi_src, src_start + idx_cur * τ.sizeof⟩ : PL.Addr).shift chunk.length =
          ⟨bi_src, src_start + (idx_cur + 1) * τ.sizeof⟩ by
            simp [PL.Addr.shift, hchunk_len, hnext_src],
        show (⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩ : PL.Addr).shift
            (List.replicate τ.sizeof PL.Cell.bot).length =
          ⟨bi_dst, dst_start + (idx_cur + 1) * τ.sizeof⟩ by
            simp [PL.Addr.shift, hnext_dst]]
    iintro Hsrc_rest Hdst_rest
    dsimp only [dequeCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hcnt, hoff, hsrcB, hsrc, hdstB, hdst]; dsimp only
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    have hne : (idx_cur : Int) ≠ (cnt_total : Int) := by omega
    simp only [hne, PL.PLVal.int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (idx_cur : Int) * (τ.sizeof : Int) = ((idx_cur * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul idx_cur τ.sizeof).symm]
    try dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi_src, src_start⟩ : PL.Addr).shift (idx_cur * τ.sizeof) =
        ⟨bi_src, src_start + idx_cur * τ.sizeof⟩ by simp [PL.Addr.shift]]
    try rw [show (⟨bi_dst, dst_start⟩ : PL.Addr).shift (idx_cur * τ.sizeof) =
        ⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (idx_cur : Int) + 1 = ((idx_cur + 1 : Nat) : Int) by omega]
    try dsimp only [PL.PLVal.int]
    iapply PL.Iris.twp_store_cell $$ Hbi; iintro Hbi; iapply PL.Iris.twp_val; dsimp only
    ihave Hih : WP (PL.Iris.toRuntimeStmt calleeEnv (dequeCopyLoopStmt τ)) @ st ; E [{ Φ }]
        $$ [Hbcond Hbi Hbcnt Hboff HbsrcB Hbsrc HbdstB Hbdst Hsrc_rest Hdst_rest Hsrc0 Hdst0 HΦ]
    · iapply (ih (idx_cur + 1) cnt_total rest (by omega) hrest_len
        (.lit (.int 0)) (.lit (.int ((idx_cur * τ.sizeof : Nat) : Int)))
        (.ptr ⟨bi_src, src_start + idx_cur * τ.sizeof⟩)
        (.ptr ⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩))
        $$ Hbcond Hbi Hbcnt Hboff HbsrcB Hbsrc HbdstB Hbdst Hsrc_rest Hdst_rest
      iintro %c_off' %c_src' %c_dst' Hbcond Hbi Hbcnt Hboff HbsrcB Hbsrc HbdstB Hbdst
        Hsrc_rest Hdst_rest
      iapply HΦ $$ %c_off' %c_src' %c_dst' Hbcond Hbi Hbcnt Hboff HbsrcB Hbsrc HbdstB Hbdst
        [Hsrc0 Hsrc_rest] [Hdst0 Hdst_rest]
      · iapply (PL.Iris.pointsToSlice_append ⟨bi_src, src_start + idx_cur * τ.sizeof⟩
          (.own 1) chunk rest).mpr
        isplitl [Hsrc0]; · iexact Hsrc0
        · rw [show (⟨bi_src, src_start + idx_cur * τ.sizeof⟩ : PL.Addr).shift chunk.length =
              ⟨bi_src, src_start + (idx_cur + 1) * τ.sizeof⟩ by
                simp [PL.Addr.shift, hchunk_len, hnext_src]]
          iexact Hsrc_rest
      · iapply (PL.Iris.pointsToSlice_append ⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩
          (.own 1) chunk rest).mpr
        isplitl [Hdst0]; · iexact Hdst0
        · rw [show (⟨bi_dst, dst_start + idx_cur * τ.sizeof⟩ : PL.Addr).shift chunk.length =
              ⟨bi_dst, dst_start + (idx_cur + 1) * τ.sizeof⟩ by
                simp [PL.Addr.shift, hchunk_len, hnext_dst]]
          iexact Hdst_rest
    irevert Hih
    dsimp only [dequeCopyLoopStmt, PL.Iris.toRuntimeStmt,
      PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hcnt, hoff, hsrcB, hsrc, hdstB, hdst]; dsimp only
    iintro Hih; iexact Hih

theorem twp_dequeAllocOneBranch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {calleeEnv : PL.Iris.VarEnv}
    {b_v b_buf b_cap b_head b_newBuf : PL.BlockId} {a : PL.Addr}
    {c_buf c_cap c_head c_nb c₀ c₁ c₂ : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hbuf : calleeEnv "buf" = some b_buf)
    (hcap : calleeEnv "cap" = some b_cap) (hhead : calleeEnv "head" = some b_head)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell c_buf) -∗
      (⟨b_cap, 0⟩ ↦cell c_cap) -∗ (⟨b_head, 0⟩ ↦cell c_head) -∗
      (⟨b_newBuf, 0⟩ ↦cell c_nb) -∗
      (a ↦cell c₀) -∗ (a.shift 1 ↦cell c₁) -∗ (a.shift 2 ↦cell c₂) -∗
      (∀ bi_new,
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_cap, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_head, 0⟩ ↦cell .lit (.int 0)) -∗
        (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (a ↦cell .ptr ⟨bi_new, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int 1)) -∗
        (a.shift 2 ↦cell .lit (.int 0)) -∗
        (bi_new ↦sz τ.sizeof) -∗ (⟨bi_new, 0⟩ ↦slice List.replicate τ.sizeof .bot) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (dequeAllocOneBranchPL τ)) @ st ; E [{ Φ }] := by
  iintro Hbv Hbbuf Hbcap Hbhead Hbnb Ha0 Ha1 Ha2 HΦ
  dsimp only [dequeAllocOneBranchPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hhead, hnbuf]; dsimp only
  pl_steps
  iintro %bi_new Hbi_sz Hbi_sl
  rw [Int.toNat_natCast]
  try pl_step; try pl_step; try pl_step; try rw [PL.Addr.shift_zero]
  pl_steps
  iapply HΦ $$ %bi_new Hbv Hbbuf Hbcap Hbhead Hbnb Ha0 Ha1 Ha2 Hbi_sz Hbi_sl

end PLBodyWPs

end LeanDev.LLBC.VecDequeLib
