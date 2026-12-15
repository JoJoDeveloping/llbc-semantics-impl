import LeanDev.Examples.Lib.GhostKit
import LeanDev.LLBC.Extern
import LeanDev.LLBCSharp.Extern
import LeanDev.Translation.InferRemSlots
import LeanDev.LLBC.Iris.WeakestPre
import LeanDev.LLBCSharp.IrisWP.StmtSoundNested

/-!
# Unsafe Vector of Mutable References (`VecMutRef<'a, Int>`) (`LeanDev/Examples/Lib/VecMutRef.lean`)

End-to-end low-level `PL` implementation, `SemAdtEntry` (`VecMutRefS`), and Stage 1b nested-borrow
Iris soundness proofs over pure `EmptyE` for:
- `vec_mut_ref_new<'0>() -> VecMutRef<'0, Int>`
- `vec_mut_ref_push<'1, '0>(v : &'1 mut VecMutRef<'0, Int>, r : &'0 mut Int) -> ()`
- `vec_mut_ref_get_mut<'1, '0>(v : &'1 mut VecMutRef<'0, Int>, idx : Int) -> &'1 mut Int`
- `vec_mut_ref_free<'0>(v : VecMutRef<'0, Int>) -> ()`

Because Layer 0a's `LLBC.adtForgetBackVal` preserves `modelValToBackDataVal s.name mv` when
`s.regionBackModels[0]? = some (some s.model)`, `vecMutRefSemAdtEntry.hForget` supplies the real
current logical list `xs` into `adtProj 0`, eliminating any need for `SpecE` or `read_forgotten`.
-/

namespace LeanDev.LLBC.VecMutRefLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.Examples.Lib.GhostKit
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.BI.BigSepL _root_.Iris.ProofMode

/-! ## 1. `vecMutRefSpec` & Ghost State (`VecMutRefS`) -/

section Definitions

/-- Open ADT specification for `VecMutRef<'ρ, Int>`:
    stack layout `[buf, cap, len]` (`sizeof = 3`, `szMinusOne = 2`), logical host model `.list .int`,
    single mutable region `ρ` with `regionBackModels := [some (.list .int)]`. -/
@[reducible] def vecMutRefSpec (ρ : LLBC.RegionVar) : LLBC.AdtSpec :=
  .mk "VecMutRef" .nil 2 (.list .int)
    { isFreeze := Bool.false, isSend := Bool.false, isSync := Bool.false }
    [ρ] [some (.list .int)]

@[simp]
theorem vecMutRefSpec_sizeof (ρ : LLBC.RegionVar) : (vecMutRefSpec ρ).sizeof = 3 := rfl

@[simp]
theorem vecMutRefSpec_wf (ρ : LLBC.RegionVar) : (vecMutRefSpec ρ).WF = Bool.true := rfl

@[simp]
theorem vecMutRefSpec_forgetBackVal (ρ : LLBC.RegionVar) (mv : LLBC.ModelVal) :
    LLBC.adtForgetBackVal (vecMutRefSpec ρ) 0 mv = LLBC.modelValToBackDataVal "VecMutRef" mv :=
  rfl

/-- Ghost map RA tracking active slot pointers `k ↦ a_k : PL.Addr`. -/
abbrev VecSlotsF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView Nat (_root_.Iris.Agree (_root_.Iris.DiscreteO PL.Addr)) NatMapF)

/-- Typeclass witness providing the `VecSlotsF` ghost-map slot in `GF`. -/
class VecMutRefGpreS (GF : BundledGFunctors) where
  vecSlotsElem : _root_.Iris.GhostMapG GF Nat PL.Addr NatMapF

attribute [reducible, instance] VecMutRefGpreS.vecSlotsElem

/-- Local `BundledGFunctors` extension mapping slots `0..12` to `LLBC.Iris.LLBCS`
    and `13 + i` to `extras[i]?` (definitionally equal to `UnsafeAutomation.extendLLBCS`). -/
def extendLLBCSLocal (extras : List _root_.Iris.GFunctor) : BundledGFunctors
  | 0 => LLBC.Iris.LLBCS 0
  | 1 => LLBC.Iris.LLBCS 1
  | 2 => LLBC.Iris.LLBCS 2
  | 3 => LLBC.Iris.LLBCS 3
  | 4 => LLBC.Iris.LLBCS 4
  | 5 => LLBC.Iris.LLBCS 5
  | 6 => LLBC.Iris.LLBCS 6
  | 7 => LLBC.Iris.LLBCS 7
  | 8 => LLBC.Iris.LLBCS 8
  | 9 => LLBC.Iris.LLBCS 9
  | 10 => LLBC.Iris.LLBCS 10
  | 11 => LLBC.Iris.LLBCS 11
  | 12 => LLBC.Iris.LLBCS 12
  | k => (extras[k - 13]?).getD ⟨_root_.Iris.constOF Unit⟩

/-- Canonical `BundledGFunctors` extending `LLBCS` (`0..12`) at index `13` with `VecSlotsF`. -/
def VecMutRefS : BundledGFunctors :=
  extendLLBCSLocal [⟨VecSlotsF⟩]

instance instVecMutRefGpreS_VecMutRefS : VecMutRefGpreS VecMutRefS where
  vecSlotsElem := ⟨⟨13, rfl⟩⟩

instance instLLBCBaseGpreS_VecMutRefS : LLBC.Iris.LLBCBaseGpreS .hasLC VecMutRefS where
  toWsatGpreS := ⟨⟨0, by simp [VecMutRefS, extendLLBCSLocal]; rfl⟩,
                  ⟨1, by simp [VecMutRefS, extendLLBCSLocal]; rfl⟩,
                  ⟨2, by simp [VecMutRefS, extendLLBCSLocal]; rfl⟩⟩
  toLcGpreS := ⟨⟨3, by simp [VecMutRefS, extendLLBCSLocal]; rfl⟩⟩
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨6, rfl⟩
  loc_pre := ⟨⟨7, rfl⟩⟩
  loanAddrElem := ⟨8, rfl⟩
  pcellElem := ⟨9, rfl⟩
  naCInvG := { inv := ⟨10, rfl⟩, slot := ⟨11, rfl⟩ }
  cinvG := ⟨⟨12, rfl⟩⟩

/-! ### Stack & Heap Layout Helpers -/

def vecMutRefCells (ptrs_r : List PL.Addr) : PL.PLVal :=
  ptrs_r.map fun a => .ptr a

@[simp]
theorem vecMutRefCells_length (ptrs_r : List PL.Addr) :
    (vecMutRefCells ptrs_r).length = ptrs_r.length :=
  List.length_map _

def vecStackCell0 : List PL.BlockId → PL.Cell
  | [bi, _] => .ptr ⟨bi, 0⟩
  | _ => .lit (.int 0)

def vecStackCell1 : List PL.BlockId → PL.Cell
  | [_, cap] => .lit (.int (cap : Int))
  | _ => .lit (.int 0)

def vecStackProp (ptrs_r : List PL.Addr) : List PL.BlockId → Prop
  | [] => ptrs_r = []
  | [_, cap] => 1 ≤ cap ∧ ptrs_r.length ≤ cap
  | _ => False

def vecMutRefHeap {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (q : Qp) (ptrs_r : List PL.Addr) (ptrs_buf : List PL.BlockId) : IProp GF :=
  match ptrs_buf with
  | [] => iprop(⌜ptrs_r = []⌝)
  | [bi, cap] =>
    iprop(⌜1 ≤ cap ∧ ptrs_r.length ≤ cap⌝ ∗
      (bi ↦sz{.own q} cap) ∗
      (⟨bi, 0⟩ ↦slice{.own q} vecMutRefCells ptrs_r) ∗
      (∃ spare, ⌜spare.length = cap - ptrs_r.length⌝ ∗
        (⟨bi, ptrs_r.length⟩ ↦slice{.own q} spare)))
  | _ => iprop(False)

instance instTimelessVecMutRefHeap {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (q : Qp) (ptrs_r : List PL.Addr) (ptrs_buf : List PL.BlockId) :
    BI.Timeless (PROP := IProp GF) (vecMutRefHeap q ptrs_r ptrs_buf) := by
  rcases ptrs_buf with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩ <;> dsimp only [vecMutRefHeap] <;> infer_instance

/-- Length of a `ModelVal`-encoded list. -/
def mvListLen : LLBC.ModelVal → Nat
  | .listCons _ tl => 1 + mvListLen tl
  | _ => 0

@[simp]
theorem mvListLen_toModelVal (xs : List Int) :
    mvListLen (LLBC.toModelVal (.list .int) xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hcons : LLBC.toModelVal (.list .int) (hd :: tl) =
        .listCons (.int hd) (LLBC.toModelVal (.list .int) tl) := rfl
    rw [hcons]; dsimp only [mvListLen]; rw [ih]; simp only [List.length_cons]; omega

/-- Encode `(γ_slots, ptrs_buf)` into `ownAux : LLBC.ModelVal`. -/
def mkVecMutRefOwnAux (γ_slots : _root_.Iris.GName) (ptrs_buf : List PL.BlockId) : LLBC.ModelVal :=
  .prod (.nat γ_slots) (LLBC.toModelVal (.list .nat) ptrs_buf)

/-- Encode `(γ_slots, γ_cinv)` into `shrAux : LLBC.ModelVal`. -/
def mkVecMutRefShrAux (γ_slots γ_cinv : _root_.Iris.GName) : LLBC.ModelVal :=
  .prod (.nat γ_slots) (.nat γ_cinv)

/-- Length-indexed projection key `(γ_slots, mv.length)` shared between `ownAux` and `shrAux`. -/
def vecMutRefProjKeyOf (mv aux : LLBC.ModelVal) : LLBC.ModelVal :=
  match aux with
  | .prod (.nat γ_slots) _ => .prod (.nat γ_slots) (.nat (mvListLen mv))
  | _ => .unit

@[simp]
theorem vecMutRefProjKeyOf_own (xs : List Int) (γ_slots : _root_.Iris.GName)
    (ptrs_buf : List PL.BlockId) :
    vecMutRefProjKeyOf (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf) =
      .prod (.nat γ_slots) (.nat xs.length) := by
  simp [vecMutRefProjKeyOf, mkVecMutRefOwnAux]

@[simp]
theorem vecMutRefProjKeyOf_shr (xs : List Int) (γ_slots γ_cinv : _root_.Iris.GName) :
    vecMutRefProjKeyOf (LLBC.toModelVal (.list .int) xs) (mkVecMutRefShrAux γ_slots γ_cinv) =
      .prod (.nat γ_slots) (.nat xs.length) := by
  simp [vecMutRefProjKeyOf, mkVecMutRefShrAux]

/-- Pointwise pointee cell ownership for `(ptrs_r, xs)`. -/
def slotCellsOwn {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (ptrs_r : List PL.Addr) (xs : List Int) : IProp GF :=
  iprop([∗list] p ∈ ptrs_r.zip xs, p.1 ↦slice [.lit (.int p.2)])

instance instTimelessSlotCellsOwn {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (ptrs_r : List PL.Addr) (xs : List Int) :
    BI.Timeless (PROP := IProp GF) (slotCellsOwn ptrs_r xs) := by
  unfold slotCellsOwn; infer_instance

/-- Domain invariant relating ghost map `m` and pointer list `ptrs_r`. -/
def MapMatchesPtrs (m : NatMapF PL.Addr) (ptrs_r : List PL.Addr) : Prop :=
  ∀ i a, PartialMap.get? m i = some a ↔ ptrs_r[i]? = some a

/-- Exclusive `adtOwn` predicate for `VecMutRef<'ρ, Int>`. -/
def vecMutRefAdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (_γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF :=
  match LLBC.ofModelVal (.list .int) mv with
  | some xs =>
    match ownAux with
    | .prod (.nat γ_slots) auxBuf =>
      match LLBC.ofModelVal (.list .nat) auxBuf with
      | some ptrs_buf =>
        iprop(∃ (ptrs_r : List PL.Addr) (m : NatMapF PL.Addr),
          ⌜ptrs_r.length = xs.length ∧ vecStackProp ptrs_r ptrs_buf ∧
            MapMatchesPtrs m ptrs_r ∧
            vs = [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]⌝ ∗
          (γ_slots ↪●MAP m) ∗
          vecMutRefHeap 1 ptrs_r ptrs_buf ∗
          slotCellsOwn ptrs_r xs)
      | none => iprop(False)
    | _ => iprop(False)
  | none => iprop(False)

theorem vecMutRefAdtOwn_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) :
    BI.Timeless (PROP := IProp GF) (vecMutRefAdtOwn γt mv ownAux vs) := by
  cases hmv : LLBC.ofModelVal (.list .int) mv with
  | none => simp [vecMutRefAdtOwn, hmv]; infer_instance
  | some xs =>
    cases ownAux with
    | prod s1 auxBuf =>
      cases s1 with
      | nat γ_slots =>
        cases hbuf : LLBC.ofModelVal (.list .nat) auxBuf with
        | none => simp [vecMutRefAdtOwn, hmv, hbuf]; infer_instance
        | some ptrs_buf => simp [vecMutRefAdtOwn, hmv, hbuf]; infer_instance
      | _ => simp [vecMutRefAdtOwn, hmv]; infer_instance
    | _ => simp [vecMutRefAdtOwn, hmv]; infer_instance

/-- Shared `adtShr` predicate for `VecMutRef<'ρ, Int>` wrapping exclusive ownership in a `CancelableInvariant`. -/
def vecMutRefAdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (γt : LLBC.ThreadId) (q : Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) : IProp GF :=
  match shrAux with
  | .prod (.nat γ_slots) (.nat γ_cinv) =>
    iprop(_root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (2 : Nat)) .@ γ_slots) γ_cinv
        (iprop(∃ (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
          ⌜vs.length = 3 ∧ vecMutRefProjKeyOf mv ownAux = vecMutRefProjKeyOf mv shrAux⌝ ∗
          (a ↦na_slice vs) ∗ vecMutRefAdtOwn γt mv ownAux vs)) ∗
      _root_.Iris.CancelableInvariant.own γ_cinv q)
  | _ => iprop(False)

/-- Projection residual `adtProj 0` for `VecMutRef<'ρ, Int>` carrying real list `xs` (length `k`). -/
def vecMutRefAdtProj {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (idx : Nat) (_γt : LLBC.ThreadId) (key : LLBC.ModelVal) (gb : LLBCSharp.DataVal) : IProp GF :=
  match idx with
  | 0 =>
    match key with
    | .prod (.nat γ_slots) (.nat k) =>
      match gb with
      | .adt "VecMutRef" mv =>
        match LLBC.ofModelVal (.list .int) mv with
        | some xs =>
          iprop(∃ (ptrs_r : List PL.Addr) (m : NatMapF PL.Addr),
            ⌜xs.length = k ∧ ptrs_r.length = k ∧ MapMatchesPtrs m ptrs_r⌝ ∗
            (γ_slots ↪●MAP m) ∗
            slotCellsOwn ptrs_r xs)
        | none => iprop(False)
      | _ => iprop(False)
    | _ => iprop(False)
  | _ => iprop(False)

theorem libSyncN_tag_sub_syncN (tag : Nat) (id : Nat) :
    (↑((LLBC.Iris.libSyncN .@ tag) .@ id) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _)
    (CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN)

private theorem vecMutRefAdtOwn_share_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {mv ownAux : LLBC.ModelVal} {vs : PL.PLVal}
    (hlen : vs.length = 3) :
    ⊢@{IProp GF}
      (a ↦na_slice vs) ∗ vecMutRefAdtOwn γt mv ownAux vs ={E}=∗
      ∃ shrAux,
        ⌜vecMutRefProjKeyOf mv shrAux = vecMutRefProjKeyOf mv ownAux⌝ ∗
        vecMutRefAdtShr γt 1 a mv shrAux := by
  cases hmv : LLBC.ofModelVal (.list .int) mv with
  | none =>
    simp only [vecMutRefAdtOwn, hmv]
    iintro ⟨_, Hbad⟩; iexfalso; iexact Hbad
  | some xs =>
    cases ownAux with
    | prod s1 auxBuf =>
      cases s1 with
      | nat γ_slots =>
        cases hbuf : LLBC.ofModelVal (.list .nat) auxBuf with
        | none =>
          simp only [vecMutRefAdtOwn, hmv, hbuf]
          iintro ⟨_, Hbad⟩; iexfalso; iexact Hbad
        | some ptrs_buf =>
          iintro ⟨Hsl, Hown⟩
          imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
              ((LLBC.Iris.libSyncN .@ (2 : Nat)) .@ γ_slots) with ⟨%γ_cinv, _, Ho_cinv, Halloc⟩
          imod Halloc $$ %(iprop(∃ (ownAux' : LLBC.ModelVal) (vs' : PL.PLVal),
              ⌜vs'.length = 3 ∧
                vecMutRefProjKeyOf mv ownAux' =
                  vecMutRefProjKeyOf mv (mkVecMutRefShrAux γ_slots γ_cinv)⌝ ∗
              (a ↦na_slice vs') ∗ vecMutRefAdtOwn γt mv ownAux' vs'))
              [Hsl Hown] with #Hcinv
          · inext
            iexists (.prod (.nat γ_slots) auxBuf), vs
            isplitl []
            · ipureintro; refine ⟨hlen, rfl⟩
            · iframe Hsl Hown
          imodintro
          iexists mkVecMutRefShrAux γ_slots γ_cinv
          isplitl []; · ipureintro; rfl
          dsimp only [vecMutRefAdtShr, mkVecMutRefShrAux]
          iframe Hcinv Ho_cinv
      | _ =>
        simp only [vecMutRefAdtOwn, hmv]
        iintro ⟨_, Hbad⟩; iexfalso; iexact Hbad
    | _ =>
      simp only [vecMutRefAdtOwn, hmv]
      iintro ⟨_, Hbad⟩; iexfalso; iexact Hbad

private theorem vecMutRefAdtShr_unshare_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {mv shrAux : LLBC.ModelVal}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E) :
    ⊢@{IProp GF}
      vecMutRefAdtShr γt 1 a mv shrAux ={E}=∗
      ∃ ownAux' vs',
        ⌜vs'.length = 3 ∧ vecMutRefProjKeyOf mv ownAux' = vecMutRefProjKeyOf mv shrAux⌝ ∗
        (a ↦na_slice vs') ∗ vecMutRefAdtOwn γt mv ownAux' vs' := by
  cases shrAux with
  | prod s1 s2 =>
    cases s1 with
    | nat γ_slots =>
      cases s2 with
      | nat γ_cinv =>
        dsimp only [vecMutRefAdtShr]
        iintro ⟨#Hcinv, Ho⟩
        have hsub_s := CoPset.subseteq_trans (libSyncN_tag_sub_syncN 2 γ_slots) _hsub
        haveI : BI.Timeless (PROP := IProp GF)
            (iprop(∃ (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
              ⌜vs.length = 3 ∧
                vecMutRefProjKeyOf mv ownAux =
                  vecMutRefProjKeyOf mv ((ModelVal.nat γ_slots).prod (ModelVal.nat γ_cinv))⌝ ∗
              (a ↦na_slice vs) ∗ vecMutRefAdtOwn γt mv ownAux vs)) := by
          refine @BI.exists_timeless _ _ _ _ fun oa => ?_
          refine @BI.exists_timeless _ _ _ _ fun vs' => ?_
          refine @BI.sep_timeless _ _ _ _ ?_ ?_
          · infer_instance
          · refine @BI.sep_timeless _ _ _ _ ?_ (vecMutRefAdtOwn_timeless γt mv oa vs')
            infer_instance
        imod (_root_.Iris.CancelableInvariant.cancel E hsub_s) $$ Hcinv Ho
          with >⟨%ownAux', %vs', ⟨%hlen, %hkey⟩, Hsl, Hown⟩
        imodintro
        iexists ownAux', vs'
        isplitl []; · ipureintro; exact ⟨hlen, hkey⟩
        iframe Hsl Hown
      | _ => dsimp only [vecMutRefAdtShr]; iintro H; iexfalso; iexact H
    | _ => dsimp only [vecMutRefAdtShr]; iintro H; iexfalso; iexact H
  | _ => dsimp only [vecMutRefAdtShr]; iintro H; iexfalso; iexact H

private theorem modelValToBackDataVal_listInt (n : LLBC.AdtName) (xs : List Int) :
    LLBC.modelValToBackDataVal n (LLBC.toModelVal (.list .int) xs) =
      .adt n (LLBC.toModelVal (.list .int) xs) := by
  cases xs with
  | nil => rfl
  | cons hd tl => rfl

/-- `SemAdtEntry` for `vecMutRefSpec ρ`. -/
def vecMutRefSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (ρ : LLBC.RegionVar) :
    LLBC.Iris.SemAdtEntry hlc GF (vecMutRefSpec ρ) where
  adtOwn := vecMutRefAdtOwn
  adtShr := vecMutRefAdtShr
  timeless_own := vecMutRefAdtOwn_timeless
  fractional_shr γt a mv shrAux := by
    cases shrAux with
    | prod s1 s2 =>
      cases s1 with
      | nat γ_slots =>
        cases s2 with
        | nat γ_cinv =>
          dsimp only [vecMutRefAdtShr]
          refine ⟨fun p q => ⟨?_, ?_⟩⟩
          · iintro ⟨#Hcinv, Hown⟩
            icases (Fractional.fractional (Φ := fun r =>
                _root_.Iris.CancelableInvariant.own (GF := GF) γ_cinv r) p q).mp $$ Hown with ⟨Ho1, Ho2⟩
            isplitl [Ho1]
            · iframe Hcinv Ho1
            · iframe Hcinv Ho2
          · iintro ⟨⟨#Hcinv, Ho1⟩, ⟨_, Ho2⟩⟩
            icases (Fractional.fractional (Φ := fun r =>
                _root_.Iris.CancelableInvariant.own (GF := GF) γ_cinv r) p q).mpr $$ [$Ho1 $Ho2] with Ho
            iframe Hcinv Ho
        | _ => dsimp only [vecMutRefAdtShr]; exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
      | _ => dsimp only [vecMutRefAdtShr]; exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    | _ => dsimp only [vecMutRefAdtShr]; exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  share {E γt a mv ownAux vs} hlen := by
    iintro H
    imod (vecMutRefAdtOwn_share_core (E := E) (γt := γt) (a := a) (mv := mv) (ownAux := ownAux)
      (vs := vs) (by simpa [vecMutRefSpec] using hlen)) $$ H with ⟨%shrAux, _, Hshr⟩
    imodintro
    iexists shrAux; iexact Hshr
  unshare {E γt a mv shrAux} hsub := by
    iintro H
    imod (vecMutRefAdtShr_unshare_core (E := E) (γt := γt) (a := a) (mv := mv) (shrAux := shrAux) hsub)
      $$ H with ⟨%ownAux', %vs', ⟨%hlen, _⟩, Hsl, Hown⟩
    imodintro
    iexists ownAux', vs'
    isplitl []; · ipureintro; simpa [vecMutRefSpec] using hlen
    iframe Hsl Hown
  hSend hsend_s := by dsimp only [vecMutRefSpec] at hsend_s; cases hsend_s
  hSync hsync_s := by dsimp only [vecMutRefSpec] at hsync_s; cases hsync_s
  projKeyOf := vecMutRefProjKeyOf
  shrProjKeyOf := vecMutRefProjKeyOf
  shareKeyed _ {E γt a mv ownAux vs} hlen :=
    vecMutRefAdtOwn_share_core (by simpa [vecMutRefSpec] using hlen)
  unshareKeyed _ {E γt a mv shrAux} hsub := by
    iintro H
    imod (vecMutRefAdtShr_unshare_core (E := E) (γt := γt) (a := a) (mv := mv) (shrAux := shrAux) hsub)
      $$ H with ⟨%ownAux', %vs', ⟨%hlen, %hkey⟩, Hsl, Hown⟩
    imodintro
    iexists ownAux', vs'
    isplitl []; · ipureintro; exact ⟨by simpa [vecMutRefSpec] using hlen, hkey⟩
    iframe Hsl Hown
  adtProj := vecMutRefAdtProj
  hProjSend hsend_s := by dsimp only [vecMutRefSpec] at hsend_s; cases hsend_s
  hProjTy idx key gb γt := by
    cases idx with
    | zero =>
      cases key with
      | prod k1 k2 =>
        cases k1 with
        | nat γ_slots =>
          cases k2 with
          | nat k =>
            cases gb with
            | adt n mv =>
              by_cases hn : n = "VecMutRef"
              · subst hn
                cases hmv : LLBC.ofModelVal (.list .int) mv with
                | none =>
                  simp only [vecMutRefAdtProj, hmv]
                  iintro H; iexfalso; iexact H
                | some xs =>
                  simp only [vecMutRefAdtProj, hmv]
                  iintro _
                  ipureintro
                  refine .adt rfl ?_
                  exact (LLBC.ofModelVal_eq_some_iff.mp hmv) ▸ LLBC.toModelVal_hasTy (.list .int) xs
              · simp [vecMutRefAdtProj, hn]
                iintro H; iexfalso; iexact H
            | _ => simp only [vecMutRefAdtProj]; iintro H; iexfalso; iexact H
          | _ => simp only [vecMutRefAdtProj]; iintro H; iexfalso; iexact H
        | _ => simp only [vecMutRefAdtProj]; iintro H; iexfalso; iexact H
      | _ => simp only [vecMutRefAdtProj]; iintro H; iexfalso; iexact H
    | succ idx' =>
      simp only [vecMutRefAdtProj]
      iintro H; iexfalso; iexact H
  forgetBackVal idx mv := LLBC.adtForgetBackVal (vecMutRefSpec ρ) idx mv
  hForget {E γt mv ownAux vs} _ := by
    cases hmv : LLBC.ofModelVal (.list .int) mv with
    | none =>
      simp only [vecMutRefAdtOwn, hmv]
      iintro H; iexfalso; iexact H
    | some xs =>
      cases ownAux with
      | prod s1 auxBuf =>
        cases s1 with
        | nat γ_slots =>
          cases hbuf : LLBC.ofModelVal (.list .nat) auxBuf with
          | none =>
            simp only [vecMutRefAdtOwn, hmv, hbuf]
            iintro H; iexfalso; iexact H
          | some ptrs_buf =>
            simp only [vecMutRefAdtOwn, hmv, hbuf]
            iintro ⟨%ptrs_r, %m, ⟨%hlen, _, %hmap, _⟩, Hmap, _, Hcells⟩
            imodintro
            rw [show (vecMutRefSpec ρ).regionArgs.length = 1 from rfl, List.range_one]
            iapply bigSepL_singleton.mpr
            have hmv_eq : LLBC.toModelVal (.list .int) xs = mv :=
              LLBC.ofModelVal_eq_some_iff.mp hmv
            have hbuf_eq : LLBC.toModelVal (.list .nat) ptrs_buf = auxBuf :=
              LLBC.ofModelVal_eq_some_iff.mp hbuf
            rw [← hmv_eq, ← hbuf_eq]
            rw [show vecMutRefProjKeyOf (LLBC.toModelVal (.list .int) xs)
                (.prod (.nat γ_slots) (LLBC.toModelVal (.list .nat) ptrs_buf)) =
                .prod (.nat γ_slots) (.nat xs.length) from
              vecMutRefProjKeyOf_own xs γ_slots ptrs_buf]
            simp only [vecMutRefSpec_forgetBackVal, modelValToBackDataVal_listInt]
            simp only [vecMutRefAdtProj, LLBC.ofModelVal_toModelVal]
            iexists ptrs_r, m
            isplitl []; · ipureintro; exact ⟨trivial, hlen, hmap⟩
            iframe Hmap Hcells
        | _ =>
          simp only [vecMutRefAdtOwn, hmv]
          iintro H; iexfalso; iexact H
      | _ =>
        simp only [vecMutRefAdtOwn, hmv]
        iintro H; iexfalso; iexact H
  hForgetVal _ _ := rfl

/-! ### `AdtEnv` Wiring for `VecMutRef<'ρ, Int>` -/

def vecMutRefAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF :=
  fun s _ =>
    if h : s = vecMutRefSpec (s.regionArgs.headD 0) then
      h ▸ vecMutRefSemAdtEntry (s.regionArgs.headD 0)
    else LLBC.Iris.SemAdtEntry.empty s

theorem vecMutRefAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (vecMutRefAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
theorem evalAdtSpecSem_vecMutRef {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF] (ρ : LLBC.RegionVar) :
    LLBC.Iris.evalAdtSpecSem (vecMutRefAdtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec ρ) =
      vecMutRefSemAdtEntry ρ := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  exact dite_eq_left_of_eq_true (eq_true rfl)

/-! ## 2. Signatures, `PL` Implementations, `ITree` Models, & Well-Formedness -/

@[reducible] def withRemSlotTys (sig : LLBC.FunSig)
    (rem : List (LLBCSharp.RegionVar × List LLBC.Ty)) : LLBCSharp.FunDecl :=
  { sig.toSymbolicStub with
    remSlotTys := rem.map (fun (ρ, tys) => (ρ, tys.map LLBCSharp.toSymbolicTy)) }

/-- `vec_mut_ref_new<'0>() -> VecMutRef<'0, Int>` -/
@[reducible] def vecMutRefNewSig : LLBC.FunSig :=
  { name := "vec_mut_ref_new"
    regions := [0]
    params := []
    retTy := .adt (vecMutRefSpec 0)
    emitBack := Bool.true }

/-- `vec_mut_ref_push<'1, '0>(v : &'1 mut VecMutRef<'0, Int>, r : &'0 mut Int) -> ()` -/
@[reducible] def vecMutRefPushSig : LLBC.FunSig :=
  { name := "vec_mut_ref_push"
    regions := [1, 0]
    params := [("v", .refMut 1 (.adt (vecMutRefSpec 0))), ("r", .refMut 0 .int)]
    retTy := .unit
    emitBack := Bool.true }

/-- `vec_mut_ref_get_mut<'1, '0>(v : &'1 mut VecMutRef<'0, Int>, idx : Int) -> &'1 mut Int` -/
@[reducible] def vecMutRefGetMutSig : LLBC.FunSig :=
  { name := "vec_mut_ref_get_mut"
    regions := [1, 0]
    params := [("v", .refMut 1 (.adt (vecMutRefSpec 0))), ("idx", .int)]
    retTy := .refMut 1 .int
    emitBack := Bool.true }

/-- `vec_mut_ref_free<'0>(v : VecMutRef<'0, Int>) -> ()` -/
@[reducible] def vecMutRefFreeSig : LLBC.FunSig :=
  { name := "vec_mut_ref_free"
    regions := [0]
    params := [("v", .adt (vecMutRefSpec 0))]
    retTy := .unit
    emitBack := Bool.true }

def vecMutRefNewPLDecl : PL.FunDecl :=
  { name := "vec_mut_ref_new"
    params := []
    locals := []
    retVar := "ret"
    retSz := 3
    body :=
      .seq (.assign (.var "ret")
        (.op (.pair (.lit (.int 0)) (.pair (.lit (.int 0)) (.lit (.int 0))))))
      .ret }

def vecPushCopyLoopStmt : PL.Stmt :=
  .loop
    (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "i") 1) (.copy (.var "len") 1)))
      (.ite (.copy (.var "cond") 1)
        (.brk 0)
        (.seq (.assign (.var "src_ptr") (.binop .add (.copy (.var "buf") 1) (.copy (.var "i") 1)))
          (.seq (.assign (.var "val") (.op (.copy (.deref (.var "src_ptr")) 1)))
            (.seq (.assign (.var "dst_ptr") (.binop .add (.copy (.var "new_buf") 1) (.copy (.var "i") 1)))
              (.seq (.assign (.deref (.var "dst_ptr")) (.op (.copy (.var "val") 1)))
                (.seq (.assign (.var "i") (.binop .add (.copy (.var "i") 1) (.lit (.int 1))))
                  (.cont 0))))))))

def vecPushGrowBranchPL : PL.Stmt :=
  .seq (.assign (.var "new_cap") (.binop .mul (.copy (.var "cap") 1) (.lit (.int 2))))
    (.seq (.allocDyn (.var "new_buf") (.copy (.var "new_cap") 1))
      (.seq (.assign (.var "i") (.op (.lit (.int 0))))
        (.seq vecPushCopyLoopStmt
          (.seq (.free (.copy (.var "buf") 1))
            (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
              (.assign (.proj (.deref (.var "v")) 1) (.op (.copy (.var "new_cap") 1))))))))

def vecPushTailPL : PL.Stmt :=
  .seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
    (.seq (.assign (.var "elem_ptr") (.binop .add (.copy (.var "buf") 1) (.copy (.var "len") 1)))
      (.seq (.assign (.deref (.var "elem_ptr")) (.op (.copy (.var "r") 1)))
        (.seq (.assign (.var "new_len") (.binop .add (.copy (.var "len") 1) (.lit (.int 1))))
          (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.copy (.var "new_len") 1)))
            (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)))))

def vecMutRefPushPLDecl : PL.FunDecl :=
  { name := "vec_mut_ref_push"
    params := ["v", "r"]
    locals := [("buf", 1), ("cap", 1), ("len", 1), ("cond", 1), ("new_cap", 1),
               ("new_buf", 1), ("i", 1), ("src_ptr", 1), ("dst_ptr", 1), ("val", 1),
               ("elem_ptr", 1), ("new_len", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
        (.seq (.assign (.var "cap") (.op (.copy (.proj (.deref (.var "v")) 1) 1)))
          (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
            (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "len") 1) (.copy (.var "cap") 1)))
              (.seq
                (.ite (.copy (.var "cond") 1)
                  (.ite (.copy (.var "cap") 1)
                    vecPushGrowBranchPL
                    (.seq (.allocDyn (.var "new_buf") (.lit (.int 1)))
                      (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
                        (.assign (.proj (.deref (.var "v")) 1) (.op (.lit (.int 1)))))))
                  .skip)
                vecPushTailPL)))) }

def vecMutRefGetMutPLDecl : PL.FunDecl :=
  { name := "vec_mut_ref_get_mut"
    params := ["v", "idx"]
    locals := [("cond", 1), ("len", 1), ("buf", 1), ("elem_ptr", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.var "cond") (.binop .le (.copy (.var "idx") 1) (.lit (.int (-1)))))
        (.seq
          (.ite (.copy (.var "cond") 1) .panic .skip)
          (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
            (.seq (.assign (.var "cond") (.binop .le (.copy (.var "len") 1) (.copy (.var "idx") 1)))
              (.seq
                (.ite (.copy (.var "cond") 1) .panic .skip)
                (.seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
                  (.seq (.assign (.var "elem_ptr") (.binop .add (.copy (.var "buf") 1) (.copy (.var "idx") 1)))
                    (.seq (.assign (.var "ret") (.op (.copy (.deref (.var "elem_ptr")) 1)))
                      .ret))))))) }

def vecMutRefFreePLDecl : PL.FunDecl :=
  { name := "vec_mut_ref_free"
    params := ["v"]
    locals := [("cap", 1), ("buf", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.var "cap") (.op (.copy (.proj (.var "v") 1) 1)))
        (.seq
          (.ite (.copy (.var "cap") 1)
            (.seq (.assign (.var "buf") (.op (.copy (.proj (.var "v") 0) 1)))
              (.free (.copy (.var "buf") 1)))
            .skip)
          (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)) }

/-! ### Pure `EmptyE` `FnLeanNested` & `FnSem` Models -/

@[reducible] def vecMutRefNewStub : LLBCSharp.FunDecl := vecMutRefNewSig.toSymbolicStub
@[reducible] def vecMutRefPushStub : LLBCSharp.FunDecl :=
  withRemSlotTys vecMutRefPushSig (LLBCSharp.inferRemSlotTysFunSig vecMutRefPushSig)
@[reducible] def vecMutRefGetMutStub : LLBCSharp.FunDecl :=
  withRemSlotTys vecMutRefGetMutSig (LLBCSharp.inferRemSlotTysFunSig vecMutRefGetMutSig)
@[reducible] def vecMutRefFreeStub : LLBCSharp.FunDecl := vecMutRefFreeSig.toSymbolicStub

def vecMutRefNewCore :
    Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int × (List Int → ITree (BaseE ⊕ₑ EmptyE) Unit)) :=
  fun _ => .ret ([], fun _ => .ret ())

def vecMutRefPushCore :
    List Int × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int)) ×
          ((List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)) ×
           (List Int → ITree (BaseE ⊕ₑ EmptyE) (Int × List Int)))) :=
  fun (xs, x_init) =>
    .ret ((),
      (fun _ => .ret (xs ++ [x_init])),
      (fun xs_after => .ret xs_after,
       fun xs_after =>
         match xs_after[xs.length]? with
         | some x_fin => .ret (x_fin, xs_after.take xs.length)
         | none => ITree.ub))

def vecMutRefGetMutCore :
    List Int × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Int × (Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)) ×
          ((List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)) ×
           (List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)))) ⊕
         ((Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int)) ×
          ((List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)) ×
           (List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int))))) :=
  fun (xs, idx) =>
    if idx < 0 then
      .ret (.inr ((fun _ => .ret xs),
        (fun xs_after => .ret xs_after, fun xs_after => .ret xs_after)))
    else
      let i := idx.toNat
      match xs[i]? with
      | some x_cur =>
          .ret (.inl (x_cur,
            (fun x_new => .ret (xs.set i x_new)),
            (fun xs_after => .ret xs_after,
             fun xs_after => .ret xs_after)))
      | none =>
          .ret (.inr ((fun _ => .ret xs),
            (fun xs_after => .ret xs_after, fun xs_after => .ret xs_after)))

def vecMutRefFreeCore :
    List Int → ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs => .ret ((), fun _ => .ret xs)

def vecMutRefNewFn : LLBCSharp.FnLeanNested EmptyE vecMutRefNewStub := vecMutRefNewCore
def vecMutRefPushFn : LLBCSharp.FnLeanNested EmptyE vecMutRefPushStub := vecMutRefPushCore
def vecMutRefGetMutFn : LLBCSharp.FnLeanPanicNested EmptyE vecMutRefGetMutStub := vecMutRefGetMutCore
def vecMutRefFreeFn : LLBCSharp.FnLeanNested EmptyE vecMutRefFreeStub := vecMutRefFreeCore

def vecMutRefNewSem : LLBCSharp.FnSem EmptyE :=
  LLBCSharp.wrapFnToSemNested vecMutRefNewStub vecMutRefNewFn

def vecMutRefPushSem : LLBCSharp.FnSem EmptyE :=
  LLBCSharp.wrapFnToSemNested vecMutRefPushStub vecMutRefPushFn

def vecMutRefGetMutSem : LLBCSharp.FnSem EmptyE :=
  LLBCSharp.wrapFnToSemPanicNested vecMutRefGetMutStub vecMutRefGetMutFn

def vecMutRefFreeSem : LLBCSharp.FnSem EmptyE :=
  LLBCSharp.wrapFnToSemNested vecMutRefFreeStub vecMutRefFreeFn

theorem vecMutRef_sigs_wf :
    vecMutRefNewPLDecl.MatchesLLBCSig vecMutRefNewSig ∧
    vecMutRefPushPLDecl.MatchesLLBCSig vecMutRefPushSig ∧
    vecMutRefGetMutPLDecl.MatchesLLBCSig vecMutRefGetMutSig ∧
    vecMutRefFreePLDecl.MatchesLLBCSig vecMutRefFreeSig ∧
    LLBCSharp.wellShapedNested2Sig vecMutRefPushStub.regions
      (vecMutRefPushStub.params.map Prod.snd) vecMutRefPushStub.retTy = Bool.true ∧
    LLBCSharp.wellShapedNested2Sig vecMutRefGetMutStub.regions
      (vecMutRefGetMutStub.params.map Prod.snd) vecMutRefGetMutStub.retTy = Bool.true := by
  refine ⟨⟨rfl, rfl, rfl, by decide⟩, ⟨rfl, rfl, rfl, by decide⟩,
    ⟨rfl, rfl, rfl, by decide⟩, ⟨rfl, rfl, rfl, by decide⟩, by decide, by decide⟩

end Definitions

/-! ## 3. Low-Level `PL` Body Weakest Preconditions -/

section PLBodies

private theorem pointsToSlice_triple_elim {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ : PL.Cell) :
    (a ↦slice{dq} [c₀, c₁, c₂] : IProp GF) ⊢
      (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗ (a.shift 2 ↦cell{dq} c₂) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq, PL.Addr.shift_shift, show (1 : Nat) + 1 = 2 from rfl]

private theorem pointsToSlice_triple_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ : PL.Cell) :
    (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗ (a.shift 2 ↦cell{dq} c₂) ⊢
      (a ↦slice{dq} [c₀, c₁, c₂] : IProp GF) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq, PL.Addr.shift_shift, show (1 : Nat) + 1 = 2 from rfl]

private theorem twp_pl_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {env : PL.Iris.VarEnv} {body : PL.Stmt} {Φ : PL.Iris.RtVal → IProp GF} :
    WP (PL.Iris.toRuntimeStmt env body) @ st ; E [{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (PL.Iris.toRuntimeStmt env body)) @ st ; E [{ Φ }]
      | .eff (.brk 0) => Φ .unit
      | .eff (.brk (i + 1)) => Φ (.eff (.brk i))
      | .eff (.cont 0) => WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E [{ Φ }]
      | .eff (.cont (i + 1)) => Φ (.eff (.cont i))
      | .eff .panic => Φ (.eff .panic)
      | .eff .abort => Φ (.eff .abort)
      | .eff .ret => Φ (.eff .ret) }] ⊢
      WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E [{ Φ }] := by
  dsimp only [PL.Iris.toRuntimeStmt]
  rw [← show (PL.Iris.EctxItem.loop (PL.Iris.toRuntimeStmt env body)).fillItem
      (PL.Iris.toRuntimeStmt env body) =
      .loop (PL.Iris.toRuntimeStmt env body) (PL.Iris.toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.twp_bind_fillItem (.loop (PL.Iris.toRuntimeStmt env body)))
  iapply _root_.Iris.twp.wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.twp_loop_panic $$ Hw
    | abort => iapply PL.Iris.twp_loop_abort $$ Hw
    | ret => iapply PL.Iris.twp_loop_ret $$ Hw

private theorem twp_seq_assign_var_lit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst : PL.BlockId} {old_c : PL.Cell} {l : PL.Lit} {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗
    ((⟨b_dst, 0⟩ ↦cell .lit l) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩])) (.val (.val [.lit l]))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hk
  iapply PL.Iris.twp_seq
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst

private theorem twp_seq_assign_var_copy_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst b_src : PL.BlockId} {old_c c_src : PL.Cell} {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗
    ((⟨b_dst, 0⟩ ↦cell c_src) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.load (.val (.val [.ptr ⟨b_src, 0⟩])) 1)) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hsrc Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  iapply PL.Iris.twp_load_cell $$ Hsrc
  iintro Hsrc; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst Hsrc

private theorem twp_seq_assign_var_proj_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst b_v : PL.BlockId} {k : Nat} {old_c c_k : PL.Cell} {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b_v, k⟩ ↦cell c_k) -∗
    ((⟨b_dst, 0⟩ ↦cell c_k) -∗ (⟨b_v, k⟩ ↦cell c_k) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.load (.proj (.val (.val [.ptr ⟨b_v, 0⟩])) k) 1)) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hvk Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem _ =
      PL.Iris.Expr.load (.proj (.val (.val [.ptr ⟨b_v, 0⟩])) k) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply PL.Iris.twp_proj
  dsimp only [PL.Iris.EctxItem.fillItem, PL.Addr.shift]; rw [Nat.zero_add]
  iapply PL.Iris.twp_load_cell $$ Hvk
  iintro Hvk
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst Hvk

private theorem twp_seq_assign_var_proj_deref {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst b_v : PL.BlockId} {a : PL.Addr} {k : Nat} {old_c c_ak : PL.Cell} {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (a.shift k ↦cell c_ak) -∗
    ((⟨b_dst, 0⟩ ↦cell c_ak) -∗ (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (a.shift k ↦cell c_ak) -∗
      WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.load (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) 1)) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hv Hak Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem _ =
      PL.Iris.Expr.load (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  rw [← show (PL.Iris.EctxItem.proj k).fillItem _ =
      PL.Iris.Expr.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj k))
  iapply PL.Iris.twp_load_cell $$ Hv
  iintro Hv; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_load_cell $$ Hak
  iintro Hak
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst Hv Hak

private theorem twp_seq_assign_var_deref_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst b_ptr : PL.BlockId} {a_p : PL.Addr} {old_c c_p : PL.Cell} {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b_ptr, 0⟩ ↦cell .ptr a_p) -∗ (a_p ↦cell c_p) -∗
    ((⟨b_dst, 0⟩ ↦cell c_p) -∗ (⟨b_ptr, 0⟩ ↦cell .ptr a_p) -∗ (a_p ↦cell c_p) -∗
      WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.load (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1) 1)) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hptr Hap Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem _ =
      PL.Iris.Expr.load (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_load_cell $$ Hap
  iintro Hap
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst Hptr Hap

private theorem twp_seq_assign_var_binop_vv {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (op : PL.BinOp) {b_dst b₀ b₁ : PL.BlockId} {old_c c_res : PL.Cell} {n₀ n₁ : Int}
    (hres : PL.Iris.evalBinOp op n₀ n₁ = [c_res]) {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b₀, 0⟩ ↦cell .lit (.int n₀)) -∗ (⟨b₁, 0⟩ ↦cell .lit (.int n₁)) -∗
    ((⟨b_dst, 0⟩ ↦cell c_res) -∗
      (⟨b₀, 0⟩ ↦cell .lit (.int n₀)) -∗ (⟨b₁, 0⟩ ↦cell .lit (.int n₁)) -∗
      WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.binop op (.load (.val (.val [.ptr ⟨b₀, 0⟩])) 1)
            (.load (.val (.val [.ptr ⟨b₁, 0⟩])) 1))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hb0 Hb1 Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.binopL op _).fillItem _ =
      PL.Iris.Expr.binop op (.load (.val (.val [.ptr ⟨b₀, 0⟩])) 1) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopL op _))
  iapply PL.Iris.twp_load_cell $$ Hb0
  iintro Hb0; dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.binopR op _).fillItem _ =
      PL.Iris.Expr.binop op (.val (.val [.lit (.int n₀)])) (.load (.val (.val [.ptr ⟨b₁, 0⟩])) 1) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopR op _))
  iapply PL.Iris.twp_load_cell $$ Hb1
  iintro Hb1; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_binop
  rw [hres]
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst Hb0 Hb1

private theorem twp_seq_assign_var_binop_vl {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (op : PL.BinOp) {b_dst b₀ : PL.BlockId} {old_c c_res : PL.Cell} {n₀ n₁ : Int}
    (hres : PL.Iris.evalBinOp op n₀ n₁ = [c_res]) {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b₀, 0⟩ ↦cell .lit (.int n₀)) -∗
    ((⟨b_dst, 0⟩ ↦cell c_res) -∗ (⟨b₀, 0⟩ ↦cell .lit (.int n₀)) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.binop op (.load (.val (.val [.ptr ⟨b₀, 0⟩])) 1) (.val (.val [.lit (.int n₁)])))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hb0 Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.binopL op _).fillItem _ =
      PL.Iris.Expr.binop op (.load (.val (.val [.ptr ⟨b₀, 0⟩])) 1) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopL op _))
  iapply PL.Iris.twp_load_cell $$ Hb0
  iintro Hb0; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_binop
  rw [hres]
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst Hb0

private theorem twp_seq_assign_var_ptr_add_vv {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst b_ptr b_off : PL.BlockId} {old_c : PL.Cell} {a_p : PL.Addr} {n : Int}
    (hnonneg : 0 ≤ n) {e_rest : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b_ptr, 0⟩ ↦cell .ptr a_p) -∗ (⟨b_off, 0⟩ ↦cell .lit (.int n)) -∗
    ((⟨b_dst, 0⟩ ↦cell .ptr (a_p.shift n.toNat)) -∗
      (⟨b_ptr, 0⟩ ↦cell .ptr a_p) -∗ (⟨b_off, 0⟩ ↦cell .lit (.int n)) -∗
      WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.binop .add (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1)
            (.load (.val (.val [.ptr ⟨b_off, 0⟩])) 1))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hptr Hoff Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.binopL .add _).fillItem _ =
      PL.Iris.Expr.binop .add (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopL .add _))
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr; dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.binopR .add _).fillItem _ =
      PL.Iris.Expr.binop .add (.val (.val [.ptr a_p])) (.load (.val (.val [.ptr ⟨b_off, 0⟩])) 1) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopR .add _))
  iapply PL.Iris.twp_load_cell $$ Hoff
  iintro Hoff; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.twp_ptr_add hnonneg)
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ Hdst Hptr Hoff

private theorem twp_seq_assign_var_binop_self_vl {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (op : PL.BinOp) {b₀ : PL.BlockId} {c_res : PL.Cell} {n₀ n₁ : Int}
    (hres : PL.Iris.evalBinOp op n₀ n₁ = [c_res]) {e_rest : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b₀, 0⟩ ↦cell .lit (.int n₀)) -∗
    ((⟨b₀, 0⟩ ↦cell c_res) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b₀, 0⟩]))
          (.binop op (.load (.val (.val [.ptr ⟨b₀, 0⟩])) 1) (.val (.val [.lit (.int n₁)])))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hb0 Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b₀, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.binopL op _).fillItem _ =
      PL.Iris.Expr.binop op (.load (.val (.val [.ptr ⟨b₀, 0⟩])) 1) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopL op _))
  iapply PL.Iris.twp_load_cell $$ Hb0
  iintro Hb0; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_binop
  rw [hres]
  iapply PL.Iris.twp_store_cell $$ Hb0
  iintro Hb0
  iapply Hk $$ Hb0

private theorem twp_ite_var_nz {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_c : PL.BlockId} (n : Int) (hne : n ≠ 0) {e₀ e₁ : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_c, 0⟩ ↦cell .lit (.int n)) -∗
    ((⟨b_c, 0⟩ ↦cell .lit (.int n)) -∗ WP e₀ @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁) @ st ; E [{ Φ }] := by
  iintro Hc Hk
  rw [← show (PL.Iris.EctxItem.ite e₀ e₁).fillItem _ =
      PL.Iris.Expr.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite e₀ e₁))
  iapply PL.Iris.twp_load_cell $$ Hc
  iintro Hc; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.twp_ite_true hne)
  iapply Hk $$ Hc

private theorem twp_ite_var_z {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_c : PL.BlockId} {e₀ e₁ : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_c, 0⟩ ↦cell .lit (.int 0)) -∗
    ((⟨b_c, 0⟩ ↦cell .lit (.int 0)) -∗ WP e₁ @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁) @ st ; E [{ Φ }] := by
  iintro Hc Hk
  rw [← show (PL.Iris.EctxItem.ite e₀ e₁).fillItem _ =
      PL.Iris.Expr.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite e₀ e₁))
  iapply PL.Iris.twp_load_cell $$ Hc
  iintro Hc; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_ite_false
  iapply Hk $$ Hc

private theorem twp_seq_ite_var_nz {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_c : PL.BlockId} (n : Int) (hne : n ≠ 0) {e₀ e₁ e_rest : PL.Iris.Expr}
    {Ψ Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_c, 0⟩ ↦cell .lit (.int n)) -∗
    ((⟨b_c, 0⟩ ↦cell .lit (.int n)) -∗ WP e₀ @ st ; E [{ Ψ }]) -∗
    (∀ w, Ψ w -∗ match w with | .val _ => WP e_rest @ st ; E [{ Φ }] | .eff eff => Φ (.eff eff)) -∗
    WP (PL.Iris.Expr.seq (.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁) e_rest) @ st ; E [{ Φ }] := by
  iintro Hc Hk Hcont
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.ite e₀ e₁).fillItem _ =
      PL.Iris.Expr.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite e₀ e₁))
  iapply PL.Iris.twp_load_cell $$ Hc
  iintro Hc; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.twp_ite_true hne)
  iapply _root_.Iris.twp.wand $$ (Hk $$ Hc)
  iintro %w Hw
  cases w with
  | val v => iapply Hcont $$ %(.val v) Hw
  | eff eff => iapply Hcont $$ %(.eff eff) Hw

private theorem twp_seq_ite_var_z {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_c : PL.BlockId} {e₀ e₁ e_rest : PL.Iris.Expr}
    {Ψ Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_c, 0⟩ ↦cell .lit (.int 0)) -∗
    ((⟨b_c, 0⟩ ↦cell .lit (.int 0)) -∗ WP e₁ @ st ; E [{ Ψ }]) -∗
    (∀ w, Ψ w -∗ match w with | .val _ => WP e_rest @ st ; E [{ Φ }] | .eff eff => Φ (.eff eff)) -∗
    WP (PL.Iris.Expr.seq (.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁) e_rest) @ st ; E [{ Φ }] := by
  iintro Hc Hk Hcont
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.ite e₀ e₁).fillItem _ =
      PL.Iris.Expr.ite (.load (.val (.val [.ptr ⟨b_c, 0⟩])) 1) e₀ e₁ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite e₀ e₁))
  iapply PL.Iris.twp_load_cell $$ Hc
  iintro Hc; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_ite_false
  iapply _root_.Iris.twp.wand $$ (Hk $$ Hc)
  iintro %w Hw
  cases w with
  | val v => iapply Hcont $$ %(.val v) Hw
  | eff eff => iapply Hcont $$ %(.eff eff) Hw

private theorem twp_seq_store_deref_proj_lit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_v : PL.BlockId} {a : PL.Addr} {k : Nat} {old_c : PL.Cell} {l : PL.Lit}
    {e_rest : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (a.shift k ↦cell old_c) -∗
    ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (a.shift k ↦cell .lit l) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) (.val (.val [.lit l]))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hv Hak Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeL _).fillItem _ =
      PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL _))
  rw [← show (PL.Iris.EctxItem.proj k).fillItem _ =
      PL.Iris.Expr.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj k))
  iapply PL.Iris.twp_load_cell $$ Hv
  iintro Hv; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_store_cell $$ Hak
  iintro Hak
  iapply Hk $$ Hv Hak

private theorem twp_seq_store_deref_proj_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_v b_src : PL.BlockId} {a : PL.Addr} {k : Nat} {old_c c_src : PL.Cell}
    {e_rest : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗ (a.shift k ↦cell old_c) -∗
    ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗ (a.shift k ↦cell c_src) -∗
      WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k)
          (.load (.val (.val [.ptr ⟨b_src, 0⟩])) 1)) e_rest) @ st ; E [{ Φ }] := by
  iintro Hv Hsrc Hak Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  iapply PL.Iris.twp_load_cell $$ Hsrc
  iintro Hsrc; dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL _).fillItem _ =
      PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL _))
  rw [← show (PL.Iris.EctxItem.proj k).fillItem _ =
      PL.Iris.Expr.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj k))
  iapply PL.Iris.twp_load_cell $$ Hv
  iintro Hv; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_store_cell $$ Hak
  iintro Hak
  iapply Hk $$ Hv Hsrc Hak

private theorem twp_seq_store_deref_var_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dstPtr b_src : PL.BlockId} {a_dst : PL.Addr} {old_c c_src : PL.Cell}
    {e_rest : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dstPtr, 0⟩ ↦cell .ptr a_dst) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗ (a_dst ↦cell old_c) -∗
    ((⟨b_dstPtr, 0⟩ ↦cell .ptr a_dst) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗ (a_dst ↦cell c_src) -∗
      WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.load (.val (.val [.ptr ⟨b_dstPtr, 0⟩])) 1)
          (.load (.val (.val [.ptr ⟨b_src, 0⟩])) 1)) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hsrc Hadst Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.load (.val (.val [.ptr ⟨b_dstPtr, 0⟩])) 1) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  iapply PL.Iris.twp_load_cell $$ Hsrc
  iintro Hsrc; dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL _).fillItem _ =
      PL.Iris.Expr.store (.load (.val (.val [.ptr ⟨b_dstPtr, 0⟩])) 1) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL _))
  iapply PL.Iris.twp_load_cell $$ Hdst
  iintro Hdst; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_store_cell $$ Hadst
  iintro Hadst
  iapply Hk $$ Hdst Hsrc Hadst

private theorem twp_seq_allocDyn_lit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst : PL.BlockId} {old_c : PL.Cell} {n : Int} (hnonneg : 0 ≤ n)
    {e_rest : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗
    (∀ bi : PL.BlockId, (bi ↦sz n.toNat) -∗ (⟨bi, 0⟩ ↦slice List.replicate n.toNat .bot) -∗
      (⟨b_dst, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩])) (.allocDyn (.val (.val (.int n))))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  iapply (PL.Iris.twp_allocDyn hnonneg)
  iintro %bi Hbi_sz Hbi_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ %bi Hbi_sz Hbi_sl Hdst

private theorem twp_seq_allocDyn_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_dst b_sz : PL.BlockId} {old_c : PL.Cell} {n : Int} (hnonneg : 0 ≤ n)
    {e_rest : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_dst, 0⟩ ↦cell old_c) -∗ (⟨b_sz, 0⟩ ↦cell .lit (.int n)) -∗
    (∀ bi : PL.BlockId, (bi ↦sz n.toNat) -∗ (⟨bi, 0⟩ ↦slice List.replicate n.toNat .bot) -∗
      (⟨b_dst, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_sz, 0⟩ ↦cell .lit (.int n)) -∗
      WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq
        (.store (.val (.val [.ptr ⟨b_dst, 0⟩]))
          (.allocDyn (.load (.val (.val [.ptr ⟨b_sz, 0⟩])) 1))) e_rest) @ st ; E [{ Φ }] := by
  iintro Hdst Hsz Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.val (.val [.ptr ⟨b_dst, 0⟩])) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.allocDyn).fillItem _ =
      PL.Iris.Expr.allocDyn (.load (.val (.val [.ptr ⟨b_sz, 0⟩])) 1) from rfl]
  iapply (PL.Iris.twp_bind_fillItem .allocDyn)
  iapply PL.Iris.twp_load_cell $$ Hsz
  iintro Hsz; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.twp_allocDyn hnonneg)
  iintro %bi Hbi_sz Hbi_sl
  iapply PL.Iris.twp_store_cell $$ Hdst
  iintro Hdst
  iapply Hk $$ %bi Hbi_sz Hbi_sl Hdst Hsz

private theorem twp_store_deref_proj_lit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_v : PL.BlockId} {a : PL.Addr} {k : Nat} {old_c : PL.Cell} {l : PL.Lit}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (a.shift k ↦cell old_c) -∗
    ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (a.shift k ↦cell .lit l) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) (.val (.val [.lit l]))) @ st ; E [{ Φ }] := by
  iintro Hv Hak Hk
  rw [← show (PL.Iris.EctxItem.storeL _).fillItem _ =
      PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL _))
  rw [← show (PL.Iris.EctxItem.proj k).fillItem _ =
      PL.Iris.Expr.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj k))
  iapply PL.Iris.twp_load_cell $$ Hv
  iintro Hv; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_store_cell $$ Hak
  iintro Hak
  iapply Hk $$ Hv Hak

private theorem twp_store_deref_proj_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_v b_src : PL.BlockId} {a : PL.Addr} {k : Nat} {old_c c_src : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗ (a.shift k ↦cell old_c) -∗
    ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_src, 0⟩ ↦cell c_src) -∗ (a.shift k ↦cell c_src) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k)
        (.load (.val (.val [.ptr ⟨b_src, 0⟩])) 1)) @ st ; E [{ Φ }] := by
  iintro Hv Hsrc Hak Hk
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ =
      PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  iapply PL.Iris.twp_load_cell $$ Hsrc
  iintro Hsrc; dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL _).fillItem _ =
      PL.Iris.Expr.store (.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k) _ from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL _))
  rw [← show (PL.Iris.EctxItem.proj k).fillItem _ =
      PL.Iris.Expr.proj (.load (.val (.val [.ptr ⟨b_v, 0⟩])) 1) k from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj k))
  iapply PL.Iris.twp_load_cell $$ Hv
  iintro Hv; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_store_cell $$ Hak
  iintro Hak
  iapply Hk $$ Hv Hsrc Hak

private theorem twp_seq_free_var {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {b_ptr bi : PL.BlockId} {cap : Nat} {vs : PL.PLVal} (hlen : vs.length = cap)
    {e_rest : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    (⟨b_ptr, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (bi ↦sz cap) -∗ (⟨bi, 0⟩ ↦slice vs) -∗
    ((⟨b_ptr, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ WP e_rest @ st ; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.seq (.free (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1)) e_rest) @ st ; E [{ Φ }] := by
  iintro Hptr Hsz Hsl Hk
  iapply PL.Iris.twp_seq
  rw [← show (PL.Iris.EctxItem.free).fillItem _ =
      PL.Iris.Expr.free (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1) from rfl]
  iapply (PL.Iris.twp_bind_fillItem .free)
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr; dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.twp_free hlen) $$ Hsz Hsl
  dsimp only
  iapply Hk $$ Hptr

private theorem ownBlocks_vec3_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (b0 b1 b2 : PL.BlockId) (c00 c01 c02 c1 c2 : PL.Cell) :
    ⊢@{IProp GF}
      (b0 ↦sz 3) -∗ (⟨b0, 0⟩ ↦cell c00) -∗ (⟨b0, 1⟩ ↦cell c01) -∗ (⟨b0, 2⟩ ↦cell c02) -∗
      (b1 ↦sz 1) -∗ (⟨b1, 0⟩ ↦cell c1) -∗ (b2 ↦sz 1) -∗ (⟨b2, 0⟩ ↦cell c2) -∗
      PL.Iris.ownBlocks [(b0, [c00, c01, c02]), (b1, [c1]), (b2, [c2])] := by
  iintro H0s H00 H01 H02 H1s H1c H2s H2c
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  isplitl [H0s]; · iexact H0s
  isplitl [H00 H01 H02]
  · iapply (pointsToSlice_triple_intro ⟨b0, 0⟩ (.own 1) c00 c01 c02)
    rw [show (⟨b0, 0⟩ : PL.Addr).shift 1 = ⟨b0, 1⟩ from rfl,
        show (⟨b0, 0⟩ : PL.Addr).shift 2 = ⟨b0, 2⟩ from rfl]
    iframe H00 H01 H02
  isplitl [H1s]; · iexact H1s
  isplitl [H1c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b1, 0⟩ (.own 1) c1).mpr $$ H1c
  isplitl [H2s]; · iexact H2s
  isplitl [H2c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b2, 0⟩ (.own 1) c2).mpr $$ H2c
  ipureintro; trivial

private theorem ownBlocks_vecPush_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (bs : List PL.BlockId) (cs : List PL.Cell) (hsz : bs.length = cs.length) :
    ([∗list] p ∈ bs.zip cs, (p.1 ↦sz 1) ∗ (⟨p.1, 0⟩ ↦cell p.2)) ⊢@{IProp GF}
      PL.Iris.ownBlocks (bs.zip (cs.map fun c => [c])) := by
  induction bs generalizing cs with
  | nil => cases cs with | nil => simp; iintro _; ipureintro; trivial | cons => cases hsz
  | cons b bs ih =>
    cases cs with
    | nil => cases hsz
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hsz
      simp only [List.zip_cons_cons, List.map_cons, PL.Iris.ownBlocks_cons, List.length_singleton]
      iintro ⟨⟨Hsz, Hc⟩, Hrest⟩
      isplitl [Hsz]; · iexact Hsz
      isplitl [Hc]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b, 0⟩ (.own 1) c).mpr $$ Hc
      · iapply (ih cs hsz) $$ Hrest

private theorem ownBlocks_vec6_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (b0 b1 b2 b3 b4 b5 : PL.BlockId) (c0 c1 c2 c3 c4 c5 : PL.Cell) :
    ⊢@{IProp GF}
      (b0 ↦sz 1) -∗ (⟨b0, 0⟩ ↦cell c0) -∗ (b1 ↦sz 1) -∗ (⟨b1, 0⟩ ↦cell c1) -∗
      (b2 ↦sz 1) -∗ (⟨b2, 0⟩ ↦cell c2) -∗ (b3 ↦sz 1) -∗ (⟨b3, 0⟩ ↦cell c3) -∗
      (b4 ↦sz 1) -∗ (⟨b4, 0⟩ ↦cell c4) -∗ (b5 ↦sz 1) -∗ (⟨b5, 0⟩ ↦cell c5) -∗
      PL.Iris.ownBlocks [(b0, [c0]), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]), (b5, [c5])] := by
  iintro H0s H0c H1s H1c H2s H2c H3s H3c H4s H4c H5s H5c
  rw [show [(b0, [c0]), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]), (b5, [c5])] =
      ([b0, b1, b2, b3, b4, b5].zip (List.map (fun c => [c]) [c0, c1, c2, c3, c4, c5])) from rfl]
  iapply (ownBlocks_vecPush_intro [b0, b1, b2, b3, b4, b5] [c0, c1, c2, c3, c4, c5] rfl)
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iframe H0s H0c H1s H1c H2s H2c H3s H3c H4s H4c H5s H5c
  simp; ipureintro; trivial

private theorem ownBlocks_vecPush14_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : PL.BlockId)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : PL.Cell) :
    ⊢@{IProp GF}
      (b0 ↦sz 1) -∗ (⟨b0, 0⟩ ↦cell c0) -∗ (b1 ↦sz 1) -∗ (⟨b1, 0⟩ ↦cell c1) -∗
    (b2 ↦sz 1) -∗ (⟨b2, 0⟩ ↦cell c2) -∗ (b3 ↦sz 1) -∗ (⟨b3, 0⟩ ↦cell c3) -∗
    (b4 ↦sz 1) -∗ (⟨b4, 0⟩ ↦cell c4) -∗ (b5 ↦sz 1) -∗ (⟨b5, 0⟩ ↦cell c5) -∗
    (b6 ↦sz 1) -∗ (⟨b6, 0⟩ ↦cell c6) -∗ (b7 ↦sz 1) -∗ (⟨b7, 0⟩ ↦cell c7) -∗
    (b8 ↦sz 1) -∗ (⟨b8, 0⟩ ↦cell c8) -∗ (b9 ↦sz 1) -∗ (⟨b9, 0⟩ ↦cell c9) -∗
    (b10 ↦sz 1) -∗ (⟨b10, 0⟩ ↦cell c10) -∗ (b11 ↦sz 1) -∗ (⟨b11, 0⟩ ↦cell c11) -∗
    (b12 ↦sz 1) -∗ (⟨b12, 0⟩ ↦cell c12) -∗ (b13 ↦sz 1) -∗ (⟨b13, 0⟩ ↦cell c13) -∗
    PL.Iris.ownBlocks
      [(b0, [c0]), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]), (b5, [c5]), (b6, [c6]),
       (b7, [c7]), (b8, [c8]), (b9, [c9]), (b10, [c10]), (b11, [c11]), (b12, [c12]), (b13, [c13])] := by
  iintro H0s H0c H1s H1c H2s H2c H3s H3c H4s H4c H5s H5c H6s H6c
    H7s H7c H8s H8c H9s H9c H10s H10c H11s H11c H12s H12c H13s H13c
  rw [show [(b0, [c0]), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]), (b5, [c5]), (b6, [c6]),
      (b7, [c7]), (b8, [c8]), (b9, [c9]), (b10, [c10]), (b11, [c11]), (b12, [c12]), (b13, [c13])] =
      ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13].zip
        (List.map (fun c => [c]) [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13])) from rfl]
  iapply (ownBlocks_vecPush_intro [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]
    [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] rfl)
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iframe H0s H0c H1s H1c H2s H2c H3s H3c H4s H4c H5s H5c H6s H6c
    H7s H7c H8s H8c H9s H9c H10s H10c H11s H11c H12s H12c H13s H13c
  simp; ipureintro; trivial

theorem wp_vecMutRefNew_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {retBlock : PL.BlockId}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 3) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot, .bot]) -∗
      ▷ Φ (.val [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) -∗
      WP (PL.Iris.Expr.callWrap [] retBlock 3
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefNewPLDecl.body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl HΦ
  dsimp only [vecMutRefNewPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hret]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap [] retBlock 3).fillItem _ =
      PL.Iris.Expr.callWrap [] retBlock 3 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [] retBlock 3))
  rw [← show (PL.Iris.EctxItem.seq _).fillItem _ = PL.Iris.Expr.seq _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq _))
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR _))
  rw [← show (PL.Iris.EctxItem.splatR _).fillItem _ = PL.Iris.Expr.splat _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.splatR _))
  iapply PL.Iris.wp_splat; iintro !>
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_splat; iintro !>
  rw [show ([PL.Cell.lit (PL.Lit.int 0)] ++ ([PL.Cell.lit (PL.Lit.int 0)] ++ [PL.Cell.lit (PL.Lit.int 0)])) =
      [.lit (.int 0), .lit (.int 0), .lit (.int 0)] from rfl]
  iapply (PL.Iris.wp_store (old_vs := [.bot, .bot, .bot])
    (v := [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) (by nofun) rfl) $$ Hret_sl
  iintro !> Hret_sl
  iapply PL.Iris.wp_seq_val; iintro !>
  iapply PL.Iris.wp_val
  iapply (PL.Iris.wp_callWrap_ret [] (localBlocks := []) (retSz := 3)
    (v_ret := [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) rfl rfl) $$ [] Hret_sz Hret_sl HΦ
  · dsimp only [PL.Iris.ownBlocks]; ipureintro; trivial

theorem wp_vecMutRefFree_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock : PL.BlockId}
    {c₀ c₂ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [c₀, .lit (.int 0), c₂]), (b_cap, [.bot]), (b_buf, [.bot])] -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefFreePLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩ HΦ
  icases (pointsToSlice_triple_elim ⟨b_v, 0⟩ (.own 1) c₀ (.lit (.int 0)) c₂) $$ Hbv_sl with ⟨Hv0, Hv1, Hv2⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  dsimp only [vecMutRefFreePLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hret]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap [b_v, b_cap, b_buf] retBlock 1).fillItem _ =
      PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_v, b_cap, b_buf] retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_proj_var (k := 1)) $$ Hbcap_c [Hv1]
  · irevert Hv1; rw [show (⟨b_v, 0⟩ : PL.Addr).shift 1 = ⟨b_v, 1⟩ from rfl]; iintro $
  iintro Hbcap_c Hv1
  iapply (twp_seq_ite_var_z (Ψ := fun w => iprop(⌜w = .unit⌝ ∗ (⟨b_cap, 0⟩ ↦cell .lit (.int 0)))))
    $$ Hbcap_c
  · iintro Hbcap_c; iapply PL.Iris.twp_val; iframe Hbcap_c; ipureintro; rfl
  iintro %w ⟨%hw, Hbcap_c⟩; subst hw
  iapply twp_seq_assign_var_lit $$ Hret_c
  iintro Hret_c; iapply PL.Iris.twp_val
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [c₀, .lit (.int 0), c₂]), (b_cap, [.lit (.int 0)]), (b_buf, [.bot])]
    (localBlocks := [b_v, b_cap, b_buf]) (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hv0 Hv1 Hv2 Hbcap_sz Hbcap_c Hbbuf_sz Hbbuf_c] Hret_sz [Hret_c] HΦ
  · irevert Hv2
    rw [show (⟨b_v, 0⟩ : PL.Addr).shift 2 = ⟨b_v, 2⟩ from rfl]
    iintro Hv2
    iapply ownBlocks_vec3_intro $$ Hbv_sz Hv0 Hv1 Hv2 Hbcap_sz Hbcap_c Hbbuf_sz Hbbuf_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit .unit)).mpr $$ Hret_c

theorem wp_vecMutRefFree_pl_body_buf {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock bi : PL.BlockId}
    {cap : Nat} {c₂ : PL.Cell} {buf_cells : PL.PLVal}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hcap_pos : 1 ≤ cap) (hlen_buf : buf_cells.length = cap)
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), c₂]),
         (b_cap, [.bot]), (b_buf, [.bot])] -∗
      (bi ↦sz cap) -∗
      (⟨bi, 0⟩ ↦slice buf_cells) -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefFreePLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩ Hbi_sz Hbi_sl HΦ
  icases (pointsToSlice_triple_elim ⟨b_v, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int))) c₂)
    $$ Hbv_sl with ⟨Hv0, Hv1, Hv2⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  dsimp only [vecMutRefFreePLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hbuf, hret]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap [b_v, b_cap, b_buf] retBlock 1).fillItem _ =
      PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_v, b_cap, b_buf] retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_proj_var (k := 1)) $$ Hbcap_c [Hv1]
  · irevert Hv1; rw [show (⟨b_v, 0⟩ : PL.Addr).shift 1 = ⟨b_v, 1⟩ from rfl]; iintro $
  iintro Hbcap_c Hv1
  iapply (twp_seq_ite_var_nz (cap : Int) (Int.ofNat_ne_zero.mpr (by omega))
    (Ψ := fun w => iprop(⌜w = .unit⌝ ∗ (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) ∗
      (⟨b_v, 0⟩ ↦cell .ptr ⟨bi, 0⟩) ∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩))))
    $$ Hbcap_c [Hv0 Hbbuf_c Hbi_sz Hbi_sl]
  · iintro Hbcap_c
    iapply (twp_seq_assign_var_proj_var (k := 0)) $$ Hbbuf_c Hv0
    iintro Hbbuf_c Hv0
    rw [← show (PL.Iris.EctxItem.free).fillItem _ =
        PL.Iris.Expr.free (.load (.val (.val [.ptr ⟨b_buf, 0⟩])) 1) from rfl]
    iapply (PL.Iris.twp_bind_fillItem .free)
    iapply PL.Iris.twp_load_cell $$ Hbbuf_c
    iintro Hbbuf_c; dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (PL.Iris.twp_free hlen_buf) $$ Hbi_sz Hbi_sl
    iframe Hbcap_c Hv0 Hbbuf_c; ipureintro; rfl
  iintro %w ⟨%hw, Hbcap_c, Hv0, Hbbuf_c⟩; subst hw
  iapply twp_seq_assign_var_lit $$ Hret_c
  iintro Hret_c; iapply PL.Iris.twp_val
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), c₂]),
     (b_cap, [.lit (.int (cap : Int))]), (b_buf, [.ptr ⟨bi, 0⟩])]
    (localBlocks := [b_v, b_cap, b_buf]) (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hv0 Hv1 Hv2 Hbcap_sz Hbcap_c Hbbuf_sz Hbbuf_c] Hret_sz [Hret_c] HΦ
  · irevert Hv2
    rw [show (⟨b_v, 0⟩ : PL.Addr).shift 2 = ⟨b_v, 2⟩ from rfl]
    iintro Hv2
    iapply ownBlocks_vec3_intro $$ Hbv_sz Hv0 Hv1 Hv2 Hbcap_sz Hbcap_c Hbbuf_sz Hbbuf_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit .unit)).mpr $$ Hret_c

theorem wp_vecMutRefGetMut_pl_body_neg {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf b_elemPtr retBlock : PL.BlockId}
    {a : PL.Addr} {idx : Int} (hneg : idx < 0)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hidx : calleeEnv "idx" = some b_idx) (hcond : calleeEnv "cond" = some b_cond) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] -∗
      ▷ Φ (.eff .panic) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefGetMutPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, _, _, Hbidx_sl, _, Hbcond_sl, _, _, _, _, _, _, _⟩ HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) (.lit (.int idx))).mp $$ Hbidx_sl with Hbidx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  dsimp only [vecMutRefGetMutPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hidx, hcond]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1).fillItem _ =
      PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_binop_vl .le (c_res := .lit (.int 1))
    (by simp [PL.Iris.evalBinOp, show idx ≤ -1 by omega])) $$ Hbcond_c Hbidx_c
  iintro Hbcond_c Hbidx_c
  iapply (twp_seq_ite_var_nz 1 (by omega) (Ψ := fun w => iprop(⌜w = .eff .panic⌝))) $$ Hbcond_c
  · iintro _Hbcond_c; iapply PL.Iris.twp_val; ipureintro; rfl
  iintro %w %hw; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_callWrap_panic $$ HΦ

theorem wp_vecMutRefGetMut_pl_body_oob {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf b_elemPtr retBlock : PL.BlockId}
    {a : PL.Addr} {len_xs : Nat} {idx : Int}
    (hnonneg : 0 ≤ idx) (hoob : (len_xs : Int) ≤ idx)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] -∗
      (a.shift 2 ↦cell .lit (.int (len_xs : Int))) -∗
      ((a.shift 2 ↦cell .lit (.int (len_xs : Int))) -∗ ▷ Φ (.eff .panic)) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefGetMutPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, Hbv_sl, _, Hbidx_sl, _, Hbcond_sl, _, Hblen_sl, _, _, _, _, _⟩ Ha2 HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) (.lit (.int idx))).mp $$ Hbidx_sl with Hbidx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  dsimp only [vecMutRefGetMutPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hidx, hcond, hlen]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1).fillItem _ =
      PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_binop_vl .le (c_res := .lit (.int 0))
    (by simp [PL.Iris.evalBinOp, show ¬(idx ≤ -1) by omega])) $$ Hbcond_c Hbidx_c
  iintro Hbcond_c Hbidx_c
  iapply (twp_seq_ite_var_z (Ψ := fun w => iprop(⌜w = .unit⌝ ∗ (⟨b_cond, 0⟩ ↦cell .lit (.int 0)))))
    $$ Hbcond_c
  · iintro Hbcond_c; iapply PL.Iris.twp_val; iframe Hbcond_c; ipureintro; rfl
  iintro %w ⟨%hw, Hbcond_c⟩; subst hw
  iapply (twp_seq_assign_var_proj_deref (k := 2)) $$ Hblen_c Hbv_c Ha2
  iintro Hblen_c Hbv_c Ha2
  iapply (twp_seq_assign_var_binop_vv .le (c_res := .lit (.int 1))
    (by simp [PL.Iris.evalBinOp, hoob])) $$ Hbcond_c Hblen_c Hbidx_c
  iintro Hbcond_c Hblen_c Hbidx_c
  iapply (twp_seq_ite_var_nz 1 (by omega)
    (Ψ := fun w => iprop(⌜w = .eff .panic⌝ ∗ (a.shift 2 ↦cell .lit (.int (len_xs : Int))))))
    $$ Hbcond_c [Ha2]
  · iintro _; iapply PL.Iris.twp_val; iframe Ha2; ipureintro; rfl
  iintro %w ⟨%hw, Ha2⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_callWrap_panic $$ (HΦ $$ Ha2)

theorem wp_vecMutRefGetMut_pl_body_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf b_elemPtr retBlock bi : PL.BlockId}
    {a a_elem : PL.Addr} {len_xs : Nat} {idx : Int}
    (hnonneg : 0 ≤ idx) (hlt : idx < (len_xs : Int))
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦cell .ptr ⟨bi, 0⟩) -∗
      (a.shift 2 ↦cell .lit (.int (len_xs : Int))) -∗
      (⟨bi, idx.toNat⟩ ↦cell .ptr a_elem) -∗
      ((a ↦cell .ptr ⟨bi, 0⟩) -∗
        (a.shift 2 ↦cell .lit (.int (len_xs : Int))) -∗
        (⟨bi, idx.toNat⟩ ↦cell .ptr a_elem) -∗
        ▷ Φ (.val [.ptr a_elem])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefGetMutPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbidx_sz, Hbidx_sl, Hbcond_sz, Hbcond_sl,
    Hblen_sz, Hblen_sl, Hbbuf_sz, Hbbuf_sl, Hbelem_sz, Hbelem_sl, _⟩ Ha0 Ha2 Helem HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) (.lit (.int idx))).mp $$ Hbidx_sl with Hbidx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_elemPtr, 0⟩ (.own 1) .bot).mp $$ Hbelem_sl with Hbelem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  dsimp only [vecMutRefGetMutPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hidx, hcond, hlen, hbuf, helem, hret]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1).fillItem _ =
      PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr] retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_binop_vl .le (c_res := .lit (.int 0))
    (by simp [PL.Iris.evalBinOp, show ¬(idx ≤ -1) by omega])) $$ Hbcond_c Hbidx_c
  iintro Hbcond_c Hbidx_c
  iapply (twp_seq_ite_var_z (Ψ := fun w => iprop(⌜w = .unit⌝ ∗ (⟨b_cond, 0⟩ ↦cell .lit (.int 0)))))
    $$ Hbcond_c
  · iintro Hbcond_c; iapply PL.Iris.twp_val; iframe Hbcond_c; ipureintro; rfl
  iintro %w ⟨%hw, Hbcond_c⟩; subst hw
  iapply (twp_seq_assign_var_proj_deref (k := 2)) $$ Hblen_c Hbv_c Ha2
  iintro Hblen_c Hbv_c Ha2
  iapply (twp_seq_assign_var_binop_vv .le (c_res := .lit (.int 0))
    (by simp [PL.Iris.evalBinOp, show ¬((len_xs : Int) ≤ idx) by omega])) $$ Hbcond_c Hblen_c Hbidx_c
  iintro Hbcond_c Hblen_c Hbidx_c
  iapply (twp_seq_ite_var_z (Ψ := fun w => iprop(⌜w = .unit⌝ ∗ (⟨b_cond, 0⟩ ↦cell .lit (.int 0)))))
    $$ Hbcond_c
  · iintro Hbcond_c; iapply PL.Iris.twp_val; iframe Hbcond_c; ipureintro; rfl
  iintro %w' ⟨%hw', Hbcond_c⟩; subst hw'
  iapply (twp_seq_assign_var_proj_deref (k := 0)) $$ Hbbuf_c Hbv_c [Ha0]
  · irevert Ha0; rw [PL.Addr.shift_zero]; iintro $
  iintro Hbbuf_c Hbv_c Ha0
  irevert Ha0; rw [PL.Addr.shift_zero]; iintro Ha0
  iapply (twp_seq_assign_var_ptr_add_vv hnonneg) $$ Hbelem_c Hbbuf_c Hbidx_c
  iintro Hbelem_c Hbbuf_c Hbidx_c
  rw [show (⟨bi, 0⟩ : PL.Addr).shift idx.toNat = ⟨bi, idx.toNat⟩ by simp [PL.Addr.shift]]
  iapply twp_seq_assign_var_deref_var $$ Hret_c Hbelem_c Helem
  iintro Hret_c Hbelem_c Helem
  iapply PL.Iris.twp_val
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]), (b_cond, [.lit (.int 0)]),
     (b_len, [.lit (.int (len_xs : Int))]), (b_buf, [.ptr ⟨bi, 0⟩]),
     (b_elemPtr, [.ptr ⟨bi, idx.toNat⟩])]
    (localBlocks := [b_v, b_idx, b_cond, b_len, b_buf, b_elemPtr])
    (retSz := 1) (v_ret := [.ptr a_elem]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbidx_sz Hbidx_c Hbcond_sz Hbcond_c Hblen_sz Hblen_c Hbbuf_sz Hbbuf_c Hbelem_sz Hbelem_c]
    Hret_sz [Hret_c] (HΦ $$ Ha0 Ha2 Helem)
  · iapply ownBlocks_vec6_intro $$
      Hbv_sz Hbv_c Hbidx_sz Hbidx_c Hbcond_sz Hbcond_c Hblen_sz Hblen_c Hbbuf_sz Hbbuf_c Hbelem_sz Hbelem_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.ptr a_elem)).mpr $$ Hret_c

private theorem twp_vecPush_copy_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_cond b_i b_len b_buf b_srcPtr b_val b_newBuf b_dstPtr : PL.BlockId}
    {bi_src bi_dst : PL.BlockId}
    (hcond : calleeEnv "cond" = some b_cond) (hi : calleeEnv "i" = some b_i)
    (hlen : calleeEnv "len" = some b_len) (hbuf : calleeEnv "buf" = some b_buf)
    (hsrc : calleeEnv "src_ptr" = some b_srcPtr) (hval : calleeEnv "val" = some b_val)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hdst : calleeEnv "dst_ptr" = some b_dstPtr) :
    ∀ (ps_todo : List PL.Addr) (off len_total : Nat), len_total = off + ps_todo.length →
      ∀ (c_cond c_src c_val c_dst : PL.Cell) {Φ : PL.Iris.RtVal → IProp GF},
    ⊢@{IProp GF}
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (off : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗
      (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_src, 0⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src) -∗
      (⟨b_val, 0⟩ ↦cell c_val) -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_dst, 0⟩) -∗
      (⟨b_dstPtr, 0⟩ ↦cell c_dst) -∗
      (⟨bi_src, off⟩ ↦slice vecMutRefCells ps_todo) -∗
      (⟨bi_dst, off⟩ ↦slice List.replicate ps_todo.length .bot) -∗
      (∀ c_src' c_val' c_dst',
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗
        (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_src, 0⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src') -∗
        (⟨b_val, 0⟩ ↦cell c_val') -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_dst, 0⟩) -∗
        (⟨b_dstPtr, 0⟩ ↦cell c_dst') -∗
        (⟨bi_src, off⟩ ↦slice vecMutRefCells ps_todo) -∗
        (⟨bi_dst, off⟩ ↦slice vecMutRefCells ps_todo) -∗ Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv vecPushCopyLoopStmt) @ st ; E [{ Φ }] := by
  intro ps_todo
  induction ps_todo with
  | nil =>
    intro off len_total hlen_eq c_cond c_src c_val c_dst Φ
    have hoff : off = len_total := by simp at hlen_eq; omega
    subst hoff
    iintro Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_sl Hdst_sl HΦ
    dsimp only [vecPushCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen]; dsimp only
    iapply (twp_seq_assign_var_binop_vv .eq (c_res := .lit (.int 1))
      (by simp [PL.Iris.evalBinOp])) $$ Hbcond Hbi Hblen
    iintro Hbcond Hbi Hblen
    iapply (twp_ite_var_nz 1 (by omega)) $$ Hbcond
    iintro Hbcond; iapply PL.Iris.twp_val
    dsimp only
    irevert Hdst_sl; dsimp only [List.length_nil, List.replicate, vecMutRefCells, List.map]; iintro Hdst_sl
    iapply HΦ $$ %c_src %c_val %c_dst Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_sl Hdst_sl
  | cons a_hd ps_tl ih =>
    intro off len_total hlen_eq c_cond c_src c_val c_dst Φ
    iintro Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_sl Hdst_sl HΦ
    irevert Hsrc_sl Hdst_sl
    rw [show vecMutRefCells (a_hd :: ps_tl) = .ptr a_hd :: vecMutRefCells ps_tl from rfl,
      List.length_cons, List.replicate_succ]
    simp only [PL.Iris.pointsToSlice_cons,
      show (({ blockId := bi_src, offset := off } : PL.Addr).shift 1) = ⟨bi_src, off + 1⟩ from rfl,
      show (({ blockId := bi_dst, offset := off } : PL.Addr).shift 1) = ⟨bi_dst, off + 1⟩ from rfl]
    iintro ⟨Hsrc0, Hsrc_rest⟩ ⟨Hdst0, Hdst_rest⟩
    dsimp only [vecPushCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen, hbuf, hsrc, hval, hnbuf, hdst]; dsimp only
    have hne : (off : Int) ≠ (len_total : Int) := by simp only [List.length_cons] at hlen_eq; omega
    iapply (twp_seq_assign_var_binop_vv .eq (c_res := .lit (.int 0))
      (by simp [PL.Iris.evalBinOp, hne])) $$ Hbcond Hbi Hblen
    iintro Hbcond Hbi Hblen
    iapply twp_ite_var_z $$ Hbcond
    iintro Hbcond
    iapply (twp_seq_assign_var_ptr_add_vv (by omega)) $$ Hbsrc Hbbuf Hbi
    iintro Hbsrc Hbbuf Hbi
    rw [show (⟨bi_src, 0⟩ : PL.Addr).shift (off : Int).toNat = ⟨bi_src, off⟩ by simp [PL.Addr.shift]]
    iapply twp_seq_assign_var_deref_var $$ Hbval Hbsrc Hsrc0
    iintro Hbval Hbsrc Hsrc0
    iapply (twp_seq_assign_var_ptr_add_vv (by omega)) $$ Hbdst Hbnbuf Hbi
    iintro Hbdst Hbnbuf Hbi
    rw [show (⟨bi_dst, 0⟩ : PL.Addr).shift (off : Int).toNat = ⟨bi_dst, off⟩ by simp [PL.Addr.shift]]
    iapply twp_seq_store_deref_var_var $$ Hbdst Hbval Hdst0
    iintro Hbdst Hbval Hdst0
    iapply (twp_seq_assign_var_binop_self_vl .add (c_res := .lit (.int ((off + 1 : Nat) : Int)))
      (by simp [PL.Iris.evalBinOp])) $$ Hbi
    iintro Hbi
    iapply PL.Iris.twp_val
    dsimp only
    ihave Hih : WP (PL.Iris.toRuntimeStmt calleeEnv vecPushCopyLoopStmt) @ st ; E [{ Φ }]
        $$ [Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_rest Hdst_rest Hsrc0 Hdst0 HΦ]
    · iapply (ih (off + 1) len_total (by simp only [List.length_cons] at hlen_eq ⊢; omega)
        (.lit (.int 0)) (.ptr ⟨bi_src, off⟩) (.ptr a_hd) (.ptr ⟨bi_dst, off⟩))
        $$ Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_rest Hdst_rest
      iintro %c_src' %c_val' %c_dst' Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_rest Hdst_rest
      iapply HΦ $$ %c_src' %c_val' %c_dst' Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst
        [Hsrc0 Hsrc_rest] [Hdst0 Hdst_rest]
      · iframe Hsrc0 Hsrc_rest
      · iframe Hdst0 Hdst_rest
    irevert Hih; dsimp only [vecPushCopyLoopStmt, PL.Iris.toRuntimeStmt,
      PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen, hbuf, hsrc, hval, hnbuf, hdst]; dsimp only
    iintro Hih; iexact Hih

private theorem twp_vecPush_tail {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_r b_buf b_len b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a a_r : PL.Addr} {c_buf c_elem c_nl c₁ c_slot : PL.Cell} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hr : calleeEnv "r" = some b_r)
    (hbuf : calleeEnv "buf" = some b_buf) (hlen : calleeEnv "len" = some b_len)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (⟨b_buf, 0⟩ ↦cell c_buf) -∗ (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
      (⟨b_elemPtr, 0⟩ ↦cell c_elem) -∗ (⟨b_newLen, 0⟩ ↦cell c_nl) -∗
      (⟨retBlock, 0⟩ ↦cell .bot) -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int (len_xs : Int))]) -∗
      (⟨bi, len_xs⟩ ↦cell c_slot) -∗
      ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
       (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
       (⟨b_elemPtr, 0⟩ ↦cell .ptr ⟨bi, len_xs⟩) -∗
       (⟨b_newLen, 0⟩ ↦cell .lit (.int ((len_xs + 1 : Nat) : Int))) -∗
       (⟨retBlock, 0⟩ ↦cell .lit .unit) -∗
       (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((len_xs + 1 : Nat) : Int))]) -∗
       (⟨bi, len_xs⟩ ↦cell .ptr a_r) -∗
       Φ (.eff .ret)) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv vecPushTailPL) @ st ; E [{ Φ }] := by
  iintro Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_sl Hslot HΦ
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) c₁
    (.lit (.int (len_xs : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushTailPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hr, hbuf, hlen, helem, hnl, hret]; dsimp only
  iapply (twp_seq_assign_var_proj_deref (k := 0)) $$ Hbbuf_c Hbv_c [Ha0]
  · irevert Ha0; rw [PL.Addr.shift_zero]; iintro $
  iintro Hbbuf_c Hbv_c Ha0
  irevert Ha0; rw [PL.Addr.shift_zero]; iintro Ha0
  iapply (twp_seq_assign_var_ptr_add_vv (by omega)) $$ Hbelem_c Hbbuf_c Hblen_c
  iintro Hbelem_c Hbbuf_c Hblen_c
  rw [show (⟨bi, 0⟩ : PL.Addr).shift (len_xs : Int).toNat = ⟨bi, len_xs⟩ by simp [PL.Addr.shift]]
  iapply twp_seq_store_deref_var_var $$ Hbelem_c Hbr_c Hslot
  iintro Hbelem_c Hbr_c Hslot
  iapply (twp_seq_assign_var_binop_vl .add (c_res := .lit (.int ((len_xs + 1 : Nat) : Int)))
    (by simp [PL.Iris.evalBinOp])) $$ Hbnl_c Hblen_c
  iintro Hbnl_c Hblen_c
  iapply (twp_seq_store_deref_proj_var (k := 2)) $$ Hbv_c Hbnl_c Ha2
  iintro Hbv_c Hbnl_c Ha2
  iapply twp_seq_assign_var_lit $$ Hret_c
  iintro Hret_c; iapply PL.Iris.twp_val
  ihave Ha_back : a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((len_xs + 1 : Nat) : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply HΦ $$ Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot

theorem wp_vecMutRefPush_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_r b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock : PL.BlockId}
    {a a_r : PL.Addr} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hr : calleeEnv "r" = some b_r)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_r, [.ptr a_r]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) -∗
      (∀ bi_new, (bi_new ↦sz 1) -∗ (⟨bi_new, 0⟩ ↦cell .ptr a_r) -∗
        (a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int 1), .lit (.int 1)]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecMutRefPushPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hbr_sz, Hbr_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hblen_sz, Hblen_sl, Hbcond_sz, Hbcond_sl, HbnC_sz, HbnC_sl, Hbnbuf_sz, Hbnbuf_sl,
     Hbi_sz, Hbi_sl, Hbsrc_sz, Hbsrc_sl, Hbdst_sz, Hbdst_sl, Hbval_sz, Hbval_sl,
     Hbelem_sz, Hbelem_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mp $$ Hbr_sl with Hbr_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newCap, 0⟩ (.own 1) .bot).mp $$ HbnC_sl with HbnC_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newBuf, 0⟩ (.own 1) .bot).mp $$ Hbnbuf_sl with Hbnbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_i, 0⟩ (.own 1) .bot).mp $$ Hbi_sl with Hbi_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_srcPtr, 0⟩ (.own 1) .bot).mp $$ Hbsrc_sl with Hbsrc_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_dstPtr, 0⟩ (.own 1) .bot).mp $$ Hbdst_sl with Hbdst_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_val, 0⟩ (.own 1) .bot).mp $$ Hbval_sl with Hbval_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_elemPtr, 0⟩ (.own 1) .bot).mp $$ Hbelem_sl with Hbelem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.lit (.int 0)) (.lit (.int 0)) (.lit (.int 0))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecMutRefPushPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond, hnbuf]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap
      [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
      retBlock 1).fillItem _ = PL.Iris.Expr.callWrap
      [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
      retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap
    [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
    retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_proj_deref (k := 0)) $$ Hbbuf_c Hbv_c [Ha0]
  · irevert Ha0; rw [PL.Addr.shift_zero]; iintro $
  iintro Hbbuf_c Hbv_c Ha0; irevert Ha0; rw [PL.Addr.shift_zero]; iintro Ha0
  iapply (twp_seq_assign_var_proj_deref (k := 1)) $$ Hbcap_c Hbv_c Ha1
  iintro Hbcap_c Hbv_c Ha1
  iapply (twp_seq_assign_var_proj_deref (k := 2)) $$ Hblen_c Hbv_c Ha2
  iintro Hblen_c Hbv_c Ha2
  iapply (twp_seq_assign_var_binop_vv .eq (c_res := .lit (.int 1)) (by simp [PL.Iris.evalBinOp]))
    $$ Hbcond_c Hblen_c Hbcap_c
  iintro Hbcond_c Hblen_c Hbcap_c
  iapply (twp_seq_ite_var_nz 1 (by omega)
    (Ψ := fun w => ∃ bi_new : PL.BlockId, iprop(⌜w = .unit⌝ ∗
      (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) ∗ (⟨b_cap, 0⟩ ↦cell .lit (.int 0)) ∗
      (bi_new ↦sz 1) ∗ (⟨bi_new, 0⟩ ↦cell .bot) ∗
      (⟨b_v, 0⟩ ↦cell .ptr a) ∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) ∗
      (a ↦cell .ptr ⟨bi_new, 0⟩) ∗ (a.shift 1 ↦cell .lit (.int 1)))))
    $$ Hbcond_c [Hbv_c Hbnbuf_c Hbcap_c Ha0 Ha1]
  · iintro Hbcond_c
    iapply twp_ite_var_z $$ Hbcap_c
    iintro Hbcap_c
    iapply (twp_seq_allocDyn_lit (by omega)) $$ Hbnbuf_c
    iintro %bi_new Hbi_new_sz Hbi_new_sl Hbnbuf_c
    rw [show ((1 : Int).toNat) = 1 from rfl, List.replicate_succ, List.replicate_zero]
    icases (PL.Iris.pointsToSlice_singleton ⟨bi_new, 0⟩ (.own 1) .bot).mp $$ Hbi_new_sl with Hslot
    iapply (twp_seq_store_deref_proj_var (k := 0)) $$ Hbv_c Hbnbuf_c [Ha0]
    · irevert Ha0; rw [PL.Addr.shift_zero]; iintro $
    iintro Hbv_c Hbnbuf_c Ha0; irevert Ha0; rw [PL.Addr.shift_zero]; iintro Ha0
    iapply (twp_store_deref_proj_lit (k := 1)) $$ Hbv_c Ha1
    iintro Hbv_c Ha1
    iexists bi_new; iframe Hbcond_c Hbcap_c Hbi_new_sz Hslot Hbv_c Hbnbuf_c Ha0 Ha1; ipureintro; rfl
  iintro %w ⟨%bi_new, %hw, Hbcond_c, Hbcap_c, Hbi_new_sz, Hslot, Hbv_c, Hbnbuf_c, Ha0, Ha1⟩; subst hw
  ihave Ha_mid : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int 1), .lit (.int ((0 : Nat) : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := 0) hv hr hbuf hlen helem hnl hret)
    $$ Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_mid Hslot
  iintro Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_r, [.ptr a_r]), (b_buf, [.ptr ⟨bi_new, 0⟩]), (b_cap, [.lit (.int 0)]),
     (b_len, [.lit (.int 0)]), (b_cond, [.lit (.int 1)]), (b_newCap, [.bot]), (b_newBuf, [.ptr ⟨bi_new, 0⟩]),
     (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
     (b_elemPtr, [.ptr ⟨bi_new, 0⟩]), (b_newLen, [.lit (.int 1)])]
    (localBlocks := [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbr_sz Hbr_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
     HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
     Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ %bi_new Hbi_new_sz Hslot Ha_back)
  · irevert Hblen_c Hbnl_c
    rw [show ((0 : Nat) : Int) = 0 from rfl, show ((0 + 1 : Nat) : Int) = 1 from rfl]
    iintro Hblen_c Hbnl_c
    iapply ownBlocks_vecPush14_intro $$
      Hbv_sz Hbv_c Hbr_sz Hbr_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
      HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
      Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

theorem wp_vecMutRefPush_pl_body_spare {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_r b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a a_r : PL.Addr} {cap len_xs : Nat} {c_slot : PL.Cell} (hlt : len_xs < cap)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hr : calleeEnv "r" = some b_r)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_r, [.ptr a_r]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (len_xs : Int))]) -∗
      (⟨bi, len_xs⟩ ↦cell c_slot) -∗
      ((⟨bi, len_xs⟩ ↦cell .ptr a_r) -∗
        (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int ((len_xs + 1 : Nat) : Int))]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecMutRefPushPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hbr_sz, Hbr_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hblen_sz, Hblen_sl, Hbcond_sz, Hbcond_sl, HbnC_sz, HbnC_sl, Hbnbuf_sz, Hbnbuf_sl,
     Hbi_sz, Hbi_sl, Hbsrc_sz, Hbsrc_sl, Hbdst_sz, Hbdst_sl, Hbval_sz, Hbval_sl,
     Hbelem_sz, Hbelem_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl Hslot HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mp $$ Hbr_sl with Hbr_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newCap, 0⟩ (.own 1) .bot).mp $$ HbnC_sl with HbnC_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newBuf, 0⟩ (.own 1) .bot).mp $$ Hbnbuf_sl with Hbnbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_i, 0⟩ (.own 1) .bot).mp $$ Hbi_sl with Hbi_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_srcPtr, 0⟩ (.own 1) .bot).mp $$ Hbsrc_sl with Hbsrc_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_dstPtr, 0⟩ (.own 1) .bot).mp $$ Hbdst_sl with Hbdst_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_val, 0⟩ (.own 1) .bot).mp $$ Hbval_sl with Hbval_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_elemPtr, 0⟩ (.own 1) .bot).mp $$ Hbelem_sl with Hbelem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (len_xs : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecMutRefPushPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap
      [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
      retBlock 1).fillItem _ = PL.Iris.Expr.callWrap
      [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
      retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap
    [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
    retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_proj_deref (k := 0)) $$ Hbbuf_c Hbv_c [Ha0]
  · irevert Ha0; rw [PL.Addr.shift_zero]; iintro $
  iintro Hbbuf_c Hbv_c Ha0; irevert Ha0; rw [PL.Addr.shift_zero]; iintro Ha0
  iapply (twp_seq_assign_var_proj_deref (k := 1)) $$ Hbcap_c Hbv_c Ha1
  iintro Hbcap_c Hbv_c Ha1
  iapply (twp_seq_assign_var_proj_deref (k := 2)) $$ Hblen_c Hbv_c Ha2
  iintro Hblen_c Hbv_c Ha2
  iapply (twp_seq_assign_var_binop_vv .eq (c_res := .lit (.int 0))
    (by simp [PL.Iris.evalBinOp, show (len_xs : Int) ≠ (cap : Int) by omega]))
    $$ Hbcond_c Hblen_c Hbcap_c
  iintro Hbcond_c Hblen_c Hbcap_c
  iapply (twp_seq_ite_var_z (Ψ := fun w => iprop(⌜w = .unit⌝ ∗ (⟨b_cond, 0⟩ ↦cell .lit (.int 0)))))
    $$ Hbcond_c
  · iintro Hbcond_c; iapply PL.Iris.twp_val; iframe Hbcond_c; ipureintro; rfl
  iintro %w ⟨%hw, Hbcond_c⟩; subst hw
  ihave Ha_mid : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (len_xs : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := len_xs) hv hr hbuf hlen helem hnl hret)
    $$ Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_mid Hslot
  iintro Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_r, [.ptr a_r]), (b_buf, [.ptr ⟨bi, 0⟩]), (b_cap, [.lit (.int (cap : Int))]),
     (b_len, [.lit (.int (len_xs : Int))]), (b_cond, [.lit (.int 0)]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
     (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
     (b_elemPtr, [.ptr ⟨bi, len_xs⟩]), (b_newLen, [.lit (.int ((len_xs + 1 : Nat) : Int))])]
    (localBlocks := [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbr_sz Hbr_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
     HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
     Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ Hslot Ha_back)
  · iapply ownBlocks_vecPush14_intro $$
      Hbv_sz Hbv_c Hbr_sz Hbr_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
      HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
      Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

private theorem twp_vecPush_grow_branch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val bi : PL.BlockId}
    {a : PL.Addr} {cap : Nat} {ptrs_r : List PL.Addr} (hcap_pos : 1 ≤ cap) (hlen_cap : ptrs_r.length = cap)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hbuf : calleeEnv "buf" = some b_buf)
    (hcap : calleeEnv "cap" = some b_cap) (hlen : calleeEnv "len" = some b_len)
    (hcond : calleeEnv "cond" = some b_cond) (hnC : calleeEnv "new_cap" = some b_newCap)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hi : calleeEnv "i" = some b_i)
    (hsrc : calleeEnv "src_ptr" = some b_srcPtr) (hdst : calleeEnv "dst_ptr" = some b_dstPtr)
    (hval : calleeEnv "val" = some b_val) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
      (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (ptrs_r.length : Int))) -∗
      (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_newCap, 0⟩ ↦cell .bot) -∗
      (⟨b_newBuf, 0⟩ ↦cell .bot) -∗ (⟨b_i, 0⟩ ↦cell .bot) -∗
      (⟨b_srcPtr, 0⟩ ↦cell .bot) -∗ (⟨b_dstPtr, 0⟩ ↦cell .bot) -∗ (⟨b_val, 0⟩ ↦cell .bot) -∗
      (a ↦cell .ptr ⟨bi, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int (cap : Int))) -∗
      (bi ↦sz cap) -∗ (⟨bi, 0⟩ ↦slice vecMutRefCells ptrs_r) -∗
      (∀ bi_new c_src' c_val' c_dst',
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
        (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (ptrs_r.length : Int))) -∗
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
        (⟨b_newCap, 0⟩ ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_i, 0⟩ ↦cell .lit (.int (ptrs_r.length : Int))) -∗
        (⟨b_srcPtr, 0⟩ ↦cell c_src') -∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst') -∗
        (⟨b_val, 0⟩ ↦cell c_val') -∗
        (a ↦cell .ptr ⟨bi_new, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (bi_new ↦sz (2 * cap)) -∗ (⟨bi_new, 0⟩ ↦slice vecMutRefCells ptrs_r) -∗
        (⟨bi_new, ptrs_r.length⟩ ↦cell .bot) -∗
        (⟨bi_new, ptrs_r.length + 1⟩ ↦slice List.replicate (2 * cap - (ptrs_r.length + 1)) .bot) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv vecPushGrowBranchPL) @ st ; E [{ Φ }] := by
  iintro Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c Ha0 Ha1 Hbi_sz Hbi_sl HΦ
  dsimp only [vecPushGrowBranchPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hnC, hnbuf, hi]; dsimp only
  iapply (twp_seq_assign_var_binop_vl .mul (c_res := .lit (.int ((2 * cap : Nat) : Int)))
    (by simp [PL.Iris.evalBinOp]; omega)) $$ HbnC_c Hbcap_c
  iintro HbnC_c Hbcap_c
  iapply (twp_seq_allocDyn_var (by omega)) $$ Hbnbuf_c HbnC_c
  iintro %bi_new Hbi_new_sz Hbi_new_sl Hbnbuf_c HbnC_c
  rw [show (((2 * cap : Nat) : Int)).toNat = 2 * cap from Int.toNat_natCast _]
  have hrep_app : ∀ m n : Nat,
      List.replicate (m + n) PL.Cell.bot = List.replicate m .bot ++ List.replicate n .bot := by
    intro m n; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]
  have hrep_eq : List.replicate (2 * cap) PL.Cell.bot =
      List.replicate ptrs_r.length .bot ++ (.bot :: List.replicate (2 * cap - (ptrs_r.length + 1)) .bot) :=
    calc List.replicate (2 * cap) PL.Cell.bot
        = List.replicate (ptrs_r.length + (1 + (2 * cap - (ptrs_r.length + 1)))) .bot := by
            congr 1; omega
      _ = List.replicate ptrs_r.length .bot ++ (.bot :: List.replicate (2 * cap - (ptrs_r.length + 1)) .bot) := by
            rw [hrep_app, hrep_app, List.replicate_one, List.singleton_append]
  irevert Hbi_new_sl; rw [hrep_eq]; iintro Hbi_new_sl
  icases (PL.Iris.pointsToSlice_append ⟨bi_new, 0⟩ (.own 1)
    (List.replicate ptrs_r.length .bot) (.bot :: List.replicate (2 * cap - (ptrs_r.length + 1)) .bot)).mp $$ Hbi_new_sl
    with ⟨Hnew_pre, Hnew_rest⟩
  irevert Hnew_rest
  simp only [List.length_replicate, PL.Addr.shift, Nat.zero_add, PL.Iris.pointsToSlice_cons]
  iintro ⟨Hnew_slot, Hnew_spare⟩
  iapply twp_seq_assign_var_lit $$ Hbi_c
  iintro Hbi_c
  iapply PL.Iris.twp_seq
  iapply (twp_vecPush_copy_loop hcond hi hlen hbuf hsrc hval hnbuf hdst
      ptrs_r 0 ptrs_r.length (by simp) (.lit (.int 1)) .bot .bot .bot)
    $$ Hbcond_c [Hbi_c] Hblen_c Hbbuf_c Hbsrc_c Hbval_c Hbnbuf_c Hbdst_c Hbi_sl Hnew_pre
  · iexact Hbi_c
  iintro %c_src' %c_val' %c_dst' Hbcond_c Hbi_c Hblen_c Hbbuf_c Hbsrc_c Hbval_c Hbnbuf_c Hbdst_c Hbi_sl Hnew_pre
  iapply (twp_seq_free_var (by simp [vecMutRefCells, hlen_cap])) $$ Hbbuf_c Hbi_sz Hbi_sl
  iintro Hbbuf_c
  iapply (twp_seq_store_deref_proj_var (k := 0)) $$ Hbv_c Hbnbuf_c [Ha0]
  · irevert Ha0; rw [PL.Addr.shift_zero]; iintro $
  iintro Hbv_c Hbnbuf_c Ha0; irevert Ha0; rw [PL.Addr.shift_zero]; iintro Ha0
  irevert Ha1
  rw [show (⟨a.blockId, a.offset + 1⟩ : PL.Addr) = a.shift 1 from rfl]
  iintro Ha1
  iapply (twp_store_deref_proj_var (k := 1)) $$ Hbv_c HbnC_c Ha1
  iintro Hbv_c HbnC_c Ha1
  iapply HΦ $$ %bi_new %c_src' %c_val' %c_dst'
    Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c
    Ha0 Ha1 Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare

theorem wp_vecMutRefPush_pl_body_grow {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_r b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a a_r : PL.Addr} {cap : Nat} {ptrs_r : List PL.Addr} (hcap_pos : 1 ≤ cap) (hlen_cap : ptrs_r.length = cap)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hr : calleeEnv "r" = some b_r)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnC : calleeEnv "new_cap" = some b_newCap) (hnbuf : calleeEnv "new_buf" = some b_newBuf)
    (hi : calleeEnv "i" = some b_i) (hsrc : calleeEnv "src_ptr" = some b_srcPtr)
    (hdst : calleeEnv "dst_ptr" = some b_dstPtr) (hval : calleeEnv "val" = some b_val)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_r, [.ptr a_r]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (ptrs_r.length : Int))]) -∗
      (bi ↦sz cap) -∗ (⟨bi, 0⟩ ↦slice vecMutRefCells ptrs_r) -∗
      (∀ bi_new, (bi_new ↦sz (2 * cap)) -∗ (⟨bi_new, 0⟩ ↦slice vecMutRefCells ptrs_r) -∗
        (⟨bi_new, ptrs_r.length⟩ ↦cell .ptr a_r) -∗
        (⟨bi_new, ptrs_r.length + 1⟩ ↦slice List.replicate (2 * cap - (ptrs_r.length + 1)) .bot) -∗
        (a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int ((2 * cap : Nat) : Int)), .lit (.int ((ptrs_r.length + 1 : Nat) : Int))]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecMutRefPushPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hbr_sz, Hbr_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hblen_sz, Hblen_sl, Hbcond_sz, Hbcond_sl, HbnC_sz, HbnC_sl, Hbnbuf_sz, Hbnbuf_sl,
     Hbi_sz, Hbi_sl, Hbsrc_sz, Hbsrc_sl, Hbdst_sz, Hbdst_sl, Hbval_sz, Hbval_sl,
     Hbelem_sz, Hbelem_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl Hbi_sz_old Hbi_sl_old HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mp $$ Hbr_sl with Hbr_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newCap, 0⟩ (.own 1) .bot).mp $$ HbnC_sl with HbnC_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newBuf, 0⟩ (.own 1) .bot).mp $$ Hbnbuf_sl with Hbnbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_i, 0⟩ (.own 1) .bot).mp $$ Hbi_sl with Hbi_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_srcPtr, 0⟩ (.own 1) .bot).mp $$ Hbsrc_sl with Hbsrc_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_dstPtr, 0⟩ (.own 1) .bot).mp $$ Hbdst_sl with Hbdst_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_val, 0⟩ (.own 1) .bot).mp $$ Hbval_sl with Hbval_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_elemPtr, 0⟩ (.own 1) .bot).mp $$ Hbelem_sl with Hbelem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (ptrs_r.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecMutRefPushPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond]; dsimp only
  rw [← show (PL.Iris.EctxItem.callWrap
      [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
      retBlock 1).fillItem _ = PL.Iris.Expr.callWrap
      [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
      retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap
    [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
    retBlock 1))
  iapply _root_.Iris.twp.to_wp
  iapply (twp_seq_assign_var_proj_deref (k := 0)) $$ Hbbuf_c Hbv_c [Ha0]
  · irevert Ha0; rw [PL.Addr.shift_zero]; iintro $
  iintro Hbbuf_c Hbv_c Ha0; irevert Ha0; rw [PL.Addr.shift_zero]; iintro Ha0
  iapply (twp_seq_assign_var_proj_deref (k := 1)) $$ Hbcap_c Hbv_c Ha1
  iintro Hbcap_c Hbv_c Ha1
  iapply (twp_seq_assign_var_proj_deref (k := 2)) $$ Hblen_c Hbv_c Ha2
  iintro Hblen_c Hbv_c Ha2
  iapply (twp_seq_assign_var_binop_vv .eq (c_res := .lit (.int 1)) (by simp [PL.Iris.evalBinOp, hlen_cap]))
    $$ Hbcond_c Hblen_c Hbcap_c
  iintro Hbcond_c Hblen_c Hbcap_c
  iapply (twp_seq_ite_var_nz 1 (by omega)
    (Ψ := fun w => ∃ bi_new c_src' c_val' c_dst', iprop(⌜w = .unit⌝ ∗
      (⟨b_v, 0⟩ ↦cell .ptr a) ∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) ∗
      (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) ∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (ptrs_r.length : Int))) ∗
      (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) ∗
      (⟨b_newCap, 0⟩ ↦cell .lit (.int ((2 * cap : Nat) : Int))) ∗
      (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) ∗
      (⟨b_i, 0⟩ ↦cell .lit (.int (ptrs_r.length : Int))) ∗
      (⟨b_srcPtr, 0⟩ ↦cell c_src') ∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst') ∗ (⟨b_val, 0⟩ ↦cell c_val') ∗
      (a ↦cell .ptr ⟨bi_new, 0⟩) ∗ (a.shift 1 ↦cell .lit (.int ((2 * cap : Nat) : Int))) ∗
      (bi_new ↦sz (2 * cap)) ∗ (⟨bi_new, 0⟩ ↦slice vecMutRefCells ptrs_r) ∗
      (⟨bi_new, ptrs_r.length⟩ ↦cell .bot) ∗
      (⟨bi_new, ptrs_r.length + 1⟩ ↦slice List.replicate (2 * cap - (ptrs_r.length + 1)) .bot))))
    $$ Hbcond_c [Hbv_c Hbbuf_c Hbcap_c Hblen_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c Ha0 Ha1 Hbi_sz_old Hbi_sl_old]
  · iintro Hbcond_c
    iapply (twp_ite_var_nz (cap : Int) (Int.ofNat_ne_zero.mpr (by omega))) $$ Hbcap_c
    iintro Hbcap_c
    iapply (twp_vecPush_grow_branch hcap_pos hlen_cap hv hbuf hcap hlen hcond hnC hnbuf hi hsrc hdst hval)
      $$ Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c Ha0 Ha1 Hbi_sz_old Hbi_sl_old
    iintro %bi_new %c_src' %c_val' %c_dst'
      Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c
      Ha0 Ha1 Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare
    iexists bi_new, c_src', c_val', c_dst'
    iframe Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c
      Ha0 Ha1 Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare
    ipureintro; rfl
  iintro %w ⟨%bi_new, %c_src', %c_val', %c_dst', %hw,
    Hbv_c, Hbbuf_c, Hbcap_c, Hblen_c, Hbcond_c, HbnC_c, Hbnbuf_c, Hbi_c, Hbsrc_c, Hbdst_c, Hbval_c,
    Ha0, Ha1, Hbi_new_sz, Hnew_pre, Hnew_slot, Hnew_spare⟩; subst hw
  ihave Ha_mid : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int ((2 * cap : Nat) : Int)), .lit (.int (ptrs_r.length : Int))]
      $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := ptrs_r.length) hv hr hbuf hlen helem hnl hret)
    $$ Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_mid Hnew_slot
  iintro Hbv_c Hbr_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hnew_slot
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_r, [.ptr a_r]), (b_buf, [.ptr ⟨bi_new, 0⟩]), (b_cap, [.lit (.int (cap : Int))]),
     (b_len, [.lit (.int (ptrs_r.length : Int))]), (b_cond, [.lit (.int 1)]),
     (b_newCap, [.lit (.int ((2 * cap : Nat) : Int))]), (b_newBuf, [.ptr ⟨bi_new, 0⟩]),
     (b_i, [.lit (.int (ptrs_r.length : Int))]), (b_srcPtr, [c_src']), (b_dstPtr, [c_dst']), (b_val, [c_val']),
     (b_elemPtr, [.ptr ⟨bi_new, ptrs_r.length⟩]), (b_newLen, [.lit (.int ((ptrs_r.length + 1 : Nat) : Int))])]
    (localBlocks := [b_v, b_r, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbr_sz Hbr_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
     HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
     Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ %bi_new Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare Ha_back)
  · iapply ownBlocks_vecPush14_intro $$
      Hbv_sz Hbv_c Hbr_sz Hbr_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
      HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
      Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

end PLBodies

/-! ## 4. Stage 1b Nested Soundness Proofs (`funSpecPreNested` → `funSpecPostNested`) -/

section Stage1bSoundness

def HasVecMutRefAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ ρ, LLBC.Iris.evalAdtSpecSem adtEnv (vecMutRefSpec ρ) = vecMutRefSemAdtEntry ρ

theorem hasVecMutRefAdtEnv_vecMutRefAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF] :
    HasVecMutRefAdtEnv (vecMutRefAdtEnv (hlc := hlc) (GF := GF)) :=
  fun ρ => evalAdtSpecSem_vecMutRef ρ

private theorem eqUpToRegions_vecMutRef_inv {s : LLBC.AdtSpec} {r : LLBC.RegionVar}
    (heq : LLBC.AdtSpec.EqUpToRegions s (vecMutRefSpec r)) :
    ∃ ρ, s = vecMutRefSpec ρ := by
  cases heq
  cases ‹TyList.EqUpToRegions _ _›
  cases ‹List RegionVar› with
  | nil => simp at *
  | cons ρ rs' =>
    cases rs' with
    | nil => exact ⟨ρ, rfl⟩
    | cons _ _ => simp at *

private theorem tyMatchesLLBC_vecMutRef_inv {r : LLBC.RegionVar} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC (.adt (vecMutRefSpec r)) v hv) :
    ∃ (ρ : RegionVar) (xs : List Int) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (vecMutRefSpec ρ) (LLBC.toModelVal (.list .int) xs) ownAux vs ∧
      hv = .adt "VecMutRef" (LLBC.toModelVal (.list .int) xs) ∧
      vs.length = 3 := by
  cases htm with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows, vecMutRefSpec] at hnb; cases hnb.1
  | adt _ heq hmv hlen =>
    obtain ⟨ρ, rfl⟩ := eqUpToRegions_vecMutRef_inv heq
    obtain ⟨xs, rfl⟩ := LLBC.exists_of_modelValHasTy hmv
    exact ⟨ρ, xs, _, _, rfl, rfl, hlen⟩

private theorem symTyMatchesOwn_vecMutRef_inv {r : LLBC.RegionVar} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn (.adt (vecMutRefSpec r)) v hv) :
    ∃ (ρ : RegionVar) (xs : List Int) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (vecMutRefSpec ρ) (LLBC.toModelVal (.list .int) xs) ownAux vs ∧
      hv = .adt "VecMutRef" (LLBC.toModelVal (.list .int) xs) ∧
      vs.length = 3 := by
  cases h with
  | adt heq hmv hlen _ =>
    obtain ⟨ρ, rfl⟩ := eqUpToRegions_vecMutRef_inv heq
    obtain ⟨xs, rfl⟩ := LLBC.exists_of_modelValHasTy hmv
    exact ⟨ρ, xs, _, _, rfl, rfl, hlen⟩

private theorem tyMatchesLLBC_refMut_vecMutRef_inv {r1 r0 : RegionVar} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC (.refMut r1 (.adt (vecMutRefSpec r0))) v hv) :
    ∃ (ℓ : LLBC.Loan) (ρ : RegionVar) (xs : List Int) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .borrowMut ℓ (.adt (vecMutRefSpec ρ) (LLBC.toModelVal (.list .int) xs) ownAux vs) ∧
      hv = .adt "VecMutRef" (LLBC.toModelVal (.list .int) xs) ∧
      vs.length = 3 := by
  cases htm with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, vecMutRefSpec] at hnb; cases hnb.1
  | mutProj _ _ hsym =>
    obtain ⟨ρ, xs, ownAux, vs, hveq, hhveq, hlen⟩ := symTyMatchesOwn_vecMutRef_inv hsym
    exact ⟨_, ρ, xs, ownAux, vs, congrArg (LLBC.Val.borrowMut _) hveq, hhveq, hlen⟩

private theorem tyMatchesLLBC_int_inv {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC .int v hv) :
    ∃ n : Int, v = .lit (.int n) ∧ hv = .lit (.int n) := by
  cases htm with
  | plain _ hp => cases hp with | int n => exact ⟨n, rfl, rfl⟩

private theorem tyMatchesLLBC_refMut_int_inv {r : RegionVar} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC (.refMut r .int) v hv) :
    ∃ (ℓ : LLBC.Loan) (n : Int), v = .borrowMut ℓ (.lit (.int n)) ∧ hv = .lit (.int n) := by
  cases htm with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» _ hp => cases hp with | int n => exact ⟨_, n, rfl, rfl⟩
  | mutProj hnb _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem symTyMatchesOwn_refMut_int_inv {r : RegionVar} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn (.refMut r .int) v hv) :
    ∃ (ℓ : LLBC.Loan) (v_in : LLBC.Val) (n : Int),
      v = .borrowMut ℓ v_in ∧ v_in.hasOuterLoan = Bool.false ∧
      hv = .lit (.int n) ∧ OwnPlainValTy .int v_in (.lit (.int n)) := by
  cases h with
  | refMut _ houter _ _ ht hp =>
    cases ht with | litInt n => exact ⟨_, _, n, rfl, houter, rfl, hp rfl⟩

private theorem ownVal_borrowMut_elim' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (v : LLBC.Val) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ v) vs ⊢
      ∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝ ∗ (ℓ ↦mut[γt] v) := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro ⟨⟨%a, #Haddr, %hvs⟩, ⟨%a', #Haddr', Hcells⟩⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  iexists a; iframe Haddr; isplitl []; · ipureintro; exact hvs
  unfold LLBC.Iris.mutLoanTok
  iexists a; iframe Haddr' Hcells

private theorem ownVal_borrowMut_intro' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a : PL.Addr) (v : LLBC.Val) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ LLBC.Iris.ownValCells (GF := GF) γt a v -∗
      LLBC.Iris.ownVal γt (.borrowMut ℓ v) [.ptr a] := by
  iintro #Haddr Hcells
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  isplitl []
  · iexists a; iframe Haddr; ipureintro; rfl
  · iexists a; iframe Haddr Hcells

private theorem ownVal_vecMutRef_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (γt : LLBC.ThreadId) (ρ : RegionVar) (xs : List Int) (ownAux : LLBC.ModelVal) (vs vs_pl : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.adt (vecMutRefSpec ρ) (LLBC.toModelVal (.list .int) xs) ownAux vs) vs_pl ⊢
      ∃ (γ_slots : _root_.Iris.GName) (ptrs_buf : List PL.BlockId)
        (ptrs_r : List PL.Addr) (m : NatMapF PL.Addr),
        ⌜vs_pl = vs ∧ ownAux = mkVecMutRefOwnAux γ_slots ptrs_buf ∧
          ptrs_r.length = xs.length ∧ vecStackProp ptrs_r ptrs_buf ∧ MapMatchesPtrs m ptrs_r ∧
          vs = [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]⌝ ∗
        (γ_slots ↪●MAP m) ∗ vecMutRefHeap 1 ptrs_r ptrs_buf ∗ slotCellsOwn ptrs_r xs := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  rw [hadt ρ]
  iintro ⟨⟨%hvs, %_⟩, %_, Hown⟩
  cases ownAux with
  | prod s1 auxBuf =>
    cases s1 with
    | nat γ_slots =>
      cases hbuf : LLBC.ofModelVal (.list .nat) auxBuf with
      | none =>
        irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal, hbuf]
        iintro Hbad; iexfalso; iexact Hbad
      | some ptrs_buf =>
        irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal, hbuf]
        iintro ⟨%ptrs_r, %m, ⟨%hlen, %hstack, %hmap, %hvs'⟩, Hmap, Hheap, Hcells⟩
        iexists γ_slots, ptrs_buf, ptrs_r, m
        have hbuf_eq : auxBuf = LLBC.toModelVal (.list .nat) ptrs_buf :=
          (LLBC.ofModelVal_eq_some_iff.mp hbuf).symm
        isplitl []
        · ipureintro; exact ⟨hvs, by rw [hbuf_eq]; rfl, hlen, hstack, hmap, hvs'⟩
        · iframe Hmap Hheap Hcells
    | _ =>
      irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal]
      iintro Hbad; iexfalso; iexact Hbad
  | _ =>
    irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal]
    iintro Hbad; iexfalso; iexact Hbad

private theorem ownVal_vecMutRef_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (γt : LLBC.ThreadId) (ρ : RegionVar) (xs : List Int)
    (γ_slots : _root_.Iris.GName) (ptrs_buf : List PL.BlockId)
    (ptrs_r : List PL.Addr) (m : NatMapF PL.Addr)
    (hlen : ptrs_r.length = xs.length) (hstack : vecStackProp ptrs_r ptrs_buf) (hmap : MapMatchesPtrs m ptrs_r) :
    ⊢@{IProp GF} (γ_slots ↪●MAP m) -∗ vecMutRefHeap 1 ptrs_r ptrs_buf -∗ slotCellsOwn ptrs_r xs -∗
      LLBC.Iris.ownVal γt (.adt (vecMutRefSpec ρ) (LLBC.toModelVal (.list .int) xs)
          (mkVecMutRefOwnAux γ_slots ptrs_buf)
          [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))])
        [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))] := by
  iintro Hmap Hheap Hcells
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  rw [hadt ρ]
  isplitl []; · ipureintro; refine ⟨rfl, by simp [vecMutRefSpec]⟩
  isplitl []; · ipureintro; simp [vecMutRefSpec]
  simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, mkVecMutRefOwnAux, LLBC.ofModelVal_toModelVal]
  iexists ptrs_r, m
  isplitl []; · ipureintro; exact ⟨hlen, hstack, hmap, trivial⟩
  iframe Hmap Hheap Hcells

private theorem mutLoanTok_vecMutRef_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a_v : PL.Addr) (ρ : RegionVar) (xs : List Int)
    (ownAux : LLBC.ModelVal) (vs : PL.PLVal) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_v) -∗
      (ℓ ↦mut[γt] .adt (vecMutRefSpec ρ) (LLBC.toModelVal (.list .int) xs) ownAux vs) -∗
      ∃ (γ_slots : _root_.Iris.GName) (ptrs_buf : List PL.BlockId)
        (ptrs_r : List PL.Addr) (m : NatMapF PL.Addr),
        ⌜ownAux = mkVecMutRefOwnAux γ_slots ptrs_buf ∧
          ptrs_r.length = xs.length ∧ vecStackProp ptrs_r ptrs_buf ∧ MapMatchesPtrs m ptrs_r ∧
          vs = [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]⌝ ∗
        (a_v ↦slice vs) ∗ (γ_slots ↪●MAP m) ∗ vecMutRefHeap 1 ptrs_r ptrs_buf ∗ slotCellsOwn ptrs_r xs := by
  iintro #Haddr Hmut
  unfold LLBC.Iris.mutLoanTok LLBC.Iris.ownValCells
  irevert Hmut; rw [hadt ρ]; iintro Hmut
  icases Hmut with ⟨%a', #Haddr', %hlen_vs, Hsl, Hown⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  cases ownAux with
  | prod s1 auxBuf =>
    cases s1 with
    | nat γ_slots =>
      cases hbuf : LLBC.ofModelVal (.list .nat) auxBuf with
      | none =>
        irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal, hbuf]
        iintro Hbad; iexfalso; iexact Hbad
      | some ptrs_buf =>
        irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal, hbuf]
        iintro ⟨%ptrs_r, %m, ⟨%hlen, %hstack, %hmap, %hvs'⟩, Hmap, Hheap, Hcells⟩
        iexists γ_slots, ptrs_buf, ptrs_r, m
        have hbuf_eq : auxBuf = LLBC.toModelVal (.list .nat) ptrs_buf :=
          (LLBC.ofModelVal_eq_some_iff.mp hbuf).symm
        isplitl []
        · ipureintro; exact ⟨by rw [hbuf_eq]; rfl, hlen, hstack, hmap, hvs'⟩
        · iframe Hsl Hmap Hheap Hcells
    | _ =>
      irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal]
      iintro Hbad; iexfalso; iexact Hbad
  | _ =>
    irevert Hown; simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, LLBC.ofModelVal_toModelVal]
    iintro Hbad; iexfalso; iexact Hbad

private theorem mutLoanTok_vecMutRef_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a_v : PL.Addr) (ρ : RegionVar) (xs : List Int)
    (γ_slots : _root_.Iris.GName) (ptrs_buf : List PL.BlockId)
    (ptrs_r : List PL.Addr) (m : NatMapF PL.Addr)
    (hlen : ptrs_r.length = xs.length) (hstack : vecStackProp ptrs_r ptrs_buf) (hmap : MapMatchesPtrs m ptrs_r) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_v) -∗
      (a_v ↦slice [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]) -∗
      (γ_slots ↪●MAP m) -∗ vecMutRefHeap 1 ptrs_r ptrs_buf -∗ slotCellsOwn ptrs_r xs -∗
      (ℓ ↦mut[γt] .adt (vecMutRefSpec ρ) (LLBC.toModelVal (.list .int) xs)
        (mkVecMutRefOwnAux γ_slots ptrs_buf)
        [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]) := by
  iintro #Haddr Hsl Hmap Hheap Hcells
  unfold LLBC.Iris.mutLoanTok LLBC.Iris.ownValCells
  iexists a_v; iframe Haddr Hsl
  rw [hadt ρ]
  isplitl []; · ipureintro; simp [vecMutRefSpec]
  simp only [vecMutRefSemAdtEntry, vecMutRefAdtOwn, mkVecMutRefOwnAux, LLBC.ofModelVal_toModelVal]
  iexists ptrs_r, m
  isplitl []; · ipureintro; exact ⟨hlen, hstack, hmap, trivial⟩
  iframe Hmap Hheap Hcells

private theorem mutLoanTok_int_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a : PL.Addr)
    {v : LLBC.Val} {n : Int} (hp : OwnPlainValTy .int v (.lit (.int n))) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ (ℓ ↦mut[γt] v) -∗ (a ↦slice [.lit (.int n)]) := by
  cases hp
  iintro #Haddr Hmut
  unfold LLBC.Iris.mutLoanTok LLBC.Iris.ownValCells
  icases Hmut with ⟨%a', #Haddr', Hc⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  irevert Hc; dsimp only [PL.compileLit]; iintro Hc
  iapply (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int n))).mpr $$ Hc

private theorem mutLoanTok_int_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a : PL.Addr) (n : Int) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ (a ↦slice [.lit (.int n)]) -∗ (ℓ ↦mut[γt] .lit (.int n)) := by
  iintro #Haddr Hsl
  unfold LLBC.Iris.mutLoanTok LLBC.Iris.ownValCells
  icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int n))).mp $$ Hsl with Hc
  dsimp only [PL.compileLit]
  iexists a; iframe Haddr Hc

private theorem slotCellsOwn_append {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {ps : List PL.Addr} {xs : List Int} (hlen : ps.length = xs.length) (a : PL.Addr) (x : Int) :
    slotCellsOwn (GF := GF) ps xs ∗ (a ↦slice [.lit (.int x)]) ⊢
      slotCellsOwn (ps ++ [a]) (xs ++ [x]) := by
  unfold slotCellsOwn
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right]
      iintro ⟨_, Ha⟩; iapply bigSepL_singleton.mpr; iexact Ha
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, List.zip_cons_cons]
      iintro ⟨Hp_all, Ha⟩
      icases bigSepL_cons.mp $$ Hp_all with ⟨Hp, Hrest⟩
      iapply bigSepL_cons.mpr
      iframe Hp
      iapply ih (by omega)
      iframe Hrest Ha

private theorem slotCellsOwn_take_snoc {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {ps : List PL.Addr} {xs : List Int} {k : Nat}
    (hp : ps.length = k + 1) (hx : xs.length = k + 1) :
    slotCellsOwn (GF := GF) ps xs ⊢
      ∃ (a : PL.Addr) (x : Int),
        ⌜ps[k]? = some a ∧ xs[k]? = some x⌝ ∗
        (a ↦slice [.lit (.int x)]) ∗
        slotCellsOwn (ps.take k) (xs.take k) := by
  unfold slotCellsOwn
  induction ps generalizing xs k with
  | nil => simp at hp
  | cons p ps ih =>
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      cases k with
      | zero =>
        simp only [List.length_cons] at hp hx
        have hps : ps = [] := List.length_eq_zero_iff.mp (by omega)
        have hys : ys = [] := List.length_eq_zero_iff.mp (by omega)
        subst hps; subst hys
        simp only [List.take_zero, List.zip_cons_cons, List.zip_nil_right]
        iintro Hp
        icases bigSepL_singleton.mp $$ Hp with Hp
        iexists p, y; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
        iframe Hp; iapply bigSepL_nil.mpr; ipureintro; trivial
      | succ k =>
        simp only [List.length_cons] at hp hx
        simp only [List.take_succ_cons, List.zip_cons_cons]
        iintro Hp_all
        icases bigSepL_cons.mp $$ Hp_all with ⟨Hp, Hrest⟩
        icases ih (k := k) (by omega) (by omega) $$ Hrest with ⟨%a, %x, %hget, Ha, Htake⟩
        iexists a, x
        isplitl []; · ipureintro; exact hget
        iframe Ha
        iapply bigSepL_cons.mpr
        iframe Hp Htake

private theorem slotCellsOwn_lookup_split {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {ps : List PL.Addr} {xs : List Int} (hlen : ps.length = xs.length) (i : Nat) {x : Int}
    (hget : xs[i]? = some x) :
    slotCellsOwn (GF := GF) ps xs ⊢
      ∃ a : PL.Addr, ⌜ps[i]? = some a⌝ ∗ (a ↦slice [.lit (.int x)]) ∗
        (∀ x' : Int, (a ↦slice [.lit (.int x')]) -∗ slotCellsOwn ps (xs.set i x')) := by
  unfold slotCellsOwn
  induction ps generalizing xs i with
  | nil => cases xs with | nil => simp at hget | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [List.zip_cons_cons, List.set]
        iintro Hp_all
        icases bigSepL_cons.mp $$ Hp_all with ⟨Hp, Hrest⟩
        iexists p; isplitl []; · ipureintro; rfl
        iframe Hp
        iintro %x' Hp'
        iapply bigSepL_cons.mpr
        iframe Hp' Hrest
      | succ i =>
        simp only [List.length_cons] at hlen
        simp only [List.getElem?_cons_succ] at hget
        simp only [List.zip_cons_cons, List.set]
        iintro Hp_all
        icases bigSepL_cons.mp $$ Hp_all with ⟨Hp, Hrest⟩
        icases ih (by omega) i hget $$ Hrest with ⟨%a, %hpa, Ha, Hback⟩
        iexists a; isplitl []; · ipureintro; exact hpa
        iframe Ha
        iintro %x' Ha'
        iapply bigSepL_cons.mpr
        iframe Hp
        iapply Hback $$ %x' Ha'

private theorem mapMatchesPtrs_empty : MapMatchesPtrs PartialMap.empty ([] : List PL.Addr) := by
  intro i a; simp [emptyMap_get?]

private theorem mapMatchesPtrs_insert {m : NatMapF PL.Addr} {ptrs_r : List PL.Addr} (a : PL.Addr)
    (h : MapMatchesPtrs m ptrs_r) :
    MapMatchesPtrs (PartialMap.insert m ptrs_r.length a) (ptrs_r ++ [a]) := by
  intro i b
  by_cases hi : i = ptrs_r.length
  · subst hi; rw [LawfulPartialMap.get?_insert_eq (M := NatMapF) rfl]; simp
  · rw [LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hi), List.getElem?_append]
    by_cases hlt : i < ptrs_r.length
    · simp only [hlt, ↓reduceIte]; exact h i b
    · have hnone_l : PartialMap.get? m i = none := by
        cases hq : PartialMap.get? m i with
        | none => rfl
        | some v =>
          have hmem := (h i v).mp hq
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hmem
          cases hmem
      have hnone_r : ([a][i - ptrs_r.length]? : Option PL.Addr) = none :=
        List.getElem?_eq_none (by simp; omega)
      simp only [hlt, ↓reduceIte, hnone_l, hnone_r]

private theorem mapMatchesPtrs_delete_last {m : NatMapF PL.Addr} {ptrs_r : List PL.Addr} {k : Nat}
    (h : MapMatchesPtrs m ptrs_r) (hlen : ptrs_r.length = k + 1) :
    MapMatchesPtrs (PartialMap.delete m k) (ptrs_r.take k) := by
  intro i b
  by_cases hik : i = k
  · subst hik
    rw [LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl]
    have htake : (ptrs_r.take i)[i]? = none := List.getElem?_eq_none (by simp [List.length_take]; omega)
    simp [htake]
  · rw [LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hik)]
    by_cases hlt : i < k
    · rw [List.getElem?_take_of_lt hlt]; exact h i b
    · have hge : k + 1 ≤ i := by omega
      have htake : (ptrs_r.take k)[i]? = none := List.getElem?_eq_none (by simp [List.length_take]; omega)
      have hnone_m : PartialMap.get? m i = none := by
        cases hq : PartialMap.get? m i with
        | none => rfl
        | some v =>
          have hmem := (h i v).mp hq
          rw [List.getElem?_eq_none (by omega)] at hmem
          cases hmem
      simp [htake, hnone_m]

private theorem mapMatchesPtrs_none_at_len {m : NatMapF PL.Addr} {ptrs_r : List PL.Addr}
    (h : MapMatchesPtrs m ptrs_r) : PartialMap.get? m ptrs_r.length = none := by
  cases hq : PartialMap.get? m ptrs_r.length with
  | none => rfl
  | some a =>
    have hmem := (h ptrs_r.length a).mp hq
    rw [List.getElem?_eq_none (Nat.le_refl _)] at hmem
    cases hmem

private theorem adtShrBackIdxs_vecMutRef (R : List RegionVar) (ρ : RegionVar) :
    adtShrBackIdxs R (vecMutRefSpec ρ) = [] := by
  have h1 : (vecMutRefSpec ρ).regionArgs.length = 1 := rfl
  have h2 : (vecMutRefSpec ρ).regionArgs[0]? = some ρ := rfl
  have h3 : (vecMutRefSpec ρ).regionBackModels[0]? = some (some (.list .int)) := rfl
  dsimp only [adtShrBackIdxs]
  rw [h1, List.range_one]
  dsimp only [List.filter]
  rw [h2, h3]

private theorem adtMutBackIdxs_vecMutRef (r : RegionVar) :
    adtMutBackIdxs [r] (vecMutRefSpec r) = [0] := by
  have h1 : (vecMutRefSpec r).regionArgs.length = 1 := rfl
  have h2 : (vecMutRefSpec r).regionArgs[0]? = some r := rfl
  have h3 : (vecMutRefSpec r).regionBackModels[0]? = some (some (.list .int)) := rfl
  dsimp only [adtMutBackIdxs]
  rw [h1, List.range_one]
  dsimp only [List.filter]
  rw [h2, h3]
  simp

/-- Stage 1b soundness for `vec_mut_ref_new`. -/
theorem vecMutRefNew_funSpecNested {hlc : HasLC} (st : Iris.Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) {prog : LLBCSharp.Prog} {fnEnv : FnEnv EmptyE}
    (hfind_sem : fnEnv "vec_mut_ref_new" = some vecMutRefNewSem)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := EmptyE) prog)
    (hi_fn : i.fnName = "vec_mut_ref_new") (hi_fd : i.fd = vecMutRefNewStub)
    (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId)
    (hlen_p : paramBlocks.length = i.arg_pls.length)
    (hlen_l : localBlocks'.length = vecMutRefNewPLDecl.locals.length)
    (hcallerEnv : ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (vecMutRefNewPLDecl.params.zip paramBlocks ++
          (vecMutRefNewPLDecl.retVar, retBlock) ::
            (vecMutRefNewPLDecl.locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreNested γt E fnEnv i -∗
      (retBlock ↦sz vecMutRefNewPLDecl.retSz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate vecMutRefNewPLDecl.retSz .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip (vecMutRefNewPLDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock vecMutRefNewPLDecl.retSz
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefNewPLDecl.body))
        st E (funSpecPostNested γt E i) := by
  unfold funSpecPreNested
  iintro ⟨%f_sem, %hmeta, _Hargs, _Hshr, Hwp⟩ Hret_sz Hret_sl Hblocks
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _, _htm_args, hshr_match⟩
  rw [hi_fn, hfind_sem] at hfn_eq; cases hfn_eq
  have hlen_pls0 : i.arg_pls.length = 0 := by have h := i.hlen_pls; rw [hi_fd] at h; exact h
  have hlen_llbc0 : i.arg_llbcs.length = 0 := by rw [hi_fd] at hlen_llbc; exact hlen_llbc
  have hlen_hvs0 : i.arg_hvs.length = 0 := by rw [hi_fd] at hlen_hvs; exact hlen_hvs
  rcases i with ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_fail, Ψ_itree⟩
  dsimp only at hi_fn hi_fd hlen_pls0 hlen_llbc0 hlen_hvs0 hlen_p ⊢
  subst hi_fd
  rcases arg_pls with _ | _ <;> try (simp at hlen_pls0; done)
  rcases arg_llbcs with _ | _ <;> try (simp at hlen_llbc0; done)
  rcases arg_hvs with _ | _ <;> try (simp at hlen_hvs0; done)
  have hshr_nil : shrArgs = [] := ShrTokMatch.nil_iff.mp hshr_match
  subst hshr_nil
  rcases paramBlocks with _ | _ <;> try (simp at hlen_p; done)
  rcases localBlocks' with _ | _ <;> try (simp [vecMutRefNewPLDecl] at hlen_l; done)
  have hret : calleeEnv "ret" = some retBlock := by rw [hcallerEnv]; simp [vecMutRefNewPLDecl, PL.lookupVarBlock]
  irevert Hret_sz Hret_sl Hblocks
  rw [show vecMutRefNewPLDecl.retSz = 3 from rfl, show vecMutRefNewPLDecl.locals = [] from rfl]
  simp only [List.zip_nil_left, List.append_nil, List.map_nil, List.replicate]
  iintro Hret_sz Hret_sl _Hblocks
  iapply LLBC.Iris.lwp_fupd
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_vecMutRefNew_pl_body hret) $$ Hret_sz Hret_sl
  iintro !>
  let b_0 : BackClosure EmptyE := wrapBackClosure [.adt "VecMutRef" (.list .int)] [] (fun _ => .ret ())
  have hsem_eq : vecMutRefNewSem [] =
      ITree.ret (.inl (.adt "VecMutRef" (LLBC.toModelVal (.list .int) []), [b_0])) := by
    dsimp only [vecMutRefNewSem, wrapFnToSemNested, vecMutRefNewFn, vecMutRefNewCore, vecMutRefNewStub]
    rw [show ofDataTuple (vecMutRefNewSig.toSymbolicStub.params.map Prod.snd) [] = some () from rfl,
      show vecMutRefNewSig.toSymbolicStub.hasNonStaticMutSignature = Bool.true from rfl]
    dsimp only [↓reduceIte]; erw [LeanDev.ITree.bind_ret]; rfl
  irevert Hwp; dsimp only [wpMWithFail]; erw [hsem_eq, wpWithFail_ret]; iintro HΨ
  imod (Iris.ghost_map_alloc_empty (K := Nat) (V := PL.Addr) (H := NatMapF)) with ⟨%γ_slots, Hmap⟩
  imodintro
  unfold funSpecPostNested
  have hflat : vecMutRefNewStub.isStage1aFlatSig = Bool.true := by decide
  have hhas_mut : vecMutRefNewStub.hasNonStaticMutSignature = Bool.true := by decide
  have hhas_proj : vecMutRefNewStub.hasProjSig = Bool.true := rfl
  dsimp only; rw [hflat, hhas_mut, hhas_proj]
  simp only [↓reduceIte]
  let ownAux := mkVecMutRefOwnAux γ_slots []
  let v_ret_llbc : LLBC.Val :=
    .adt (vecMutRefSpec 0) (LLBC.toModelVal (.list .int) []) ownAux [.lit (.int 0), .lit (.int 0), .lit (.int 0)]
  let hv_ret : DataVal := .adt "VecMutRef" (LLBC.toModelVal (.list .int) [])
  iexists v_ret_llbc, hv_ret, [b_0], []
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · exact .adt rfl (.mk rfl .nil) (LLBC.toModelVal_hasTy (.list .int) []) rfl
    · simp [llbcShrLeaves, vecMutRefNewStub, vecMutRefNewSig]
  isplitl [Hmap]
  · dsimp only [v_ret_llbc, ownAux]
    rw [show ([PL.Cell.lit (.int 0), .lit (.int 0), .lit (.int 0)] : PL.PLVal) =
        [vecStackCell0 [], vecStackCell1 [], .lit (.int (([] : List Int).length : Int))] from by
      simp [vecStackCell0, vecStackCell1]]
    iapply (ownVal_vecMutRef_intro hadt γt 0 [] γ_slots [] [] PartialMap.empty rfl rfl mapMatchesPtrs_empty) $$ Hmap
    · dsimp only [vecMutRefHeap]; ipureintro; rfl
    · dsimp only [slotCellsOwn, List.zip_nil_left]; iapply bigSepL_nil.mpr; ipureintro; trivial
  isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]; · iexact HΨ
  · rw [show vecMutRefNewStub.regions = [0] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_right]
    iapply bigSepL_singleton.mpr
    dsimp only [ConcreteAbsInterpProjG]
    isplit
    · iintro %hbad _; exfalso; exact Bool.false_ne_true hbad
    · iintro %loanHVs %Φ_p %Ψ %hlen_in Hwp_b ⟨_Hloans, Hproj, _Hshr, _Hproj_shr⟩
      have hloans0 : llbcLoansAt 0 vecMutRefNewStub.retTy v_ret_llbc = [] := rfl
      have hproj0 : llbcMutProjSlotsAt 0 vecMutRefNewStub.retTy v_ret_llbc = [(.adt (vecMutRefSpec 0), v_ret_llbc)] := rfl
      rcases loanHVs with _ | ⟨hv_gb, _ | _⟩ <;> try (rw [hloans0, hproj0] at hlen_in; simp at hlen_in; done)
      irevert Hproj
      rw [hloans0, hproj0]
      dsimp only [List.length_nil, List.drop, concreteProjMut, v_ret_llbc, ownAux]
      rw [show ProjResMut γt [0] (.adt (vecMutRefSpec 0))
          (.adt (vecMutRefSpec 0) (LLBC.toModelVal (.list .int) [])
            (mkVecMutRefOwnAux γ_slots []) [.lit (.int 0), .lit (.int 0), .lit (.int 0)])
          hv_gb =
          iprop(⌜LLBC.AdtSpec.EqUpToRegions (vecMutRefSpec 0) (vecMutRefSpec 0)⌝ ∗
            adtMutProjList γt [0] (vecMutRefSpec 0)
              (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec 0))
              (LLBC.Iris.SemAdtEntry.projKeyOf
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec 0))
                (LLBC.toModelVal (.list .int) []) (mkVecMutRefOwnAux γ_slots []))
              hv_gb) from rfl]
      rw [hadt 0]
      dsimp only [vecMutRefSemAdtEntry, adtMutProjList]
      rw [adtMutBackIdxs_vecMutRef, show peelAdtGB [0] hv_gb = some [(0, hv_gb)] from rfl]
      iintro ⟨⟨%_, Hproj⟩, _⟩
      icases bigSepL_singleton.mp $$ Hproj with Hproj
      irevert Hproj
      simp only [vecMutRefAdtProj, vecMutRefProjKeyOf_own, List.length_nil]
      iintro Hproj
      cases hv_gb with
      | adt n mv =>
        by_cases hn : n = "VecMutRef"
        · subst hn
          cases hmv : LLBC.ofModelVal (.list .int) mv with
          | none => irevert Hproj; simp only [hmv]; iintro Hbad; iexfalso; iexact Hbad
          | some xs_gb =>
            irevert Hproj; simp only [hmv]
            iintro ⟨%ptrs_gb, %m_gb, ⟨%hlen_gb, _, _⟩, _, _⟩
            have hxs_nil : xs_gb = [] := List.length_eq_zero_iff.mp hlen_gb
            subst hxs_nil
            have hmv_eq : mv = LLBC.toModelVal (.list .int) [] := (LLBC.ofModelVal_eq_some_iff.mp hmv).symm
            subst hmv_eq
            have hb_ret : b_0 [.adt "VecMutRef" (LLBC.toModelVal (.list .int) [])] = ITree.ret [] := by
              dsimp only [b_0]
              rw [show ([DataVal.adt "VecMutRef" (LLBC.toModelVal (.list .int) [])] : List DataVal) =
                  toDataTupleD [.adt "VecMutRef" (.list .int)] [] from rfl, wrapBackClosure_toDataTupleD]
              erw [LeanDev.ITree.bind_ret]; rfl
            irevert Hwp_b; dsimp only [wpMWithFail]; erw [hb_ret, wpWithFail_ret]; iintro HΨ_b
            imod HΨ_b with HΨ_b'; imodintro
            have hbor0 : llbcBorrowsOutListAt 0 vecMutRefNewStub.params [] = [] := rfl
            have hshr0 : shrTokAt 0 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] := rfl
            rw [hbor0, hshr0]
            iexists []
            isplitl []; · dsimp only [List.length_nil, List.flatMap]; ipureintro; rfl
            iframe HΨ_b'
            isplitl []; · dsimp only [List.length_nil, List.take_zero, concreteAbsMutOutputs]; ipureintro; trivial
            isplitl []; · simp only [List.length_nil, List.drop_zero, List.flatMap_nil, concreteProjMut]; ipureintro; trivial
            isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
            · simp only [List.flatMap_nil, concreteProjShr]; ipureintro; trivial
        · irevert Hproj; split
          · rename_i hx; exfalso; exact hn (by cases hx; rfl)
          · iintro Hbad; iexfalso; iexact Hbad
      | _ => irevert Hproj; dsimp only; iintro Hbad; iexfalso; iexact Hbad

private theorem vecMutRefFree_post {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) {prog : LLBCSharp.Prog}
    {fnName : FunName} (hfd : prog.findFun? fnName = some vecMutRefFreeStub)
    (arg_pls : List PL.PLVal) (hlen_pls : arg_pls.length = vecMutRefFreeStub.params.length)
    (Φ_fail : FailPost GF) (Ψ_itree : FnOutcome EmptyE → IProp GF)
    (ρ_v : RegionVar) (xs : List Int) (γ_slots : _root_.Iris.GName) (ptrs_buf : List PL.BlockId)
    (c₀ c₁ : PL.Cell)
    (ptrs_r : List PL.Addr) (m : NatMapF PL.Addr)
    (hlen_r : ptrs_r.length = xs.length) (hmap : MapMatchesPtrs m ptrs_r) :
    ⊢@{IProp GF}
      (γ_slots ↪●MAP m) -∗
      slotCellsOwn ptrs_r xs -∗
      (|={E}=> Ψ_itree (.inl (.lit .unit, [wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret xs)]))) -∗
      |={E}=> funSpecPostNested γt E
        ⟨fnName, vecMutRefFreeStub, hfd, arg_pls,
          [.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf)
            [c₀, c₁, .lit (.int (xs.length : Int))]],
          [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)], [], hlen_pls, Φ_fail, Ψ_itree⟩
        (.val [.lit .unit]) := by
  let v_in_llbc : LLBC.Val :=
    .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf)
      [c₀, c₁, .lit (.int (xs.length : Int))]
  let b_0 : BackClosure EmptyE := wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret xs)
  iintro Hmap Hcells HΨ
  imodintro
  unfold funSpecPostNested
  have hflat : vecMutRefFreeStub.isStage1aFlatSig = Bool.true := by decide
  have hhas_mut : vecMutRefFreeStub.hasNonStaticMutSignature = Bool.true := by decide
  have hhas_proj : vecMutRefFreeStub.hasProjSig = Bool.true := rfl
  dsimp only; rw [hflat, hhas_mut, hhas_proj]
  simp only [↓reduceIte]
  iexists .lit .unit, .lit .unit, [b_0], []
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, ?_⟩
    simp [llbcShrLeaves, vecMutRefFreeStub, vecMutRefFreeSig]
  isplitl []
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; rfl
    · ipureintro; trivial
  isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]; · iexact HΨ
  · rw [show vecMutRefFreeStub.regions = [0] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_right]
    iapply bigSepL_singleton.mpr
    dsimp only [ConcreteAbsInterpProjG]
    isplit
    · iintro %hbad _; exfalso; exact Bool.false_ne_true hbad
    · iintro %loanHVs %Φ_p %Ψ %hlen_in Hwp_b ⟨_Hloans, _Hproj, _Hshr, _Hproj_shr⟩
      have hloans0 : llbcLoansAt 0 vecMutRefFreeStub.retTy (.lit .unit) = [] := rfl
      have hproj0 : llbcMutProjSlotsAt 0 vecMutRefFreeStub.retTy (.lit .unit) = [] := rfl
      rcases loanHVs with _ | _ <;> try (rw [hloans0, hproj0] at hlen_in; cases hlen_in)
      have hb_ret : b_0 [] = ITree.ret [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)] := by
        dsimp only [b_0]
        rw [show ([] : List DataVal) = toDataTupleD [] () from rfl, wrapBackClosure_toDataTupleD]
        erw [LeanDev.ITree.bind_ret]; rfl
      irevert Hwp_b; dsimp only [wpMWithFail]; erw [hb_ret, wpWithFail_ret]; iintro HΨ_b
      imod HΨ_b with HΨ_b'; imodintro
      have hbor0 : llbcBorrowsOutListAt 0 vecMutRefFreeStub.params [v_in_llbc] = [] := rfl
      have hpmut0 : (vecMutRefFreeStub.params.zip [v_in_llbc]).flatMap (fun q => llbcMutProjSlotsAt 0 q.1.2 q.2) =
          [(.adt (vecMutRefSpec 0), v_in_llbc)] := rfl
      have hpshr0 : (vecMutRefFreeStub.params.zip [v_in_llbc]).flatMap (fun q => adtShrSlotsAt 0 q.1.2 q.2) =
          [(.adt (vecMutRefSpec 0), v_in_llbc)] := rfl
      have hshr0 : shrTokAt 0 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] := rfl
      rw [hbor0, hpmut0, hpshr0, hshr0]
      iexists [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)]
      isplitl []; · ipureintro; rfl
      iframe HΨ_b'
      isplitl []; · dsimp only [List.length_nil, List.take_zero, concreteAbsMutOutputs]; ipureintro; trivial
      isplitl [Hmap Hcells]
      · dsimp only [List.length_nil, List.drop, concreteProjMut, v_in_llbc]
        rw [show ProjResMut γt [0] (.adt (vecMutRefSpec 0))
            (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf)
              [c₀, c₁, .lit (.int (xs.length : Int))])
            (.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)) =
            iprop(⌜LLBC.AdtSpec.EqUpToRegions (vecMutRefSpec ρ_v) (vecMutRefSpec 0)⌝ ∗
              adtMutProjList γt [0] (vecMutRefSpec 0)
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec ρ_v))
                (LLBC.Iris.SemAdtEntry.projKeyOf
                  (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec ρ_v))
                  (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf))
                (.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs))) from rfl]
        rw [hadt ρ_v]
        dsimp only [vecMutRefSemAdtEntry, adtMutProjList]
        rw [adtMutBackIdxs_vecMutRef,
          show peelAdtGB [0] (.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)) =
            some [(0, .adt "VecMutRef" (LLBC.toModelVal (.list .int) xs))] from rfl]
        isplitl [Hmap Hcells]
        · isplitl []; · ipureintro; exact .mk rfl .nil
          iapply bigSepL_singleton.mpr
          simp only [vecMutRefAdtProj, vecMutRefProjKeyOf_own, LLBC.ofModelVal_toModelVal]
          iexists ptrs_r, m
          isplitl []; · ipureintro; exact ⟨trivial, hlen_r, hmap⟩
          iframe Hmap Hcells
        · ipureintro; trivial
      isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      · dsimp only [concreteProjShr]
        simp only [ProjResShr_adt, adtShrBackIdxs_vecMutRef, List.isEmpty_nil, ↓reduceIte]
        isplitl []; · ipureintro; trivial
        · ipureintro; trivial

/-- Stage 1b soundness for `vec_mut_ref_free`. -/
theorem vecMutRefFree_funSpecNested {hlc : HasLC} (st : Iris.Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) {prog : LLBCSharp.Prog} {fnEnv : FnEnv EmptyE}
    (hfind_sem : fnEnv "vec_mut_ref_free" = some vecMutRefFreeSem)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := EmptyE) prog)
    (hi_fn : i.fnName = "vec_mut_ref_free") (hi_fd : i.fd = vecMutRefFreeStub)
    (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId)
    (hlen_p : paramBlocks.length = i.arg_pls.length)
    (hlen_l : localBlocks'.length = vecMutRefFreePLDecl.locals.length)
    (hcallerEnv : ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (vecMutRefFreePLDecl.params.zip paramBlocks ++
          (vecMutRefFreePLDecl.retVar, retBlock) ::
            (vecMutRefFreePLDecl.locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreNested γt E fnEnv i -∗
      (retBlock ↦sz vecMutRefFreePLDecl.retSz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate vecMutRefFreePLDecl.retSz .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip (vecMutRefFreePLDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock vecMutRefFreePLDecl.retSz
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefFreePLDecl.body))
        st E (funSpecPostNested γt E i) := by
  unfold funSpecPreNested
  iintro ⟨%f_sem, %hmeta, Hargs, _Hshr, Hwp⟩ Hret_sz Hret_sl Hblocks
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _, htm_args, hshr_match⟩
  rw [hi_fn, hfind_sem] at hfn_eq; cases hfn_eq
  have hlen_pls1 : i.arg_pls.length = 1 := by have h := i.hlen_pls; rw [hi_fd] at h; exact h
  have hlen_llbc1 : i.arg_llbcs.length = 1 := by rw [hi_fd] at hlen_llbc; exact hlen_llbc
  have hlen_hvs1 : i.arg_hvs.length = 1 := by rw [hi_fd] at hlen_hvs; exact hlen_hvs
  rcases i with ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_fail, Ψ_itree⟩
  dsimp only at hi_fn hi_fd hlen_pls1 hlen_llbc1 hlen_hvs1 htm_args hlen_p ⊢
  subst hi_fd
  rcases arg_pls with _ | ⟨vs_in, _ | _⟩ <;> try (simp at hlen_pls1; done)
  rcases arg_llbcs with _ | ⟨v_in_llbc, _ | _⟩ <;> try (simp at hlen_llbc1; done)
  rcases arg_hvs with _ | ⟨hv_in, _ | _⟩ <;> try (simp at hlen_hvs1; done)
  rcases paramBlocks with _ | ⟨b_v, _ | _⟩ <;> try (simp at hlen_p; done)
  rcases localBlocks' with _ | ⟨b_cap, _ | ⟨b_buf, _ | _⟩⟩ <;> try (simp [vecMutRefFreePLDecl] at hlen_l; done)
  have htm_v : TyMatchesLLBC (.adt (vecMutRefSpec 0)) v_in_llbc hv_in := by cases htm_args with | cons h _ => exact h
  obtain ⟨ρ_v, xs, ownAux_v, vs_v, rfl, rfl, _⟩ := tyMatchesLLBC_vecMutRef_inv htm_v
  have hshr_nil : shrArgs = [] :=
    ShrTokMatch.nil_iff.mp hshr_match
  subst hshr_nil
  irevert Hargs
  dsimp only [List.zip, List.zipWith]
  iintro Hargs
  icases bigSepL_singleton.mp $$ Hargs with ⟨%_, Hown_v⟩
  icases (ownVal_vecMutRef_elim hadt γt ρ_v xs ownAux_v vs_v vs_in) $$ Hown_v with
    ⟨%γ_slots, %ptrs_buf, %ptrs_r, %m, ⟨%hvs_eq, %hoaux_eq, %hlen_r, %hstack, %hmap, %hvs_v⟩,
     Hmap, Hheap, Hcells⟩
  subst hvs_eq hoaux_eq hvs_v
  have hv : calleeEnv "v" = some b_v := by rw [hcallerEnv]; simp [vecMutRefFreePLDecl, PL.lookupVarBlock]
  have hcap : calleeEnv "cap" = some b_cap := by rw [hcallerEnv]; simp [vecMutRefFreePLDecl, PL.lookupVarBlock]
  have hbuf : calleeEnv "buf" = some b_buf := by rw [hcallerEnv]; simp [vecMutRefFreePLDecl, PL.lookupVarBlock]
  have hret : calleeEnv "ret" = some retBlock := by rw [hcallerEnv]; simp [vecMutRefFreePLDecl, PL.lookupVarBlock]
  irevert Hret_sz Hret_sl Hblocks
  rw [show vecMutRefFreePLDecl.retSz = 1 from rfl,
      show vecMutRefFreePLDecl.locals = [("cap", 1), ("buf", 1)] from rfl]
  simp only [List.zipWith, List.cons_append, List.nil_append, List.map, List.replicate]
  iintro Hret_sz Hret_sl Hblocks
  let b_0 : BackClosure EmptyE := wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret xs)
  have hsem_eq : vecMutRefFreeSem [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)] =
      ITree.ret (.inl (.lit .unit, [b_0])) := by
    dsimp only [vecMutRefFreeSem, wrapFnToSemNested, vecMutRefFreeFn, vecMutRefFreeCore, vecMutRefFreeStub]
    have hof : ofDataTuple (vecMutRefFreeSig.toSymbolicStub.params.map Prod.snd)
        [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)] = some xs := by
      dsimp only [vecMutRefFreeSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, List.map,
        ofDataTuple, fromDataTupleD, ofDataVal, ofDataValD]
      have hcond : ((vecMutRefSpec 0).name == "VecMutRef") = true := rfl
      rw [hcond]
      exact LLBC.ofModelVal_toModelVal (.list .int) xs
    rw [hof, show vecMutRefFreeSig.toSymbolicStub.hasNonStaticMutSignature = Bool.true from rfl]
    dsimp only [↓reduceIte]; erw [LeanDev.ITree.bind_ret]; rfl
  irevert Hwp; dsimp only [wpMWithFail]; erw [hsem_eq, wpWithFail_ret]; iintro HΨ
  iapply LLBC.Iris.lwp_fupd
  iapply LLBC.Iris.lwp_of_wp
  rcases ptrs_buf with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · dsimp only [vecStackProp] at hstack
    subst hstack
    irevert Hblocks
    dsimp only [vecStackCell0, vecStackCell1]
    iintro Hblocks
    iapply (wp_vecMutRefFree_pl_body_nil hv hcap hret) $$ Hret_sz Hret_sl Hblocks
    iintro !>
    iapply (vecMutRefFree_post hadt γt E hfd
      [[.lit (.int 0), .lit (.int 0), .lit (.int (xs.length : Int))]] rfl
      Φ_fail Ψ_itree ρ_v xs γ_slots []
      (.lit (.int 0)) (.lit (.int 0)) [] m hlen_r hmap) $$ Hmap Hcells HΨ
  · irevert Hheap; dsimp only [vecMutRefHeap]; iintro Hheap; iexfalso; iexact Hheap
  · irevert Hheap Hblocks
    dsimp only [vecMutRefHeap, vecStackCell0, vecStackCell1]
    iintro ⟨⟨%hcap_pos, %hle_cap⟩, Hbi_sz, Hbi_sl, %spare, %hlen_spare, Hbi_sp⟩ Hblocks
    icases (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1) (vecMutRefCells ptrs_r) spare).mpr
      $$ [Hbi_sl Hbi_sp] with Hbi_all
    · iframe Hbi_sl; irevert Hbi_sp; simp [PL.Addr.shift]; iintro $
    iapply (wp_vecMutRefFree_pl_body_buf hcap_pos (by simp [vecMutRefCells_length, hlen_spare]; omega)
        hv hcap hbuf hret) $$ Hret_sz Hret_sl Hblocks Hbi_sz Hbi_all
    iintro !>
    iapply (vecMutRefFree_post hadt γt E hfd
      [[.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]] rfl
      Φ_fail Ψ_itree ρ_v xs γ_slots [bi, cap]
      (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int))) ptrs_r m hlen_r hmap) $$ Hmap Hcells HΨ
  · irevert Hheap; dsimp only [vecMutRefHeap]; iintro Hheap; iexfalso; iexact Hheap

private theorem absMutLoanInputsNested_nil_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (nestedIns : List (LLBC.Val × ShrList)) :
    absMutLoanInputsNested (GF := GF) γt id [] [] nestedIns ⊢@{IProp GF} ⌜nestedIns = []⌝ := by
  cases nestedIns with
  | nil => iintro _; ipureintro; rfl
  | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro Hbad; iexfalso; iexact Hbad

private def vecMutRefValKey? : LLBC.Val → Option LLBC.ModelVal
  | .adt _ mv aux _ => some (vecMutRefProjKeyOf mv aux)
  | .adtShr _ mv aux => some (vecMutRefProjKeyOf mv aux)
  | _ => none

private theorem pointsToSlice_lookup_split {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (bi : PL.BlockId) (i : Nat) {ps : List PL.Addr} {a_elem : PL.Addr}
    (hget : ps[i]? = some a_elem) :
    ⊢@{IProp GF}
      (⟨bi, 0⟩ ↦slice vecMutRefCells ps) -∗
      (⟨bi, i⟩ ↦cell .ptr a_elem) ∗
      ((⟨bi, i⟩ ↦cell .ptr a_elem) -∗ (⟨bi, 0⟩ ↦slice vecMutRefCells ps)) := by
  have hi_lt : i < ps.length :=
    Nat.lt_of_not_ge fun hle => by
      rw [List.getElem?_eq_none hle] at hget
      cases hget
  have hps_eq : vecMutRefCells ps =
      vecMutRefCells (ps.take i) ++ (.ptr a_elem :: vecMutRefCells (ps.drop (i + 1))) := by
    have hsplit : ps = ps.take i ++ a_elem :: ps.drop (i + 1) := by
      have h1 := List.take_append_drop i ps
      have helem_get : ps[i] = a_elem := Option.some.inj ((List.getElem?_eq_getElem hi_lt).symm.trans hget)
      have hdrop : ps.drop i = a_elem :: ps.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi_lt, helem_get]
      simpa [hdrop] using h1.symm
    rw [show vecMutRefCells ps = vecMutRefCells (ps.take i ++ a_elem :: ps.drop (i + 1)) from
        congrArg vecMutRefCells hsplit]
    simp only [vecMutRefCells, List.map_append, List.map_cons]
  have hlen_take : (vecMutRefCells (ps.take i)).length = i := by
    simp [vecMutRefCells_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt)]
  iintro Hsl
  irevert Hsl; rw [hps_eq]; iintro Hsl
  icases (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1)
      (vecMutRefCells (ps.take i)) (.ptr a_elem :: vecMutRefCells (ps.drop (i + 1)))).mp $$ Hsl with
    ⟨Hpre, Hpost⟩
  irevert Hpost; rw [hlen_take, show (⟨bi, 0⟩ : PL.Addr).shift i = ⟨bi, i⟩ from by simp [PL.Addr.shift]]
  rw [PL.Iris.pointsToSlice_cons]
  iintro ⟨Helem, Htl⟩
  iframe Helem
  iintro Helem
  iapply (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1)
    (vecMutRefCells (ps.take i)) (.ptr a_elem :: vecMutRefCells (ps.drop (i + 1)))).mpr
  iframe Hpre
  rw [hlen_take, show (⟨bi, 0⟩ : PL.Addr).shift i = ⟨bi, i⟩ from by simp [PL.Addr.shift]]
  rw [PL.Iris.pointsToSlice_cons]
  iframe Helem Htl

private theorem vecMutRefAdtProj_elim_val {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (γt : LLBC.ThreadId) (key : LLBC.ModelVal) (hv : DataVal) :
    vecMutRefAdtProj 0 γt key hv ⊢@{IProp GF}
      ∃ xs : List Int, ⌜hv = .adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)⌝ ∗ vecMutRefAdtProj 0 γt key hv := by
  iintro H
  cases key with
  | prod s1 s2 =>
    cases s1 with
    | nat γ_slots =>
      cases s2 with
      | nat k =>
        cases hv with
        | adt n mv =>
          by_cases hn : n = "VecMutRef"
          · subst hn
            cases hmv : LLBC.ofModelVal (.list .int) mv with
            | none => irevert H; simp only [vecMutRefAdtProj, hmv]; iintro Hbad; iexfalso; iexact Hbad
            | some xs =>
              iexists xs
              isplitl []
              · ipureintro; exact congrArg (DataVal.adt "VecMutRef") (LLBC.ofModelVal_eq_some_iff.mp hmv).symm
              · iexact H
          · irevert H; simp [vecMutRefAdtProj, hn]; iintro Hbad; iexfalso; iexact Hbad
        | _ => irevert H; dsimp only [vecMutRefAdtProj]; iintro Hbad; iexfalso; iexact Hbad
      | _ => irevert H; dsimp only [vecMutRefAdtProj]; iintro Hbad; iexfalso; iexact Hbad
    | _ => irevert H; dsimp only [vecMutRefAdtProj]; iintro Hbad; iexfalso; iexact Hbad
  | _ => irevert H; dsimp only [vecMutRefAdtProj]; iintro Hbad; iexfalso; iexact Hbad

private abbrev vecMutRefResBor {GF : BundledGFunctors} (γ_slots : _root_.Iris.GName) (len_after : Nat) :
    LLBC.Loan → LLBC.Val → ShrList → IProp GF :=
  fun _ v _ => iprop(⌜vecMutRefValKey? v = some (.prod (.nat γ_slots) (.nat len_after))⌝)

private abbrev vecMutRefResLoan {GF : BundledGFunctors} :
    LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
  fun _ _ _ _ => iprop(emp)

private abbrev vecMutRefRemAbs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [VecMutRefGpreS GF]
    (γt : LLBC.ThreadId) (γ_slots : _root_.Iris.GName) (len_after : Nat) :
    RegionVar → List DataVal → IProp GF :=
  fun _ hvs => match hvs with
    | [hv] => vecMutRefAdtProj 0 γt (.prod (.nat γ_slots) (.nat len_after)) hv
    | _ => iprop(False)

private abbrev vecMutRefOuterEdge {GF : BundledGFunctors} :
    RegionVar → RegionVar → List DataVal → IProp GF :=
  fun _ _ _ => iprop(emp)

private def vecMutRefPipe0Back : BackClosure EmptyE :=
  wrapBackClosure [.adt "VecMutRef" (.list .int)] [.adt "VecMutRef" (.list .int)] (fun xs_after => .ret xs_after)

private theorem vecMutRef_pipe0_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) (γ_slots : _root_.Iris.GName) (len_after : Nat) (ℓ_v : LLBC.Loan) :
    ⊢@{IProp GF}
      ConcreteAbsInterpPipeG γt E
        (vecMutRefResBor γ_slots len_after) vecMutRefResLoan
        (vecMutRefRemAbs γt γ_slots len_after) vecMutRefOuterEdge
        (fun _ => iprop(emp)) (fun _ _ => iprop(emp))
        0 [(ℓ_v, .adt (vecMutRefSpec 0))] [(1, 0)] [] 1 vecMutRefPipe0Back Bool.false := by
  dsimp only [ConcreteAbsInterpPipeG]
  isplit
  · iintro %hbad _ _; exfalso; exact Bool.false_ne_true hbad
  · iintro %pipeIns %Φ_p %Ψ %hlen_p Hwp_p Hpin _Hchild _Hchild_shr
    have hn1 : ([(ℓ_v, LLBCSharp.Ty.adt (vecMutRefSpec 0))].filterMap fun p => giveBackDataTy? [0] p.2).length = 1 := rfl
    rw [hn1] at hlen_p ⊢
    dsimp only [List.map, List.sum] at hlen_p ⊢
    rcases pipeIns with _ | ⟨hv_p, _ | _⟩ <;> try (simp at hlen_p; done)
    irevert Hpin
    have hgb0 : giveBackDataTy? [0] (.adt (vecMutRefSpec 0)) = some (.adt "VecMutRef" (.list .int)) := rfl
    dsimp only [List.take, concretePendingProjInputs]
    rw [hgb0]
    dsimp only [pendingProjLoanAtom, mkConcreteResCtx, vecMutRefResBor]
    iintro ⟨⟨%v_new, %shr_new, %hkey, _Hshr, Hpmut⟩, _⟩
    have hproj_eq :
        ProjResMut (GF := GF) γt [0] (.adt (vecMutRefSpec 0)) v_new hv_p ⊢
          vecMutRefAdtProj 0 γt (.prod (.nat γ_slots) (.nat len_after)) hv_p := by
      have hgb_none : (giveBackDataTyList? [0] (vecMutRefSpec 0).typeArgs).isNone = true := rfl
      cases v_new with
      | adt s_llbc mv ownAux vs =>
        dsimp only [vecMutRefValKey?] at hkey
        injection hkey with hkey_eq
        dsimp only [ProjResMut]
        rw [adtMutBackIdxs_vecMutRef, hgb_none]
        simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%heq, Hmut_list⟩
        obtain ⟨ρ_n, rfl⟩ := eqUpToRegions_vecMutRef_inv heq
        irevert Hmut_list
        rw [hadt ρ_n]
        dsimp only [vecMutRefSemAdtEntry, adtMutProjList]
        rw [adtMutBackIdxs_vecMutRef, show peelAdtGB [0] hv_p = some [(0, hv_p)] from rfl, hkey_eq]
        iintro Hmut_list
        iapply bigSepL_singleton.mp $$ Hmut_list
      | adtShr s_llbc mv shrAux =>
        dsimp only [vecMutRefValKey?] at hkey
        injection hkey with hkey_eq
        dsimp only [ProjResMut]
        rw [adtMutBackIdxs_vecMutRef, hgb_none]
        simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%heq, Hmut_list⟩
        obtain ⟨ρ_n, rfl⟩ := eqUpToRegions_vecMutRef_inv heq
        irevert Hmut_list
        rw [hadt ρ_n]
        dsimp only [vecMutRefSemAdtEntry, adtMutProjList]
        rw [adtMutBackIdxs_vecMutRef, show peelAdtGB [0] hv_p = some [(0, hv_p)] from rfl, hkey_eq]
        iintro Hmut_list
        iapply bigSepL_singleton.mp $$ Hmut_list
      | _ => dsimp only [vecMutRefValKey?] at hkey; cases hkey
    icases hproj_eq $$ Hpmut with Hproj
    icases (vecMutRefAdtProj_elim_val γt (.prod (.nat γ_slots) (.nat len_after)) hv_p) $$ Hproj with
      ⟨%xs_after, %hxs_eq, Hproj⟩
    subst hxs_eq
    have hp_ret : vecMutRefPipe0Back [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_after)] =
        ITree.ret [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_after)] := by
      dsimp only [vecMutRefPipe0Back]
      rw [show ([DataVal.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_after)] : List DataVal) =
          toDataTupleD [.adt "VecMutRef" (.list .int)] xs_after from rfl, wrapBackClosure_toDataTupleD]
      erw [LeanDev.ITree.bind_ret]
    irevert Hwp_p; dsimp only [wpMWithFail]; erw [hp_ret, wpWithFail_ret]; iintro HΨ_p
    imod HΨ_p with HΨ_p'; imodintro
    iexists [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_after)]
    isplitl []; · ipureintro; rfl
    iframe HΨ_p'
    isplitl []
    · simp only [List.filterMap_nil, List.length_nil, List.drop, List.take_zero]
      dsimp only [concretePendingProjOutputs]; ipureintro; trivial
    isplitl [Hproj]
    · simp only [List.filterMap_nil, List.length_nil, List.drop_zero, vecMutRefRemAbs]
      iexact Hproj
    · ipureintro; trivial

private theorem vecMutRef_main0_id_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) (ρ_v : RegionVar)
    (xs : List Int) (γ_slots : _root_.Iris.GName)
    (ptrs_buf : List PL.BlockId) (vs_v : PL.PLVal) :
    ⊢@{IProp GF}
      ConcreteAbsInterpMainNestedG γt E
        (vecMutRefRemAbs γt γ_slots xs.length) (fun _ => iprop(emp))
        0 [] [] [] 1 []
        [(.adt (vecMutRefSpec 0),
          .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf) vs_v)]
        [(.adt (vecMutRefSpec 0),
          .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf) vs_v)]
        [] [] vecMutRefPipe0Back Bool.false := by
  let v_vec_in : LLBC.Val :=
    .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf) vs_v
  dsimp only [ConcreteAbsInterpMainNestedG]
  isplit
  · iintro %hbad; exfalso; exact Bool.false_ne_true hbad
  · iintro %mainIns %Φ_m %Ψ %hlen_m Hwp_m _Hloans _Hproj Hrem _Hrem_shr _Hshr _Hproj_shr
    rcases mainIns with _ | ⟨hv_m, _ | _⟩ <;> try (simp at hlen_m; done)
    irevert Hrem
    dsimp only [List.length_nil, Nat.zero_add, List.drop, vecMutRefRemAbs]
    iintro Hrem
    icases (vecMutRefAdtProj_elim_val γt (.prod (.nat γ_slots) (.nat xs.length)) hv_m) $$ Hrem with
      ⟨%xs_m, %hxs_m_eq, Hrem⟩
    subst hxs_m_eq
    have hm_ret : vecMutRefPipe0Back [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_m)] =
        ITree.ret [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_m)] := by
      dsimp only [vecMutRefPipe0Back]
      rw [show ([DataVal.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_m)] : List DataVal) =
          toDataTupleD [.adt "VecMutRef" (.list .int)] xs_m from rfl, wrapBackClosure_toDataTupleD]
      erw [LeanDev.ITree.bind_ret]
    irevert Hwp_m; dsimp only [wpMWithFail]; erw [hm_ret, wpWithFail_ret]; iintro HΨ_m
    imod HΨ_m with HΨ_m'; imodintro
    iexists [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_m)]
    isplitl []; · ipureintro; rfl
    iframe HΨ_m'
    isplitl []; · dsimp only [List.length_nil, List.take, concreteAbsMutOutputs]; ipureintro; trivial
    isplitl [Hrem]
    · dsimp only [List.length_nil, List.drop, concreteProjMut, v_vec_in]
      rw [show ProjResMut γt [0] (.adt (vecMutRefSpec 0))
          (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
            (mkVecMutRefOwnAux γ_slots ptrs_buf) vs_v)
          (.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_m)) =
          iprop(⌜LLBC.AdtSpec.EqUpToRegions (vecMutRefSpec ρ_v) (vecMutRefSpec 0)⌝ ∗
            adtMutProjList γt [0] (vecMutRefSpec 0)
              (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec ρ_v))
              (LLBC.Iris.SemAdtEntry.projKeyOf
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec ρ_v))
                (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf))
              (.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_m))) from rfl]
      rw [hadt ρ_v]
      dsimp only [vecMutRefSemAdtEntry, adtMutProjList]
      rw [adtMutBackIdxs_vecMutRef, show peelAdtGB [0] _ = some [(0, _)] from rfl, vecMutRefProjKeyOf_own]
      isplitl [Hrem]
      · isplitl []; · ipureintro; exact .mk rfl .nil
        iapply bigSepL_singleton.mpr; iexact Hrem
      · ipureintro; trivial
    isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
    · dsimp only [concreteProjShr]
      simp only [ProjResShr_adt, adtShrBackIdxs_vecMutRef, List.isEmpty_nil, ↓reduceIte]
      isplitl [] <;> ipureintro <;> trivial

private theorem vecMutRefGetMut_panic_post {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) {prog : LLBCSharp.Prog}
    {fnName : FunName} (hfd : prog.findFun? fnName = some vecMutRefGetMutStub)
    (arg_pls : List PL.PLVal) (hlen_pls : arg_pls.length = vecMutRefGetMutStub.params.length)
    (Φ_fail : FailPost GF) (Ψ_itree : FnOutcome EmptyE → IProp GF)
    (ℓ_v : LLBC.Loan) (ρ_v : RegionVar) (xs : List Int) (idx : Int)
    (γ_slots : _root_.Iris.GName) (ptrs_buf : List PL.BlockId) :
    ⊢@{IProp GF}
      (ℓ_v ↦mut[γt]
        .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf)
          [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]) -∗
      (|={E}=> Ψ_itree (.inr
        [wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret xs),
         vecMutRefPipe0Back, vecMutRefPipe0Back])) -∗
      |={E}=> funSpecPostNested γt E
        ⟨fnName, vecMutRefGetMutStub, hfd, arg_pls,
          [.borrowMut ℓ_v
            (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf)
              [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]),
           .lit (.int idx)],
          [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int idx)],
          [], hlen_pls, Φ_fail, Ψ_itree⟩
        (.eff .panic) := by
  let vs_v : PL.PLVal := [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]
  let v_vec_in : LLBC.Val :=
    .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf) vs_v
  let b_1_panic : BackClosure EmptyE :=
    wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret xs)
  iintro Hmut_v HΨ
  imodintro
  unfold funSpecPostNested
  have hflat : vecMutRefGetMutStub.isStage1aFlatSig = Bool.false := by decide
  have hnest2 : vecMutRefGetMutStub.isStage1bNested2Sig = Bool.true := by decide
  have hhas_mut : vecMutRefGetMutStub.hasNonStaticMutSignature = Bool.true := by decide
  dsimp only; rw [hflat, hnest2, hhas_mut]; simp only [Bool.false_eq_true, ↓reduceIte]
  iexists [b_1_panic, vecMutRefPipe0Back, vecMutRefPipe0Back],
    vecMutRefResBor γ_slots xs.length, vecMutRefResLoan,
    vecMutRefRemAbs γt γ_slots xs.length, vecMutRefOuterEdge,
    (fun _ => iprop(emp)), (fun _ _ => iprop(emp))
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro _ _ _ _ _; exact .rfl
    · intro _ _ _; iintro %h; isplitl [] <;> ipureintro <;> exact h
    · intro _ _ _ _; dsimp only [vecMutRefResLoan]; iintro _; isplitl [] <;> ipureintro <;> trivial
  isplitl [HΨ]; · iexact HΨ
  · rw [show pairRegionsWithNestedBacks vecMutRefGetMutStub.regions
        (nestedInnerRegionsOf vecMutRefGetMutStub.regions (vecMutRefGetMutStub.params.map Prod.snd) vecMutRefGetMutStub.retTy)
        [b_1_panic, vecMutRefPipe0Back, vecMutRefPipe0Back] =
        [(1, Bool.false, [b_1_panic]), (0, Bool.true, [vecMutRefPipe0Back, vecMutRefPipe0Back])] from rfl]
    iapply bigSepL_cons.mpr
    isplitl [Hmut_v]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [ConcreteAbsInterpOuterNestedG]
      isplit
      · iintro %hbad; exfalso; exact Bool.false_ne_true hbad
      · iintro %loanHVs %nestedIns %Φ_p %Ψ %hlen_in Hwp_b Hmut_in _Hproj _Hshr _Hproj_shr
        rcases loanHVs with _ | _ <;> try (simp at hlen_in; done)
        irevert Hmut_in; dsimp only [List.length_nil, List.take_zero]; iintro Hmut_in
        icases (absMutLoanInputsNested_nil_elim γt nestedIns) $$ Hmut_in with %hns
        subst hns
        have hb1_ret : b_1_panic [] =
            ITree.ret [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)] := by
          dsimp only [b_1_panic]
          rw [show ([] : List DataVal) = toDataTupleD [] () from rfl, wrapBackClosure_toDataTupleD]
          erw [LeanDev.ITree.bind_ret]; rfl
        irevert Hwp_b; dsimp only [wpMWithFail]; erw [hb1_ret, wpWithFail_ret]; iintro HΨ_b
        imod HΨ_b with HΨ_b'; imodintro
        have hbor1 : llbcBorrowsOutListAtNested 1 vecMutRefGetMutStub.params
            [.borrowMut ℓ_v v_vec_in, .lit (.int idx)] = [(ℓ_v, .adt (vecMutRefSpec 0))] := rfl
        have hpmut_p1 : (vecMutRefGetMutStub.params.zip [.borrowMut ℓ_v v_vec_in, .lit (.int idx)]).flatMap
            (fun q => llbcMutProjSlotsAt 1 q.1.2 q.2) = [] := rfl
        have hpshr_p1 : (vecMutRefGetMutStub.params.zip [.borrowMut ℓ_v v_vec_in, .lit (.int idx)]).flatMap
            (fun q => adtShrSlotsAt 1 q.1.2 q.2) = [] := rfl
        have hwait1 : (nestedInnerRegionsOf vecMutRefGetMutStub.regions
            (vecMutRefGetMutStub.params.map Prod.snd) vecMutRefGetMutStub.retTy).filter
            (fun ρ_in => (outerRegionsOfInnerTys (vecMutRefGetMutStub.params.map Prod.snd)
              vecMutRefGetMutStub.retTy ρ_in).contains 1) = [0] := rfl
        rw [hbor1, hpmut_p1, hpshr_p1, hwait1]
        iexists [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)]
        isplitl []; · ipureintro; rfl
        iframe HΨ_b'
        isplitl [Hmut_v]
        · dsimp only [List.length_nil, List.length_cons, Nat.add_zero, List.take, concreteAbsMutOutputsNested]
          rw [show isNestedMutSlot (.adt (vecMutRefSpec 0)) = Bool.true from rfl]
          simp only [↓reduceIte]
          isplitl [Hmut_v]
          · iexists v_vec_in, []
            iframe Hmut_v
            isplitl []; · dsimp only [symRawShrTokBag]; ipureintro; trivial
            isplitl []; · dsimp only [vecMutRefResBor, vecMutRefValKey?, v_vec_in]; ipureintro; simp
            · ipureintro; refine ⟨?_, ?_⟩
              · exact .adt (.mk rfl .nil) (LLBC.toModelVal_hasTy _ _) rfl
                  (fun h => False.elim (Bool.false_ne_true (h.symm.trans (show (vecMutRefSpec 0).hasBorrows = true from rfl))))
              · simp [symShrLeaves]
          · ipureintro; trivial
        isplitl []; · dsimp only [List.length_cons, List.length_nil, List.take, List.drop, concreteProjMut]; ipureintro; trivial
        isplitl []; · dsimp only [List.length_nil, List.take_zero, absNestedLoanResiduals]; ipureintro; trivial
        isplitl []; · iapply bigSepL_singleton.mpr; dsimp only [vecMutRefOuterEdge]; ipureintro; trivial
        isplitl []; · iapply bigSepL_singleton.mpr; ipureintro; trivial
        isplitl []; · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
        · dsimp only [concreteProjShr]; ipureintro; trivial
    · iapply bigSepL_singleton.mpr
      simp only [↓reduceIte]
      isplitl []
      · have hp0 : llbcNestedPendingLoansListAt 0 vecMutRefGetMutSig.toSymbolicStub.params
            [.borrowMut ℓ_v v_vec_in, .lit (.int idx)] = [(ℓ_v, .adt (vecMutRefSpec 0))] := rfl
        rw [hp0,
          show List.map (fun ρ' => (ρ', 0))
              (List.filter (fun ρ' => vecMutRefGetMutSig.toSymbolicStub.regions.contains ρ')
                (outerRegionsOfInnerTys (List.map Prod.snd vecMutRefGetMutSig.toSymbolicStub.params)
                  vecMutRefGetMutSig.toSymbolicStub.retTy 0)) = [(1, 0)] from rfl,
          show (vecMutRefGetMutStub.remSlotTysPanicFor 0).length = 1 from rfl,
          show (!vecMutRefGetMutSig.toSymbolicStub.emitBack && !Bool.true) = Bool.false from rfl]
        iapply (vecMutRef_pipe0_sound hadt γt E γ_slots xs.length ℓ_v)
      · have hpmut_m0 : (vecMutRefGetMutSig.toSymbolicStub.params.zip
            [.borrowMut ℓ_v v_vec_in, .lit (.int idx)]).flatMap (fun q => llbcMutProjSlotsAt 0 q.1.2 q.2) ++
            (vecMutRefGetMutSig.toSymbolicStub.params.zip
            [.borrowMut ℓ_v v_vec_in, .lit (.int idx)]).flatMap (fun q => llbcNestedParamMutSlotsAt 0 q.1.2 q.2) =
            [(.adt (vecMutRefSpec 0), v_vec_in)] := rfl
        have hpshr0 : (vecMutRefGetMutSig.toSymbolicStub.params.zip
            [.borrowMut ℓ_v v_vec_in, .lit (.int idx)]).flatMap
            (fun q => adtShrSlotsAt 0 q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt 0 q.1.2 q.2) =
            [(.adt (vecMutRefSpec 0), v_vec_in)] := rfl
        have hbor0 : llbcBorrowsOutListAtNested 0 vecMutRefGetMutSig.toSymbolicStub.params
            [.borrowMut ℓ_v v_vec_in, .lit (.int idx)] = [] := rfl
        rw [show (vecMutRefGetMutStub.remSlotTysPanicFor 0).length = 1 from rfl,
          hbor0, hpmut_m0, hpshr0,
          show shrTokAt 0 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] from rfl,
          show (!vecMutRefGetMutSig.toSymbolicStub.emitBack && !Bool.true) = Bool.false from rfl]
        iapply (vecMutRef_main0_id_sound hadt γt E ρ_v xs γ_slots ptrs_buf vs_v)

/-- Stage 1b nested soundness for `vec_mut_ref_get_mut`. -/
theorem vecMutRefGetMut_funSpecNested {hlc : HasLC} (st : Iris.Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) {prog : LLBCSharp.Prog} {fnEnv : FnEnv EmptyE}
    (hfind_sem : fnEnv "vec_mut_ref_get_mut" = some vecMutRefGetMutSem)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := EmptyE) prog)
    (hi_fn : i.fnName = "vec_mut_ref_get_mut") (hi_fd : i.fd = vecMutRefGetMutStub)
    (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId)
    (hlen_p : paramBlocks.length = i.arg_pls.length)
    (hlen_l : localBlocks'.length = vecMutRefGetMutPLDecl.locals.length)
    (hcallerEnv : ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (vecMutRefGetMutPLDecl.params.zip paramBlocks ++
          (vecMutRefGetMutPLDecl.retVar, retBlock) ::
            (vecMutRefGetMutPLDecl.locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreNested γt E fnEnv i -∗
      (retBlock ↦sz vecMutRefGetMutPLDecl.retSz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate vecMutRefGetMutPLDecl.retSz .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip (vecMutRefGetMutPLDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock vecMutRefGetMutPLDecl.retSz
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefGetMutPLDecl.body))
        st E (funSpecPostNested γt E i) := by
  unfold funSpecPreNested
  iintro ⟨%f_sem, %hmeta, Hargs, _Hshr, Hwp⟩ Hret_sz Hret_sl Hblocks
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _, htm_args, hshr_match⟩
  rw [hi_fn, hfind_sem] at hfn_eq; cases hfn_eq
  have hlen_pls2 : i.arg_pls.length = 2 := by have h := i.hlen_pls; rw [hi_fd] at h; exact h
  have hlen_llbc2 : i.arg_llbcs.length = 2 := by rw [hi_fd] at hlen_llbc; exact hlen_llbc
  have hlen_hvs2 : i.arg_hvs.length = 2 := by rw [hi_fd] at hlen_hvs; exact hlen_hvs
  rcases i with ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_fail, Ψ_itree⟩
  dsimp only at hi_fn hi_fd hlen_pls2 hlen_llbc2 hlen_hvs2 htm_args hlen_p ⊢
  subst hi_fd
  rcases arg_pls with _ | ⟨vs_v_pl, _ | ⟨vs_idx_pl, _ | _⟩⟩ <;> try (simp at hlen_pls2; done)
  rcases arg_llbcs with _ | ⟨v_v_llbc, _ | ⟨v_idx_llbc, _ | _⟩⟩ <;> try (simp at hlen_llbc2; done)
  rcases arg_hvs with _ | ⟨hv_v, _ | ⟨hv_idx, _ | _⟩⟩ <;> try (simp at hlen_hvs2; done)
  rcases paramBlocks with _ | ⟨b_v, _ | ⟨b_idx, _ | _⟩⟩ <;> try (simp at hlen_p; done)
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_buf, _ | ⟨b_elemPtr, _ | _⟩⟩⟩⟩ <;>
    try (simp [vecMutRefGetMutPLDecl] at hlen_l; done)
  have htm_v : TyMatchesLLBC (.refMut 1 (.adt (vecMutRefSpec 0))) v_v_llbc hv_v := by
    cases htm_args with | cons h _ => exact h
  have htm_idx : TyMatchesLLBC .int v_idx_llbc hv_idx := by
    cases htm_args with | cons _ htl => cases htl with | cons h _ => exact h
  obtain ⟨ℓ_v, ρ_v, xs, ownAux_v, vs_v, rfl, rfl, _⟩ := tyMatchesLLBC_refMut_vecMutRef_inv htm_v
  obtain ⟨idx, rfl, rfl⟩ := tyMatchesLLBC_int_inv htm_idx
  have hshr_nil : shrArgs = [] := ShrTokMatch.nil_iff.mp hshr_match
  subst hshr_nil
  irevert Hargs; dsimp only [List.zip, List.zipWith]; iintro Hargs
  icases bigSepL_cons.mp $$ Hargs with ⟨⟨%_, Hown_v⟩, Hargs_rest⟩
  icases bigSepL_singleton.mp $$ Hargs_rest with ⟨%_, Hown_idx⟩
  icases (ownVal_borrowMut_elim' γt ℓ_v _ vs_v_pl) $$ Hown_v with ⟨%a_v, #Haddr_v, %hvs_v_pl, Hmut_v⟩
  subst hvs_v_pl
  irevert Hown_idx
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro ⟨%hvs_idx_pl, _⟩; subst hvs_idx_pl
  have hv : calleeEnv "v" = some b_v := by rw [hcallerEnv]; simp [vecMutRefGetMutPLDecl, PL.lookupVarBlock]
  have hidx : calleeEnv "idx" = some b_idx := by rw [hcallerEnv]; simp [vecMutRefGetMutPLDecl, PL.lookupVarBlock]
  have hcond : calleeEnv "cond" = some b_cond := by rw [hcallerEnv]; simp [vecMutRefGetMutPLDecl, PL.lookupVarBlock]
  have hlen : calleeEnv "len" = some b_len := by rw [hcallerEnv]; simp [vecMutRefGetMutPLDecl, PL.lookupVarBlock]
  have hbuf : calleeEnv "buf" = some b_buf := by rw [hcallerEnv]; simp [vecMutRefGetMutPLDecl, PL.lookupVarBlock]
  have helem : calleeEnv "elem_ptr" = some b_elemPtr := by rw [hcallerEnv]; simp [vecMutRefGetMutPLDecl, PL.lookupVarBlock]
  have hret : calleeEnv "ret" = some retBlock := by rw [hcallerEnv]; simp [vecMutRefGetMutPLDecl, PL.lookupVarBlock]
  irevert Hret_sz Hret_sl Hblocks
  rw [show vecMutRefGetMutPLDecl.retSz = 1 from rfl,
      show vecMutRefGetMutPLDecl.locals = [("cond", 1), ("len", 1), ("buf", 1), ("elem_ptr", 1)] from rfl]
  simp only [List.zipWith, List.cons_append, List.nil_append, List.map, List.replicate]
  dsimp only [PL.compileLit]
  iintro Hret_sz Hret_sl Hblocks
  have hof : ofDataTuple (vecMutRefGetMutStub.params.map Prod.snd)
      [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int idx)] = some (xs, idx) := by
    have h1 : ofDataVal (.refMut 1 (.adt (vecMutRefSpec 0)))
        (.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)) = some xs := by
      dsimp only [ofDataVal, ofDataValD]
      have hcond : ((vecMutRefSpec 0).name == "VecMutRef") = true := rfl
      rw [hcond]
      exact LLBC.ofModelVal_toModelVal (.list .int) xs
    dsimp only [vecMutRefGetMutStub, withRemSlotTys, vecMutRefGetMutSig, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, List.map, ofDataTuple, fromDataTupleD]
    rw [h1]; rfl
  icases (mutLoanTok_vecMutRef_elim hadt γt ℓ_v a_v ρ_v xs ownAux_v vs_v) $$ Haddr_v Hmut_v with
    ⟨%γ_slots, %ptrs_buf, %ptrs_r, %m, ⟨%hoaux_eq, %hlen_r, %hstack, %hmap, %hvs_v⟩,
     Ha_sl, Hmap, Hheap, Hcells⟩
  subst hoaux_eq hvs_v
  let b_1_panic : BackClosure EmptyE :=
    wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret xs)
  by_cases hneg : idx < 0
  · have hsem_eq :
        vecMutRefGetMutSem [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int idx)] =
          ITree.ret (.inr [b_1_panic, vecMutRefPipe0Back, vecMutRefPipe0Back]) := by
      dsimp only [vecMutRefGetMutSem, wrapFnToSemPanicNested, vecMutRefGetMutFn, vecMutRefGetMutCore]
      rw [hof]; simp only [hneg, ↓reduceIte]; erw [LeanDev.ITree.bind_ret]; rfl
    irevert Hwp; dsimp only [wpMWithFail]; erw [hsem_eq, wpWithFail_ret]; iintro HΨ
    ihave Hmut_v_back : (ℓ_v ↦mut[γt] .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
        (mkVecMutRefOwnAux γ_slots ptrs_buf)
        [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))])
        $$ [Ha_sl Hmap Hheap Hcells]
    · iapply (mutLoanTok_vecMutRef_intro hadt γt ℓ_v a_v ρ_v xs γ_slots ptrs_buf ptrs_r m
        hlen_r hstack hmap) $$ Haddr_v Ha_sl Hmap Hheap Hcells
    iapply LLBC.Iris.lwp_fupd; iapply LLBC.Iris.lwp_of_wp
    iapply (wp_vecMutRefGetMut_pl_body_neg hneg hidx hcond) $$ Hret_sz Hret_sl Hblocks
    iintro !>
    iapply (vecMutRefGetMut_panic_post hadt γt E hfd [[.ptr a_v], [.lit (.int idx)]] rfl
      Φ_fail Ψ_itree ℓ_v ρ_v xs idx γ_slots ptrs_buf)
      $$ Hmut_v_back HΨ
  · have hnonneg : 0 ≤ idx := by omega
    icases (pointsToSlice_triple_elim a_v (.own 1) _ _ _) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
    by_cases hoob : (xs.length : Int) ≤ idx
    · have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none (by omega)
      have hsem_eq :
          vecMutRefGetMutSem [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int idx)] =
            ITree.ret (.inr [b_1_panic, vecMutRefPipe0Back, vecMutRefPipe0Back]) := by
        dsimp only [vecMutRefGetMutSem, wrapFnToSemPanicNested, vecMutRefGetMutFn, vecMutRefGetMutCore]
        rw [hof]; simp only [hneg, ↓reduceIte, hnone]; erw [LeanDev.ITree.bind_ret]; rfl
      irevert Hwp; dsimp only [wpMWithFail]; erw [hsem_eq, wpWithFail_ret]; iintro HΨ
      iapply LLBC.Iris.lwp_fupd; iapply LLBC.Iris.lwp_of_wp
      iapply (wp_vecMutRefGetMut_pl_body_oob hnonneg hoob hv hidx hcond hlen)
        $$ Hret_sz Hret_sl Hblocks Ha2
      iintro Ha2 !>
      ihave Ha_sl_back : (a_v ↦slice [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))])
          $$ [Ha0 Ha1 Ha2]
      · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
      ihave Hmut_v_back : (ℓ_v ↦mut[γt] .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
          (mkVecMutRefOwnAux γ_slots ptrs_buf)
          [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))])
          $$ [Ha_sl_back Hmap Hheap Hcells]
      · iapply (mutLoanTok_vecMutRef_intro hadt γt ℓ_v a_v ρ_v xs γ_slots ptrs_buf ptrs_r m
          hlen_r hstack hmap) $$ Haddr_v Ha_sl_back Hmap Hheap Hcells
      iapply (vecMutRefGetMut_panic_post hadt γt E hfd [[.ptr a_v], [.lit (.int idx)]] rfl
        Φ_fail Ψ_itree ℓ_v ρ_v xs idx γ_slots ptrs_buf)
        $$ Hmut_v_back HΨ
    · have hlt : idx < (xs.length : Int) := by omega
      have hilt : idx.toNat < xs.length := by omega
      obtain ⟨x_cur, hx_get⟩ : ∃ x_cur, xs[idx.toNat]? = some x_cur := ⟨xs[idx.toNat], List.getElem?_eq_getElem hilt⟩
      have hptrs_lt : idx.toNat < ptrs_r.length := by omega
      obtain ⟨a_elem, ha_get⟩ : ∃ a_elem, ptrs_r[idx.toNat]? = some a_elem :=
        ⟨ptrs_r[idx.toNat], List.getElem?_eq_getElem hptrs_lt⟩
      rcases ptrs_buf with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
      · dsimp only [vecStackProp] at hstack; subst hstack; simp at hlen_r; omega
      · irevert Hheap; dsimp only [vecMutRefHeap]; iintro Hbad; iexfalso; iexact Hbad
      · irevert Hheap; dsimp only [vecMutRefHeap]
        iintro ⟨⟨%hcap_pos, %hle_cap⟩, Hbi_sz, Hbi_sl, %spare, %hlen_spare, Hbi_sp⟩
        icases (pointsToSlice_lookup_split bi idx.toNat ha_get) $$ Hbi_sl with ⟨Helem_ptr, Hbi_back⟩
        icases (slotCellsOwn_lookup_split hlen_r idx.toNat hx_get) $$ Hcells with ⟨%a_elem', %ha_get', Ha_elem, Hcells_k⟩
        have ha_eq : a_elem' = a_elem := Option.some.inj (ha_get'.symm.trans ha_get)
        subst a_elem'
        let b_1_main : BackClosure EmptyE :=
          wrapBackClosure [.int] [.adt "VecMutRef" (.list .int)] (fun x_new => .ret (xs.set idx.toNat x_new))
        have hsem_eq :
            vecMutRefGetMutSem [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int idx)] =
              ITree.ret (.inl (.lit (.int x_cur), [b_1_main, vecMutRefPipe0Back, vecMutRefPipe0Back])) := by
          dsimp only [vecMutRefGetMutSem, wrapFnToSemPanicNested, vecMutRefGetMutFn, vecMutRefGetMutCore]
          rw [hof]; simp [hneg, hx_get]; erw [LeanDev.ITree.bind_ret]; rfl
        irevert Hwp; dsimp only [wpMWithFail]; erw [hsem_eq, wpWithFail_ret]; iintro HΨ
        iapply LLBC.Iris.lwp_fupd; iapply LLBC.Iris.lwp_of_wp
        irevert Ha0 Ha2
        dsimp only [vecStackCell0, vecStackCell1]
        iintro Ha0 Ha2
        iapply (wp_vecMutRefGetMut_pl_body_ok hnonneg hlt hv hidx hcond hlen hbuf helem hret)
          $$ Hret_sz Hret_sl Hblocks Ha0 Ha2 Helem_ptr
        iintro Ha0 Ha2 Helem_ptr !>
        icases Hbi_back $$ Helem_ptr with Hbi_sl
        ihave Ha_sl_back : a_v ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]
            $$ [Ha0 Ha1 Ha2]
        · dsimp only [vecStackCell0, vecStackCell1]; iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
        imod (LLBC.Iris.loanAddrTok_alloc a_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        unfold funSpecPostNested
        have hflat : vecMutRefGetMutStub.isStage1aFlatSig = Bool.false := by decide
        have hnest2 : vecMutRefGetMutStub.isStage1bNested2Sig = Bool.true := by decide
        have hhas_mut : vecMutRefGetMutStub.hasNonStaticMutSignature = Bool.true := by decide
        dsimp only; rw [hflat, hnest2, hhas_mut]; simp only [Bool.false_eq_true, ↓reduceIte]
        let v_ret_llbc : LLBC.Val := .borrowMut ℓ_ret (.lit (.int x_cur))
        let hv_ret : DataVal := .lit (.int x_cur)
        iexists v_ret_llbc, hv_ret, [b_1_main, vecMutRefPipe0Back, vecMutRefPipe0Back], [],
          vecMutRefResBor γ_slots xs.length, vecMutRefResLoan, vecMutRefRemAbs γt γ_slots xs.length, vecMutRefOuterEdge,
          (fun _ => iprop(emp)), (fun _ _ => iprop(emp))
        isplitl []
        · ipureintro
          refine ⟨rfl, rfl, rfl, rfl, .mut rfl (.int x_cur), rfl, ?_, ?_, ?_, ?_⟩
          · dsimp only [v_ret_llbc, hv_ret]
            simp [llbcShrLeavesNested, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]
          · intro _ _ _ _ _; exact .rfl
          · intro ℓ v shr; iintro %h; isplitl [] <;> ipureintro <;> exact h
          · intro _ _ _ _; dsimp only [vecMutRefResLoan]; iintro _; isplitl [] <;> ipureintro <;> trivial
        isplitl [Ha_elem]
        · iapply (ownVal_borrowMut_intro' γt ℓ_ret a_elem (.lit (.int x_cur))) $$ Haddr_ret
          unfold LLBC.Iris.ownValCells
          dsimp only [PL.compileLit]
          iapply (PL.Iris.pointsToSlice_singleton a_elem (.own 1) (.lit (.int x_cur))).mp $$ Ha_elem
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        isplitl [HΨ]; · iexact HΨ
        · rw [show pairRegionsWithNestedBacks vecMutRefGetMutStub.regions
              (nestedInnerRegionsOf vecMutRefGetMutStub.regions (vecMutRefGetMutStub.params.map Prod.snd) vecMutRefGetMutStub.retTy)
              [b_1_main, vecMutRefPipe0Back, vecMutRefPipe0Back] =
              [(1, Bool.false, [b_1_main]), (0, Bool.true, [vecMutRefPipe0Back, vecMutRefPipe0Back])] from rfl]
          iapply bigSepL_cons.mpr
          isplitl [Ha_sl_back Hmap Hbi_sz Hbi_sl Hbi_sp Hcells_k]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [ConcreteAbsInterpOuterNestedG]
            isplit
            · iintro %hbad _ _; exfalso; exact Bool.false_ne_true hbad
            · iintro %loanHVs %nestedIns %Φ_p %Ψ %hlen_in Hwp_b Hmut_in _Hproj _Hshr _Hproj_shr
              have hloans1 : llbcLoansAt 1 vecMutRefGetMutStub.retTy v_ret_llbc = [(ℓ_ret, .int)] := rfl
              have hpmut1 : llbcMutProjSlotsAt 1 vecMutRefGetMutStub.retTy v_ret_llbc = [] := rfl
              rw [hloans1, hpmut1] at hlen_in ⊢
              rcases loanHVs with _ | ⟨hv_in, _ | _⟩ <;> try (simp at hlen_in; done)
              irevert Hmut_in
              dsimp only [List.length, List.take, absMutLoanInputsNested]
              simp only [isNestedMutSlot, LLBCSharp.Ty.hasBorrows, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              iintro ⟨⟨%v_ret_in, Hmut_ret, %hp_ret⟩, Hmut_rest⟩
              irevert Hmut_rest; dsimp only [List.drop]; iintro Hmut_rest
              icases (absMutLoanInputsNested_nil_elim γt nestedIns) $$ Hmut_rest with %hns
              subst hns
              cases hp_ret with
              | int x_new =>
                irevert Hmut_ret; dsimp only [id]; iintro Hmut_ret
                icases (mutLoanTok_int_elim γt ℓ_ret a_elem (.int x_new)) $$ Haddr_ret Hmut_ret with Ha_elem_new
                icases Hcells_k $$ %x_new Ha_elem_new with Hcells_new
                have hb1_ret : b_1_main [.lit (.int x_new)] =
                    ITree.ret [.adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs.set idx.toNat x_new))] := by
                  dsimp only [b_1_main]
                  rw [show ([DataVal.lit (.int x_new)] : List DataVal) = toDataTupleD [.int] x_new from rfl,
                    wrapBackClosure_toDataTupleD]
                  erw [LeanDev.ITree.bind_ret]; rfl
                irevert Hwp_b; dsimp only [wpMWithFail]; erw [hb1_ret, wpWithFail_ret]; iintro HΨ_b
                imod HΨ_b with HΨ_b'; imodintro
                have hbor1 : llbcBorrowsOutListAtNested 1 vecMutRefGetMutSig.toSymbolicStub.params
                    [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                      (mkVecMutRefOwnAux γ_slots [bi, cap])
                      [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                     .lit (.int idx)] = [(ℓ_v, .adt (vecMutRefSpec 0))] := rfl
                have hpmut_p1 : (vecMutRefGetMutSig.toSymbolicStub.params.zip
                    [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                      (mkVecMutRefOwnAux γ_slots [bi, cap])
                      [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                     .lit (.int idx)]).flatMap (fun q => llbcMutProjSlotsAt 1 q.1.2 q.2) = [] := rfl
                have hpshr_p1 : (vecMutRefGetMutSig.toSymbolicStub.params.zip
                    [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                      (mkVecMutRefOwnAux γ_slots [bi, cap])
                      [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                     .lit (.int idx)]).flatMap (fun q => adtShrSlotsAt 1 q.1.2 q.2) = [] := rfl
                have hchild1 : vecMutRefGetMutStub.outerChildDataTysAt 1 = [] := rfl
                have hwait1 : (nestedInnerRegionsOf vecMutRefGetMutSig.toSymbolicStub.regions
                    (vecMutRefGetMutSig.toSymbolicStub.params.map Prod.snd) vecMutRefGetMutSig.toSymbolicStub.retTy).filter
                    (fun ρ_in => (outerRegionsOfInnerTys (vecMutRefGetMutSig.toSymbolicStub.params.map Prod.snd)
                      vecMutRefGetMutSig.toSymbolicStub.retTy ρ_in).contains 1) = [0] := rfl
                rw [hbor1, hpmut_p1, hpshr_p1, hchild1, hwait1]
                iexists [.adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs.set idx.toNat x_new))]
                isplitl []; · ipureintro; rfl
                iframe HΨ_b'
                isplitl [Ha_sl_back Hmap Hbi_sz Hbi_sl Hbi_sp Hcells_new]
                · dsimp only [List.length_nil, List.length_cons, Nat.add_zero, List.take]
                  dsimp only [concreteAbsMutOutputsNested]
                  rw [show isNestedMutSlot (.adt (vecMutRefSpec 0)) = Bool.true from rfl]
                  simp only [↓reduceIte]
                  isplitl [Ha_sl_back Hmap Hbi_sz Hbi_sl Hbi_sp Hcells_new]
                  · let v_new : LLBC.Val :=
                      .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) (xs.set idx.toNat x_new))
                        (mkVecMutRefOwnAux γ_slots [bi, cap])
                        [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]
                    iexists v_new, []
                    isplitl [Ha_sl_back Hmap Hbi_sz Hbi_sl Hbi_sp Hcells_new]
                    · dsimp only [v_new]
                      irevert Ha_sl_back
                      rw [show xs.length = (xs.set idx.toNat x_new).length from List.length_set.symm]
                      iintro Ha_sl_back
                      iapply (mutLoanTok_vecMutRef_intro hadt γt ℓ_v a_v ρ_v (xs.set idx.toNat x_new)
                        γ_slots [bi, cap] ptrs_r m (by simp [hlen_r]) hstack hmap) $$
                        Haddr_v Ha_sl_back Hmap [Hbi_sz Hbi_sl Hbi_sp] Hcells_new
                      dsimp only [vecMutRefHeap]
                      isplitl []; · ipureintro; exact ⟨hcap_pos, by simp [hle_cap]⟩
                      iframe Hbi_sz Hbi_sl; iexists spare; isplitl []; · ipureintro; simp [hlen_spare]
                      · iexact Hbi_sp
                    isplitl []; · dsimp only [symRawShrTokBag]; ipureintro; trivial
                    isplitl []; · dsimp only [vecMutRefResBor, vecMutRefValKey?, v_new]; ipureintro; simp [List.length_set]
                    · ipureintro; refine ⟨?_, ?_⟩
                      · exact .adt (.mk rfl .nil) (LLBC.toModelVal_hasTy _ _) rfl
                          (fun h => False.elim (Bool.false_ne_true (h.symm.trans (show (vecMutRefSpec 0).hasBorrows = true from rfl))))
                      · simp [symShrLeaves]
                  · ipureintro; trivial
                isplitl []; · dsimp only [List.length_cons, List.length_nil, List.take, List.drop, concreteProjMut]; ipureintro; trivial
                isplitl []; · simp only [absNestedLoanResiduals, isNestedMutSlot, LLBCSharp.Ty.hasBorrows, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
                isplitl []; · iapply bigSepL_singleton.mpr; dsimp only [vecMutRefOuterEdge]; ipureintro; trivial
                isplitl []; · iapply bigSepL_singleton.mpr; ipureintro; trivial
                isplitl []; · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
                · dsimp only [concreteProjShr]; ipureintro; trivial
          · iapply bigSepL_singleton.mpr
            simp only [↓reduceIte]
            isplitl []
            · have hp0 : llbcNestedPendingLoansListAt 0 vecMutRefGetMutSig.toSymbolicStub.params
                  [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                    (mkVecMutRefOwnAux γ_slots [bi, cap])
                    [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                   .lit (.int idx)] = [(ℓ_v, .adt (vecMutRefSpec 0))] := rfl
              rw [hp0,
                show List.map (fun ρ' => (ρ', (vecMutRefGetMutStub.outerChildDataTysAt ρ').length))
                    (List.filter (fun ρ' => vecMutRefGetMutSig.toSymbolicStub.regions.contains ρ')
                      (outerRegionsOfInnerTys (List.map Prod.snd vecMutRefGetMutSig.toSymbolicStub.params)
                        vecMutRefGetMutSig.toSymbolicStub.retTy 0)) = [(1, 0)] from rfl,
                show llbcNestedPendingBorrowsAt 0 vecMutRefGetMutSig.toSymbolicStub.retTy v_ret_llbc = [] from rfl,
                show (vecMutRefGetMutStub.remSlotTysFor 0).length = 1 from rfl,
                show (!vecMutRefGetMutSig.toSymbolicStub.emitBack && !Bool.true) = Bool.false from rfl]
              iapply (vecMutRef_pipe0_sound hadt γt E γ_slots xs.length ℓ_v)
            · have hloans0 : llbcLoansAt 0 vecMutRefGetMutSig.toSymbolicStub.retTy v_ret_llbc = [] := rfl
              have hpmut_r0 : llbcMutProjSlotsAt 0 vecMutRefGetMutSig.toSymbolicStub.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt 0 vecMutRefGetMutSig.toSymbolicStub.retTy v_ret_llbc = [] := rfl
              have hpshr_r0 : adtShrSlotsAt 0 vecMutRefGetMutSig.toSymbolicStub.retTy v_ret_llbc ++
                  llbcNestedAdtShrSlotsAt 0 vecMutRefGetMutSig.toSymbolicStub.retTy v_ret_llbc = [] := rfl
              have hbor0 : llbcBorrowsOutListAtNested 0 vecMutRefGetMutSig.toSymbolicStub.params
                  [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                    (mkVecMutRefOwnAux γ_slots [bi, cap])
                    [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                   .lit (.int idx)] = [] := rfl
              have hpmut_m0 : (vecMutRefGetMutSig.toSymbolicStub.params.zip
                  [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                    (mkVecMutRefOwnAux γ_slots [bi, cap])
                    [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                   .lit (.int idx)]).flatMap (fun q => llbcMutProjSlotsAt 0 q.1.2 q.2) ++
                  (vecMutRefGetMutSig.toSymbolicStub.params.zip
                  [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                    (mkVecMutRefOwnAux γ_slots [bi, cap])
                    [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                   .lit (.int idx)]).flatMap (fun q => llbcNestedParamMutSlotsAt 0 q.1.2 q.2) =
                  [(.adt (vecMutRefSpec 0), .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                    (mkVecMutRefOwnAux γ_slots [bi, cap])
                    [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))])] := rfl
              have hpshr0 : (vecMutRefGetMutSig.toSymbolicStub.params.zip
                  [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                    (mkVecMutRefOwnAux γ_slots [bi, cap])
                    [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]),
                   .lit (.int idx)]).flatMap
                  (fun q => adtShrSlotsAt 0 q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt 0 q.1.2 q.2) =
                  [(.adt (vecMutRefSpec 0), .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                    (mkVecMutRefOwnAux γ_slots [bi, cap])
                    [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))])] := rfl
              rw [hloans0, hpmut_r0, hpshr_r0,
                show (vecMutRefGetMutStub.remSlotTysFor 0).length = 1 from rfl,
                hbor0, hpmut_m0, hpshr0,
                show shrTokAt 0 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] from rfl,
                show (!vecMutRefGetMutSig.toSymbolicStub.emitBack && !Bool.true) = Bool.false from rfl]
              iapply (vecMutRef_main0_id_sound hadt γt E ρ_v xs γ_slots [bi, cap]
                [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))])
      · irevert Hheap; dsimp only [vecMutRefHeap]; iintro Hbad; iexfalso; iexact Hbad

private theorem vecMutRefPush_post {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) {prog : LLBCSharp.Prog}
    {fnName : FunName} (hfd : prog.findFun? fnName = some vecMutRefPushStub)
    (arg_pls : List PL.PLVal) (hlen_pls : arg_pls.length = vecMutRefPushStub.params.length)
    (Φ_fail : FailPost GF) (Ψ_itree : FnOutcome EmptyE → IProp GF)
    (ℓ_v ℓ_r : LLBC.Loan) (a_v a_r : PL.Addr) (ρ_v : RegionVar)
    (xs : List Int) (x_init : Int)
    (γ_slots : _root_.Iris.GName) (ptrs_buf ptrs_buf' : List PL.BlockId)
    (ptrs_r : List PL.Addr) (m' : NatMapF PL.Addr)
    (hlen_r : ptrs_r.length = xs.length)
    (hstack' : vecStackProp (ptrs_r ++ [a_r]) ptrs_buf')
    (hmap' : MapMatchesPtrs m' (ptrs_r ++ [a_r])) :
    ⊢@{IProp GF}
      (ℓ_v ↦addr a_v) -∗ (ℓ_r ↦addr a_r) -∗
      (a_v ↦slice [vecStackCell0 ptrs_buf', vecStackCell1 ptrs_buf', .lit (.int ((xs.length + 1 : Nat) : Int))]) -∗
      (γ_slots ↪●MAP m') -∗
      vecMutRefHeap 1 (ptrs_r ++ [a_r]) ptrs_buf' -∗
      slotCellsOwn (ptrs_r ++ [a_r]) (xs ++ [x_init]) -∗
      (γ_slots ↪◯MAP[xs.length]{.own 1} a_r) -∗
      (|={E}=> Ψ_itree (.inl (.lit .unit,
        [wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret (xs ++ [x_init])),
         vecMutRefPipe0Back,
         wrapBackClosure [.adt "VecMutRef" (.list .int)] [.int, .adt "VecMutRef" (.list .int)]
           (fun xs_after =>
             match xs_after[xs.length]? with
             | some x_fin => .ret (x_fin, xs_after.take xs.length)
             | none => ITree.ub)]))) -∗
      |={E}=> funSpecPostNested γt E
        ⟨fnName, vecMutRefPushStub, hfd, arg_pls,
          [.borrowMut ℓ_v (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf)
             [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]),
           .borrowMut ℓ_r (.lit (.int x_init))],
          [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int x_init)],
          [], hlen_pls, Φ_fail, Ψ_itree⟩
        (.val [.lit .unit]) := by
  let v_vec_in : LLBC.Val :=
    .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf)
      [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))]
  let b_1_main : BackClosure EmptyE :=
    wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret (xs ++ [x_init]))
  let b_0_main : BackClosure EmptyE :=
    wrapBackClosure [.adt "VecMutRef" (.list .int)] [.int, .adt "VecMutRef" (.list .int)]
      (fun xs_after =>
        match xs_after[xs.length]? with
        | some x_fin => .ret (x_fin, xs_after.take xs.length)
        | none => ITree.ub)
  iintro #Haddr_v #Haddr_r Ha_sl' Hmap' Hheap' Hcells' Hfrag HΨ
  imodintro
  unfold funSpecPostNested
  have hflat : vecMutRefPushStub.isStage1aFlatSig = Bool.false := by decide
  have hnest2 : vecMutRefPushStub.isStage1bNested2Sig = Bool.true := by decide
  have hhas_mut : vecMutRefPushStub.hasNonStaticMutSignature = Bool.true := by decide
  dsimp only; rw [hflat, hnest2, hhas_mut]; simp only [Bool.false_eq_true, ↓reduceIte]
  iexists .lit .unit, .lit .unit, [b_1_main, vecMutRefPipe0Back, b_0_main], [],
    vecMutRefResBor γ_slots (xs.length + 1), vecMutRefResLoan, vecMutRefRemAbs γt γ_slots (xs.length + 1), vecMutRefOuterEdge,
    (fun _ => iprop(emp)), (fun _ _ => iprop(emp))
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, ?_, ?_, ?_, ?_⟩
    · simp [llbcShrLeavesNested, vecMutRefPushSig]
    · intro _ _ _ _ _; exact .rfl
    · intro ℓ v shr; iintro %h; isplitl [] <;> ipureintro <;> exact h
    · intro _ _ _ _; dsimp only [vecMutRefResLoan]; iintro _; isplitl [] <;> ipureintro <;> trivial
  isplitl []
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl [] <;> ipureintro <;> trivial
  isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]; · iexact HΨ
  · rw [show pairRegionsWithNestedBacks vecMutRefPushStub.regions
        (nestedInnerRegionsOf vecMutRefPushStub.regions (vecMutRefPushStub.params.map Prod.snd) vecMutRefPushStub.retTy)
        [b_1_main, vecMutRefPipe0Back, b_0_main] =
        [(1, Bool.false, [b_1_main]), (0, Bool.true, [vecMutRefPipe0Back, b_0_main])] from rfl]
    iapply bigSepL_cons.mpr
    isplitl [Ha_sl' Hmap' Hheap' Hcells']
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [ConcreteAbsInterpOuterNestedG]
      isplit
      · iintro %hbad _ _; exfalso; exact Bool.false_ne_true hbad
      · iintro %loanHVs %nestedIns %Φ_p %Ψ %hlen_in Hwp_b Hmut_in _Hproj _Hshr _Hproj_shr
        have hloans1 : llbcLoansAt 1 vecMutRefPushStub.retTy (.lit .unit) = [] := rfl
        have hpmut1 : llbcMutProjSlotsAt 1 vecMutRefPushStub.retTy (.lit .unit) = [] := rfl
        rw [hloans1, hpmut1] at hlen_in ⊢
        rcases loanHVs with _ | _ <;> try (simp at hlen_in; done)
        irevert Hmut_in; dsimp only [List.length_nil, List.take_zero]; iintro Hmut_in
        icases (absMutLoanInputsNested_nil_elim γt nestedIns) $$ Hmut_in with %hns
        subst hns
        have hb1_ret : b_1_main [] = ITree.ret [.adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs ++ [x_init]))] := by
          dsimp only [b_1_main]
          rw [show ([] : List DataVal) = toDataTupleD [] () from rfl, wrapBackClosure_toDataTupleD]
          erw [LeanDev.ITree.bind_ret]; rfl
        irevert Hwp_b; dsimp only [wpMWithFail]; erw [hb1_ret, wpWithFail_ret]; iintro HΨ_b
        imod HΨ_b with HΨ_b'; imodintro
        have hbor1 : llbcBorrowsOutListAtNested 1 vecMutRefPushStub.params
            [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))] = [(ℓ_v, .adt (vecMutRefSpec 0))] := rfl
        have hpmut_p1 : (vecMutRefPushStub.params.zip [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))]).flatMap
            (fun q => llbcMutProjSlotsAt 1 q.1.2 q.2) = [] := rfl
        have hpshr_p1 : (vecMutRefPushStub.params.zip [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))]).flatMap
            (fun q => adtShrSlotsAt 1 q.1.2 q.2) = [] := rfl
        have hchild1 : vecMutRefPushStub.outerChildDataTysAt 1 = [] := rfl
        have hwait1 : (nestedInnerRegionsOf vecMutRefPushStub.regions
            (vecMutRefPushStub.params.map Prod.snd) vecMutRefPushStub.retTy).filter
            (fun ρ_in => (outerRegionsOfInnerTys (vecMutRefPushStub.params.map Prod.snd)
              vecMutRefPushStub.retTy ρ_in).contains 1) = [0] := rfl
        rw [hbor1, hpmut_p1, hpshr_p1, hchild1, hwait1]
        iexists [.adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs ++ [x_init]))]
        isplitl []; · ipureintro; rfl
        iframe HΨ_b'
        isplitl [Ha_sl' Hmap' Hheap' Hcells']
        · dsimp only [List.length_nil, List.length_cons, Nat.add_zero, List.take, concreteAbsMutOutputsNested]
          rw [show isNestedMutSlot (.adt (vecMutRefSpec 0)) = Bool.true from rfl]
          simp only [↓reduceIte]
          isplitl [Ha_sl' Hmap' Hheap' Hcells']
          · let v_new : LLBC.Val :=
              .adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) (xs ++ [x_init]))
                (mkVecMutRefOwnAux γ_slots ptrs_buf')
                [vecStackCell0 ptrs_buf', vecStackCell1 ptrs_buf', .lit (.int ((xs.length + 1 : Nat) : Int))]
            iexists v_new, []
            isplitl [Ha_sl' Hmap' Hheap' Hcells']
            · dsimp only [v_new]
              irevert Ha_sl'
              rw [show (xs.length + 1 : Nat) = (xs ++ [x_init]).length from by simp]
              iintro Ha_sl'
              iapply (mutLoanTok_vecMutRef_intro hadt γt ℓ_v a_v ρ_v (xs ++ [x_init]) γ_slots ptrs_buf'
                (ptrs_r ++ [a_r]) m' (by simp [hlen_r]) hstack' hmap') $$ Haddr_v Ha_sl' Hmap' Hheap' Hcells'
            isplitl []; · dsimp only [symRawShrTokBag]; ipureintro; trivial
            isplitl []; · dsimp only [vecMutRefResBor, vecMutRefValKey?, v_new]; ipureintro; simp
            · ipureintro; refine ⟨?_, ?_⟩
              · exact .adt (.mk rfl .nil) (LLBC.toModelVal_hasTy _ _) rfl
                  (fun h => False.elim (Bool.false_ne_true (h.symm.trans (show (vecMutRefSpec 0).hasBorrows = true from rfl))))
              · simp [symShrLeaves]
          · ipureintro; trivial
        isplitl []; · dsimp only [List.length_cons, List.length_nil, List.take, List.drop, concreteProjMut]; ipureintro; trivial
        isplitl []; · dsimp only [List.length_nil, List.take_zero, absNestedLoanResiduals]; ipureintro; trivial
        isplitl []; · iapply bigSepL_singleton.mpr; dsimp only [vecMutRefOuterEdge]; ipureintro; trivial
        isplitl []; · iapply bigSepL_singleton.mpr; ipureintro; trivial
        isplitl []; · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
        · dsimp only [concreteProjShr]; ipureintro; trivial
    · iapply bigSepL_singleton.mpr
      simp only [↓reduceIte]
      isplitl []
      · have hp0 : llbcNestedPendingLoansListAt 0 vecMutRefPushSig.toSymbolicStub.params
            [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))] =
            [(ℓ_v, .adt (vecMutRefSpec 0))] := rfl
        rw [hp0,
          show List.map (fun ρ' => (ρ', (vecMutRefPushStub.outerChildDataTysAt ρ').length))
              (List.filter (fun ρ' => vecMutRefPushSig.toSymbolicStub.regions.contains ρ')
                (outerRegionsOfInnerTys (List.map Prod.snd vecMutRefPushSig.toSymbolicStub.params)
                  vecMutRefPushSig.toSymbolicStub.retTy 0)) = [(1, 0)] from rfl,
          show llbcNestedPendingBorrowsAt 0 vecMutRefPushSig.toSymbolicStub.retTy (.lit .unit) = [] from rfl,
          show (vecMutRefPushStub.remSlotTysFor 0).length = 1 from rfl,
          show Bool.not vecMutRefPushSig.toSymbolicStub.emitBack = Bool.false from rfl]
        iapply (vecMutRef_pipe0_sound hadt γt E γ_slots (xs.length + 1) ℓ_v)
      · dsimp only [ConcreteAbsInterpMainNestedG]
        isplit
        · iintro %hbad _ _; exfalso; exact Bool.false_ne_true hbad
        · iintro %mainIns %Φ_m %Ψ %hlen_m Hwp_m _Hloans _Hproj Hrem _Hrem_shr _Hshr _Hproj_shr
          have hpmut_m0 : (vecMutRefPushSig.toSymbolicStub.params.zip [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))]).flatMap
              (fun q => llbcMutProjSlotsAt 0 q.1.2 q.2) ++
              (vecMutRefPushSig.toSymbolicStub.params.zip [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))]).flatMap
              (fun q => llbcNestedParamMutSlotsAt 0 q.1.2 q.2) =
              [(.adt (vecMutRefSpec 0), v_vec_in)] := rfl
          have hrem1 : vecMutRefPushStub.remSlotTysFor 0 = [.adt "VecMutRef" (.list .int)] := rfl
          have hloans0 : llbcLoansAt 0 vecMutRefPushSig.toSymbolicStub.retTy (.lit .unit) = [] := rfl
          have hpmut_r0 : llbcMutProjSlotsAt 0 vecMutRefPushSig.toSymbolicStub.retTy (.lit .unit) ++
              llbcNestedRetMutProjSlotsAt 0 vecMutRefPushSig.toSymbolicStub.retTy (.lit .unit) = [] := rfl
          rw [hloans0, hpmut_r0] at hlen_m ⊢
          rw [hrem1] at hlen_m
          rcases mainIns with _ | ⟨hv_m, _ | _⟩ <;> try (simp at hlen_m; done)
          irevert Hrem
          dsimp only [List.length_nil, Nat.zero_add, List.drop, vecMutRefRemAbs]
          iintro Hrem
          icases (vecMutRefAdtProj_elim_val γt (.prod (.nat γ_slots) (.nat (xs.length + 1))) hv_m) $$ Hrem with
            ⟨%xs_after, %hxs_after_eq, Hrem⟩
          subst hxs_after_eq
          irevert Hrem
          simp only [vecMutRefAdtProj, LLBC.ofModelVal_toModelVal]
          iintro ⟨%ptrs_after, %m_after, ⟨%hlen_after, %hpafter_len, %hmap_after⟩, Hmap_after, Hcells_after⟩
          icases (_root_.Iris.ghost_map_lookup (H := NatMapF)) $$ Hmap_after Hfrag with %hlook
          have hpafter_get : ptrs_after[xs.length]? = some a_r := (hmap_after xs.length a_r).mp hlook
          icases (slotCellsOwn_take_snoc hpafter_len hlen_after) $$ Hcells_after with
            ⟨%a_snoc, %x_fin, ⟨%hpafter_snoc, %hx_after_get⟩, Ha_fin, Hcells_take⟩
          have ha_eq : a_snoc = a_r := Option.some.inj (hpafter_snoc.symm.trans hpafter_get)
          subst a_snoc
          imod (_root_.Iris.ghost_map_delete (H := NatMapF) xs.length a_r) $$ Hmap_after Hfrag with Hmap_take
          have hmap_take : MapMatchesPtrs (PartialMap.delete m_after xs.length) (ptrs_after.take xs.length) :=
            mapMatchesPtrs_delete_last hmap_after hpafter_len
          have hm_ret : b_0_main [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_after)] =
              ITree.ret [.lit (.int x_fin), .adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs_after.take xs.length))] := by
            dsimp only [b_0_main]
            rw [show ([DataVal.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs_after)] : List DataVal) =
                toDataTupleD [.adt "VecMutRef" (.list .int)] xs_after from rfl, wrapBackClosure_toDataTupleD]
            simp only [hx_after_get]
            erw [LeanDev.ITree.bind_ret]; rfl
          irevert Hwp_m; dsimp only [wpMWithFail]; erw [hm_ret, wpWithFail_ret]; iintro HΨ_m
          imod HΨ_m with HΨ_m'; imodintro
          have hbor0 : llbcBorrowsOutListAtNested 0 vecMutRefPushSig.toSymbolicStub.params
              [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))] = [(ℓ_r, .int)] := rfl
          rw [hbor0, hpmut_m0]
          iexists [.lit (.int x_fin), .adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs_after.take xs.length))]
          isplitl []; · ipureintro; rfl
          iframe HΨ_m'
          isplitl [Ha_fin]
          · dsimp only [List.length_cons, List.length_nil, List.take, concreteAbsMutOutputs]
            isplitl [Ha_fin]
            · iexists .lit (.int x_fin)
              isplitl [Ha_fin]
              · iapply (mutLoanTok_int_intro γt ℓ_r a_r x_fin) $$ Haddr_r Ha_fin
              · ipureintro; exact .int x_fin
            · ipureintro; trivial
          isplitl [Hmap_take Hcells_take]
          · dsimp only [List.length_cons, List.length_nil, List.drop, concreteProjMut, v_vec_in]
            rw [show ProjResMut γt [0] (.adt (vecMutRefSpec 0))
                (.adt (vecMutRefSpec ρ_v) (LLBC.toModelVal (.list .int) xs)
                  (mkVecMutRefOwnAux γ_slots ptrs_buf)
                  [vecStackCell0 ptrs_buf, vecStackCell1 ptrs_buf, .lit (.int (xs.length : Int))])
                (.adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs_after.take xs.length))) =
                iprop(⌜LLBC.AdtSpec.EqUpToRegions (vecMutRefSpec ρ_v) (vecMutRefSpec 0)⌝ ∗
                  adtMutProjList γt [0] (vecMutRefSpec 0)
                    (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec ρ_v))
                    (LLBC.Iris.SemAdtEntry.projKeyOf
                      (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) (vecMutRefSpec ρ_v))
                      (LLBC.toModelVal (.list .int) xs) (mkVecMutRefOwnAux γ_slots ptrs_buf))
                    (.adt "VecMutRef" (LLBC.toModelVal (.list .int) (xs_after.take xs.length)))) from rfl]
            rw [hadt ρ_v]
            dsimp only [vecMutRefSemAdtEntry, adtMutProjList]
            rw [adtMutBackIdxs_vecMutRef, show peelAdtGB [0] _ = some [(0, _)] from rfl, vecMutRefProjKeyOf_own]
            isplitl [Hmap_take Hcells_take]
            · isplitl []; · ipureintro; exact .mk rfl .nil
              iapply bigSepL_singleton.mpr
              simp only [vecMutRefAdtProj, LLBC.ofModelVal_toModelVal]
              iexists ptrs_after.take xs.length, PartialMap.delete m_after xs.length
              isplitl []; · ipureintro; exact ⟨by simp [List.length_take, hlen_after], by simp [List.length_take, hpafter_len], hmap_take⟩
              iframe Hmap_take Hcells_take
            · ipureintro; trivial
          isplitl []; · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
          · have hpshr0 : (vecMutRefPushSig.toSymbolicStub.params.zip [.borrowMut ℓ_v v_vec_in, .borrowMut ℓ_r (.lit (.int x_init))]).flatMap
                (fun q => adtShrSlotsAt 0 q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt 0 q.1.2 q.2) =
                [(.adt (vecMutRefSpec 0), v_vec_in)] := rfl
            have hpshr_r0 : adtShrSlotsAt 0 vecMutRefPushStub.retTy (.lit .unit) ++
                llbcNestedAdtShrSlotsAt 0 vecMutRefPushStub.retTy (.lit .unit) = [] := rfl
            rw [hpshr0]
            dsimp only [concreteProjShr]
            simp only [ProjResShr_adt, adtShrBackIdxs_vecMutRef, List.isEmpty_nil, ↓reduceIte]
            isplitl [] <;> ipureintro <;> trivial

/-- Stage 1b nested soundness for `vec_mut_ref_push`. -/
theorem vecMutRefPush_funSpecNested {hlc : HasLC} (st : Iris.Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [VecMutRefGpreS GF]
    (hadt : HasVecMutRefAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    [HasMagicSpecs GF EmptyE]
    (γt : LLBC.ThreadId) (E : CoPset) {prog : LLBCSharp.Prog} {fnEnv : FnEnv EmptyE}
    (hfind_sem : fnEnv "vec_mut_ref_push" = some vecMutRefPushSem)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := EmptyE) prog)
    (hi_fn : i.fnName = "vec_mut_ref_push") (hi_fd : i.fd = vecMutRefPushStub)
    (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId)
    (hlen_p : paramBlocks.length = i.arg_pls.length)
    (hlen_l : localBlocks'.length = vecMutRefPushPLDecl.locals.length)
    (hcallerEnv : ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (vecMutRefPushPLDecl.params.zip paramBlocks ++
          (vecMutRefPushPLDecl.retVar, retBlock) ::
            (vecMutRefPushPLDecl.locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreNested γt E fnEnv i -∗
      (retBlock ↦sz vecMutRefPushPLDecl.retSz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate vecMutRefPushPLDecl.retSz .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip (vecMutRefPushPLDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock vecMutRefPushPLDecl.retSz
          (PL.Iris.toRuntimeStmt calleeEnv vecMutRefPushPLDecl.body))
        st E (funSpecPostNested γt E i) := by
  unfold funSpecPreNested
  iintro ⟨%f_sem, %hmeta, Hargs, _Hshr, Hwp⟩ Hret_sz Hret_sl Hblocks
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _, htm_args, hshr_match⟩
  rw [hi_fn, hfind_sem] at hfn_eq; cases hfn_eq
  have hlen_pls2 : i.arg_pls.length = 2 := by have h := i.hlen_pls; rw [hi_fd] at h; exact h
  have hlen_llbc2 : i.arg_llbcs.length = 2 := by rw [hi_fd] at hlen_llbc; exact hlen_llbc
  have hlen_hvs2 : i.arg_hvs.length = 2 := by rw [hi_fd] at hlen_hvs; exact hlen_hvs
  rcases i with ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_fail, Ψ_itree⟩
  dsimp only at hi_fn hi_fd hlen_pls2 hlen_llbc2 hlen_hvs2 htm_args hlen_p ⊢
  subst hi_fd
  rcases arg_pls with _ | ⟨vs_v_pl, _ | ⟨vs_r_pl, _ | _⟩⟩ <;> try (simp at hlen_pls2; done)
  rcases arg_llbcs with _ | ⟨v_v_llbc, _ | ⟨v_r_llbc, _ | _⟩⟩ <;> try (simp at hlen_llbc2; done)
  rcases arg_hvs with _ | ⟨hv_v, _ | ⟨hv_r, _ | _⟩⟩ <;> try (simp at hlen_hvs2; done)
  rcases paramBlocks with _ | ⟨b_v, _ | ⟨b_r, _ | _⟩⟩ <;> try (simp at hlen_p; done)
  rcases localBlocks' with _ | ⟨b_buf, _ | ⟨b_cap, _ | ⟨b_len, _ | ⟨b_cond, _ | ⟨b_newCap, _ |
    ⟨b_newBuf, _ | ⟨b_i, _ | ⟨b_srcPtr, _ | ⟨b_dstPtr, _ | ⟨b_val, _ | ⟨b_elemPtr, _ |
    ⟨b_newLen, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [vecMutRefPushPLDecl] at hlen_l; done)
  have htm_v : TyMatchesLLBC (.refMut 1 (.adt (vecMutRefSpec 0))) v_v_llbc hv_v := by
    cases htm_args with | cons h _ => exact h
  have htm_r : TyMatchesLLBC (.refMut 0 .int) v_r_llbc hv_r := by
    cases htm_args with | cons _ htl => cases htl with | cons h _ => exact h
  obtain ⟨ℓ_v, ρ_v, xs, ownAux_v, vs_v, rfl, rfl, _⟩ := tyMatchesLLBC_refMut_vecMutRef_inv htm_v
  obtain ⟨ℓ_r, x_init, rfl, rfl⟩ := tyMatchesLLBC_refMut_int_inv htm_r
  have hshr_nil : shrArgs = [] := ShrTokMatch.nil_iff.mp hshr_match
  subst hshr_nil
  irevert Hargs; dsimp only [List.zip, List.zipWith]; iintro Hargs
  icases bigSepL_cons.mp $$ Hargs with ⟨⟨%_, Hown_v⟩, Hargs_rest⟩
  icases bigSepL_singleton.mp $$ Hargs_rest with ⟨%_, Hown_r⟩
  icases (ownVal_borrowMut_elim' γt ℓ_v _ vs_v_pl) $$ Hown_v with ⟨%a_v, #Haddr_v, %hvs_v_pl, Hmut_v⟩
  icases (ownVal_borrowMut_elim' γt ℓ_r _ vs_r_pl) $$ Hown_r with ⟨%a_r, #Haddr_r, %hvs_r_pl, Hmut_r⟩
  subst hvs_v_pl hvs_r_pl
  icases (mutLoanTok_vecMutRef_elim hadt γt ℓ_v a_v ρ_v xs ownAux_v vs_v) $$ Haddr_v Hmut_v with
    ⟨%γ_slots, %ptrs_buf, %ptrs_r, %m, ⟨%hoaux_eq, %hlen_r, %hstack, %hmap, %hvs_v⟩,
     Ha_sl, Hmap, Hheap, Hcells⟩
  icases (mutLoanTok_int_elim γt ℓ_r a_r (.int x_init)) $$ Haddr_r Hmut_r with Ha_r
  subst hoaux_eq hvs_v
  have hv : calleeEnv "v" = some b_v := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hr : calleeEnv "r" = some b_r := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hbuf : calleeEnv "buf" = some b_buf := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hcap : calleeEnv "cap" = some b_cap := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hlen : calleeEnv "len" = some b_len := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hcond : calleeEnv "cond" = some b_cond := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hnC : calleeEnv "new_cap" = some b_newCap := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hnbuf : calleeEnv "new_buf" = some b_newBuf := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hi : calleeEnv "i" = some b_i := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hsrc : calleeEnv "src_ptr" = some b_srcPtr := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hdst : calleeEnv "dst_ptr" = some b_dstPtr := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hval : calleeEnv "val" = some b_val := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have helem : calleeEnv "elem_ptr" = some b_elemPtr := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hnl : calleeEnv "new_len" = some b_newLen := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  have hret : calleeEnv "ret" = some retBlock := by rw [hcallerEnv]; simp [vecMutRefPushPLDecl, PL.lookupVarBlock]
  irevert Hret_sz Hret_sl Hblocks
  rw [show vecMutRefPushPLDecl.retSz = 1 from rfl,
      show vecMutRefPushPLDecl.locals = [("buf", 1), ("cap", 1), ("len", 1), ("cond", 1), ("new_cap", 1),
        ("new_buf", 1), ("i", 1), ("src_ptr", 1), ("dst_ptr", 1), ("val", 1), ("elem_ptr", 1), ("new_len", 1)] from rfl]
  simp only [List.zipWith, List.cons_append, List.nil_append, List.map, List.replicate]
  iintro Hret_sz Hret_sl Hblocks
  let b_1_main : BackClosure EmptyE :=
    wrapBackClosure [] [.adt "VecMutRef" (.list .int)] (fun _ => .ret (xs ++ [x_init]))
  let b_0_main : BackClosure EmptyE :=
    wrapBackClosure [.adt "VecMutRef" (.list .int)] [.int, .adt "VecMutRef" (.list .int)]
      (fun xs_after =>
        match xs_after[xs.length]? with
        | some x_fin => .ret (x_fin, xs_after.take xs.length)
        | none => ITree.ub)
  have hsem_eq :
      vecMutRefPushSem [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int x_init)] =
        ITree.ret (.inl (.lit .unit, [b_1_main, vecMutRefPipe0Back, b_0_main])) := by
    dsimp only [vecMutRefPushSem, wrapFnToSemNested, vecMutRefPushFn, vecMutRefPushCore]
    have hof : ofDataTuple (vecMutRefPushStub.params.map Prod.snd)
        [.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs), .lit (.int x_init)] = some (xs, x_init) := by
      have h1 : ofDataVal (.refMut 1 (.adt (vecMutRefSpec 0)))
          (.adt "VecMutRef" (LLBC.toModelVal (.list .int) xs)) = some xs := by
        dsimp only [ofDataVal, ofDataValD]
        have hcond : ((vecMutRefSpec 0).name == "VecMutRef") = true := rfl
        rw [hcond]
        exact LLBC.ofModelVal_toModelVal (.list .int) xs
      dsimp only [vecMutRefPushStub, withRemSlotTys, vecMutRefPushSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, List.map, ofDataTuple, fromDataTupleD]
      rw [h1]; rfl
    rw [hof]
    dsimp only [vecMutRefPushStub, withRemSlotTys, vecMutRefPushSig, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, vecMutRefSpec]
    erw [LeanDev.ITree.bind_ret]; rfl
  irevert Hwp; dsimp only [wpMWithFail]; erw [hsem_eq, wpWithFail_ret]; iintro HΨ
  iapply LLBC.Iris.lwp_fupd
  iapply LLBC.Iris.fupd_lwp
  imod (_root_.Iris.ghost_map_insert (H := NatMapF) xs.length a_r
      (by rw [← hlen_r]; exact mapMatchesPtrs_none_at_len hmap)) $$ Hmap with ⟨Hmap', Hfrag⟩
  have hmap' : MapMatchesPtrs (PartialMap.insert m xs.length a_r) (ptrs_r ++ [a_r]) := by
    rw [← hlen_r]; exact mapMatchesPtrs_insert a_r hmap
  ihave Hcells' : slotCellsOwn (ptrs_r ++ [a_r]) (xs ++ [x_init]) $$ [Hcells Ha_r]
  · iapply (slotCellsOwn_append hlen_r a_r x_init); iframe Hcells Ha_r
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  rcases ptrs_buf with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · dsimp only [vecStackProp] at hstack; subst hstack
    have hnil_len : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen_r.symm)
    subst hnil_len
    ihave Ha_sl0 : (a_v ↦slice [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) $$ [Ha_sl]
    · dsimp only [vecStackCell0, vecStackCell1, List.length_nil]; iexact Ha_sl
    iapply (wp_vecMutRefPush_pl_body_nil hv hr hbuf hcap hlen hcond hnbuf helem hnl hret)
      $$ Hret_sz Hret_sl Hblocks Ha_sl0
    iintro %bi_new Hbi_sz Hbi_c Ha_sl' !>
    ihave Hbi_sl : (⟨bi_new, 0⟩ ↦slice vecMutRefCells ([] ++ [a_r])) $$ [Hbi_c]
    · simp only [List.nil_append, vecMutRefCells, List.map]
      iapply (PL.Iris.pointsToSlice_singleton ⟨bi_new, 0⟩ (.own 1) (.ptr a_r)).mpr $$ Hbi_c
    ihave Hheap' : vecMutRefHeap 1 ([] ++ [a_r]) [bi_new, 1] $$ [Hbi_sz Hbi_sl]
    · dsimp only [vecMutRefHeap]
      isplitl []; · ipureintro; simp
      iframe Hbi_sz Hbi_sl
      iexists []; isplitl []; · ipureintro; rfl
      · dsimp only [PL.Iris.pointsToSlice]; ipureintro; trivial
    ihave Ha_sl'' : (a_v ↦slice [vecStackCell0 [bi_new, 1], vecStackCell1 [bi_new, 1],
        .lit (.int (([].length + 1 : Nat) : Int))]) $$ [Ha_sl']
    · dsimp only [vecStackCell0, vecStackCell1]; iexact Ha_sl'
    iapply (vecMutRefPush_post hadt γt E hfd _ hlen_pls Φ_fail Ψ_itree ℓ_v ℓ_r a_v a_r ρ_v [] x_init
        γ_slots [] [bi_new, 1] [] (PartialMap.insert m 0 a_r) rfl (by simp [vecStackProp]) hmap')
      $$ Haddr_v Haddr_r Ha_sl'' Hmap' Hheap' Hcells' Hfrag HΨ
  · irevert Hheap; dsimp only [vecMutRefHeap]; iintro Hbad; iexfalso; iexact Hbad
  · irevert Hheap
    dsimp only [vecMutRefHeap]
    iintro ⟨⟨%hcap_pos, %hle_cap⟩, Hbi_sz, Hbi_sl, %spare, %hlen_spare, Hbi_sp⟩
    by_cases hfull : ptrs_r.length = cap
    · subst hfull
      simp only [Nat.sub_self, List.length_eq_zero_iff] at hlen_spare; subst hlen_spare
      ihave Ha_sl0 : (a_v ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (ptrs_r.length : Int)),
          .lit (.int (ptrs_r.length : Int))]) $$ [Ha_sl]
      · dsimp only [vecStackCell0, vecStackCell1]; rw [← hlen_r]; iexact Ha_sl
      iapply (wp_vecMutRefPush_pl_body_grow hcap_pos rfl hv hr hbuf hcap hlen hcond hnC hnbuf hi hsrc hdst hval helem hnl hret)
        $$ Hret_sz Hret_sl Hblocks Ha_sl0 Hbi_sz Hbi_sl
      iintro %bi_new Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare Ha_sl' !>
      ihave Hnew_sl : (⟨bi_new, 0⟩ ↦slice vecMutRefCells (ptrs_r ++ [a_r])) $$ [Hnew_pre Hnew_slot]
      · rw [show vecMutRefCells (ptrs_r ++ [a_r]) = vecMutRefCells ptrs_r ++ [.ptr a_r] from by
            simp [vecMutRefCells]]
        iapply (PL.Iris.pointsToSlice_append ⟨bi_new, 0⟩ (.own 1) (vecMutRefCells ptrs_r) [.ptr a_r]).mpr
        iframe Hnew_pre
        rw [vecMutRefCells_length, show (⟨bi_new, 0⟩ : PL.Addr).shift ptrs_r.length = ⟨bi_new, ptrs_r.length⟩ from by simp [PL.Addr.shift]]
        iapply (PL.Iris.pointsToSlice_singleton ⟨bi_new, ptrs_r.length⟩ (.own 1) (.ptr a_r)).mpr $$ Hnew_slot
      ihave Hheap' : vecMutRefHeap 1 (ptrs_r ++ [a_r]) [bi_new, 2 * ptrs_r.length]
          $$ [Hbi_new_sz Hnew_sl Hnew_spare]
      · dsimp only [vecMutRefHeap]
        isplitl []; · ipureintro; exact ⟨Nat.le_trans hcap_pos (Nat.le_mul_of_pos_left _ (by decide)),
          by rw [List.length_append, List.length_singleton, Nat.two_mul]; exact Nat.add_le_add_left hcap_pos _⟩
        iframe Hbi_new_sz Hnew_sl
        iexists (List.replicate (2 * ptrs_r.length - (ptrs_r.length + 1)) .bot)
        isplitl []; · ipureintro; simp
        · simp only [List.length_append, List.length_singleton]; iexact Hnew_spare
      ihave Ha_sl'' : (a_v ↦slice [vecStackCell0 [bi_new, 2 * ptrs_r.length],
          vecStackCell1 [bi_new, 2 * ptrs_r.length], .lit (.int ((xs.length + 1 : Nat) : Int))]) $$ [Ha_sl']
      · dsimp only [vecStackCell0, vecStackCell1]; rw [← hlen_r]; iexact Ha_sl'
      iapply (vecMutRefPush_post hadt γt E hfd _ hlen_pls Φ_fail Ψ_itree ℓ_v ℓ_r a_v a_r ρ_v xs x_init
          γ_slots [bi, ptrs_r.length] [bi_new, 2 * ptrs_r.length] ptrs_r (PartialMap.insert m xs.length a_r)
          hlen_r ⟨Nat.le_trans hcap_pos (Nat.le_mul_of_pos_left _ (by decide)),
            by rw [List.length_append, List.length_singleton, Nat.two_mul]; exact Nat.add_le_add_left hcap_pos _⟩ hmap')
        $$ Haddr_v Haddr_r Ha_sl'' Hmap' Hheap' Hcells' Hfrag HΨ
    · have hlt_cap : ptrs_r.length < cap := by omega
      rcases spare with _ | ⟨c_slot, spare_tl⟩
      · have h0 : ([] : PL.PLVal).length = 0 := rfl
        rw [h0] at hlen_spare
        exact absurd (Nat.sub_eq_zero_iff_le.mp hlen_spare.symm) (Nat.not_le_of_lt hlt_cap)
      · simp only [List.length_cons] at hlen_spare
        irevert Hbi_sp
        rw [PL.Iris.pointsToSlice_cons ⟨bi, ptrs_r.length⟩ (.own 1) c_slot spare_tl]
        iintro ⟨Hslot, Hsp_tl⟩
        ihave Ha_sl0 : (a_v ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (ptrs_r.length : Int))]) $$ [Ha_sl]
        · dsimp only [vecStackCell0, vecStackCell1]; rw [← hlen_r]; iexact Ha_sl
        iapply (wp_vecMutRefPush_pl_body_spare hlt_cap hv hr hbuf hcap hlen hcond helem hnl hret)
          $$ Hret_sz Hret_sl Hblocks Ha_sl0 Hslot
        iintro Hslot Ha_sl' !>
        ihave Hbi_sl' : (⟨bi, 0⟩ ↦slice vecMutRefCells (ptrs_r ++ [a_r])) $$ [Hbi_sl Hslot]
        · rw [show vecMutRefCells (ptrs_r ++ [a_r]) = vecMutRefCells ptrs_r ++ [.ptr a_r] from by
              simp [vecMutRefCells]]
          iapply (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1) (vecMutRefCells ptrs_r) [.ptr a_r]).mpr
          iframe Hbi_sl
          rw [vecMutRefCells_length, show (⟨bi, 0⟩ : PL.Addr).shift ptrs_r.length = ⟨bi, ptrs_r.length⟩ from by simp [PL.Addr.shift]]
          iapply (PL.Iris.pointsToSlice_singleton ⟨bi, ptrs_r.length⟩ (.own 1) (.ptr a_r)).mpr $$ Hslot
        ihave Hheap' : vecMutRefHeap 1 (ptrs_r ++ [a_r]) [bi, cap] $$ [Hbi_sz Hbi_sl' Hsp_tl]
        · dsimp only [vecMutRefHeap]
          isplitl []; · ipureintro; exact ⟨hcap_pos, by rw [List.length_append, List.length_singleton]; exact hlt_cap⟩
          iframe Hbi_sz Hbi_sl'
          iexists spare_tl
          isplitl []; · ipureintro; rw [List.length_append, List.length_singleton, ← Nat.sub_sub, ← hlen_spare, Nat.add_sub_cancel]
          · irevert Hsp_tl; simp only [List.length_append, List.length_singleton, PL.Addr.shift]
            rw [show ptrs_r.length + 1 = 0 + ptrs_r.length + 1 from by omega]; iintro $
        ihave Ha_sl'' : (a_v ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
            .lit (.int ((xs.length + 1 : Nat) : Int))]) $$ [Ha_sl']
        · dsimp only [vecStackCell0, vecStackCell1]; rw [← hlen_r]; iexact Ha_sl'
        iapply (vecMutRefPush_post hadt γt E hfd _ hlen_pls Φ_fail Ψ_itree ℓ_v ℓ_r a_v a_r ρ_v xs x_init
            γ_slots [bi, cap] [bi, cap] ptrs_r (PartialMap.insert m xs.length a_r)
            hlen_r ⟨hcap_pos, by rw [List.length_append, List.length_singleton]; exact hlt_cap⟩ hmap')
          $$ Haddr_v Haddr_r Ha_sl'' Hmap' Hheap' Hcells' Hfrag HΨ
  · irevert Hheap; dsimp only [vecMutRefHeap]; iintro Hbad; iexfalso; iexact Hbad

end Stage1bSoundness

end LeanDev.LLBC.VecMutRefLib
