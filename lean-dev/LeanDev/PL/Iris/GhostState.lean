/-
  Iris Ghost State and Resource Algebras for `PL.Iris` (`LeanDev/PL/Iris/GhostState.lean`).

  Instantiates the CompCert-style block-and-offset memory model of `PL.Iris` with three
  families of ghost resources:
  1. Persistent function "call" points-to `f ↦fn fd` (`DFrac.discard`),
  2. Fractional block-size tokens `bi ↦sz{dq} sz` (`DFrac`, non-persistent by default since
     block IDs can be reused after deallocation),
  3. Fractional cell points-to `addr ↦cell{dq} c` and contiguous slice points-to
     `addr ↦slice{dq} vs` (`DFrac`).
-/
import LeanDev.PL.Iris.SemanticFacts
import Iris.Algebra
import Iris.Algebra.Csum
import Iris.Algebra.Excl
import Iris.Algebra.View
import Iris.BI
import Iris.BI.Lib.Fractional
import Iris.Instances.Lib.GhostMap
import Iris.Instances.IProp
import Iris.ProgramLogic.WeakestPre
import Iris.ProofMode
import Iris.Std.HeapInstances

/-! ## Section 1: Pure Slice & Cell-Map Lemmas -/

namespace LeanDev.PL.PLVal

theorem takeExact_one_eq_head? (xs : List Cell) :
    takeExact xs 1 = (xs[0]?).map (· :: []) := by
  cases xs <;> rfl

theorem getSlice_one_eq_getElem? (xs : List Cell) (off : Nat) :
    getSlice xs off 1 = (xs[off]?).map (· :: []) := by
  induction off generalizing xs with
  | zero => exact takeExact_one_eq_head? xs
  | succ off ih =>
    cases xs with
    | nil => rfl
    | cons _ xs => simpa using ih xs

theorem getSlice_one_eq_some_iff {xs : List Cell} {off : Nat} {c : Cell} :
    getSlice xs off 1 = some [c] ↔ xs[off]? = some c := by
  rw [getSlice_one_eq_getElem?]
  cases xs[off]? with
  | none => simp
  | some x => simp

theorem takeExact_succ_eq_some_iff {xs : List Cell} {sz : Nat} {c : Cell} {rest : List Cell} :
    takeExact xs (sz + 1) = some (c :: rest) ↔
      takeExact xs 1 = some [c] ∧ getSlice xs 1 sz = some rest := by
  cases xs with
  | nil => simp [takeExact]
  | cons x xs =>
    simp only [takeExact, getSlice, Option.map_eq_some_iff, List.cons.injEq]
    constructor
    · rintro ⟨rest', htake, rfl, rfl⟩
      exact ⟨⟨[], rfl, rfl, rfl⟩, htake⟩
    · rintro ⟨⟨_, _, rfl, _⟩, htake⟩
      exact ⟨rest, htake, rfl, rfl⟩

theorem getSlice_succ_eq_some_iff {xs : List Cell} {off sz : Nat} {c : Cell} {rest : List Cell} :
    getSlice xs off (sz + 1) = some (c :: rest) ↔
      getSlice xs off 1 = some [c] ∧ getSlice xs (off + 1) sz = some rest := by
  induction off generalizing xs with
  | zero => exact takeExact_succ_eq_some_iff
  | succ off ih =>
    cases xs with
    | nil => simp [getSlice]
    | cons _ xs => exact ih

theorem getSlice_zero_eq_some_iff {xs : List Cell} {off : Nat} :
    getSlice xs off 0 = some [] ↔ off ≤ xs.length := by
  induction off generalizing xs with
  | zero => simp [getSlice, takeExact]
  | succ off ih =>
    cases xs with
    | nil => simp [getSlice]
    | cons _ xs =>
      simp only [getSlice, List.length_cons, Nat.succ_le_succ_iff]
      exact ih

theorem setSlice_singleton_of_getElem? {xs : List Cell} {off : Nat} {c₀ : Cell}
    (hget : xs[off]? = some c₀) (c' : Cell) :
    setSlice xs off [c'] = some (xs.set off c') := by
  induction off generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hget
    | cons _ xs => rfl
  | succ off ih =>
    cases xs with
    | nil => simp at hget
    | cons x xs =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [setSlice, List.set_cons_succ, ih hget, Option.map_some]

theorem setSlice_cons (xs : List Cell) (off : Nat) (c : Cell) (rest : List Cell) :
    setSlice xs off (c :: rest) =
      (setSlice xs off [c]).bind (fun xs₁ => setSlice xs₁ (off + 1) rest) := by
  induction off generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => rfl
  | succ off ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [setSlice, ih xs]
      cases setSlice xs off [c] with
      | none => rfl
      | some xs₁ =>
        simp only [Option.map_some, Option.bind_some]

theorem eq_of_length_eq_of_getElem? {xs ys : List Cell}
    (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → xs[i]? = ys[i]?) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := hget 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      congr 1
      refine ih (Nat.succ.inj hlen) (fun i hi => ?_)
      simpa using hget (i + 1) (Nat.succ_lt_succ hi)

end LeanDev.PL.PLVal

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

namespace LeanDev.PL.Iris

/-! ## Section 1b: Pure `RtMem` & `RtState` Slice Lemmas -/

namespace RtMem

theorem set_eq_self {heap : RtMem} {bi : BlockId} {mcs : List MemCell}
    (h : RtMem.get? heap bi = some mcs) :
    RtMem.set heap bi mcs = heap := by
  ext bi'
  rw [RtMem.get?_set]
  by_cases hbi : bi' = bi
  · subst hbi; simp [h]
  · simp [beq_false_of_ne hbi]

theorem beginReadPrefix_zero (mcs : List MemCell) :
    beginReadPrefix mcs 0 = some mcs := rfl

theorem beginReadSliceList_zero_of_le {mcs : List MemCell} {off : Nat}
    (hle : off ≤ mcs.length) :
    beginReadSliceList mcs off 0 = some mcs := by
  induction off generalizing mcs with
  | zero => rfl
  | succ off ih =>
    cases mcs with
    | nil => simp at hle
    | cons mc rest =>
      simp only [beginReadSliceList, ih (Nat.le_of_succ_le_succ hle), Option.map_some]

theorem endReadSliceList_zero_of_le {mcs : List MemCell} {off : Nat}
    (hle : off ≤ mcs.length) :
    endReadSliceList mcs off 0 = some ([], mcs) := by
  induction off generalizing mcs with
  | zero => rfl
  | succ off ih =>
    cases mcs with
    | nil => simp at hle
    | cons mc rest =>
      simp only [endReadSliceList, ih (Nat.le_of_succ_le_succ hle), Option.map_some]

theorem beginReadSliceList_singleton_of_getElem? {mcs : List MemCell} {off : Nat}
    {mc₀ mc' : MemCell} (hget : mcs[off]? = some mc₀) (hstep : mc₀.beginRead? = some mc') :
    beginReadSliceList mcs off 1 = some (mcs.set off mc') := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [beginReadSliceList, beginReadPrefix, hstep]
  | succ off ih =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [beginReadSliceList, List.set_cons_succ, ih hget, Option.map_some]

theorem endReadSliceList_singleton_of_getElem? {mcs : List MemCell} {off : Nat}
    {mc₀ mc' : MemCell} {c : Cell} (hget : mcs[off]? = some mc₀) (hstep : mc₀.endRead? = some (c, mc')) :
    endReadSliceList mcs off 1 = some ([c], mcs.set off mc') := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [endReadSliceList, endReadPrefix, hstep]
  | succ off ih =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [endReadSliceList, List.set_cons_succ, ih hget, Option.map_some]

theorem beginWriteSliceList_singleton_of_getElem? {mcs : List MemCell} {off : Nat}
    {mc₀ mc' : MemCell} (hget : mcs[off]? = some mc₀) (hstep : mc₀.beginWrite? = some mc') :
    beginWriteSliceList mcs off 1 = some (mcs.set off mc') := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [beginWriteSliceList, beginWritePrefix, hstep]
  | succ off ih =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [beginWriteSliceList, List.set_cons_succ, ih hget, Option.map_some]

theorem endWriteSliceList_singleton_of_getElem? {mcs : List MemCell} {off : Nat}
    {mc₀ mc' : MemCell} {c' : Cell} (hget : mcs[off]? = some mc₀) (hstep : mc₀.endWrite? c' = some mc') :
    endWriteSliceList mcs off [c'] = some (mcs.set off mc') := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [endWriteSliceList, endWritePrefix, hstep]
  | succ off ih =>
    cases mcs with
    | nil => simp at hget
    | cons mc rest =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [endWriteSliceList, List.set_cons_succ, ih hget, Option.map_some]

theorem beginReadSliceList_succ (mcs : List MemCell) (off sz : Nat) :
    beginReadSliceList mcs off (sz + 1) =
      (beginReadSliceList mcs off 1).bind (fun mcs₁ => beginReadSliceList mcs₁ (off + 1) sz) := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => rfl
    | cons mc rest =>
      simp only [beginReadSliceList, beginReadPrefix, bind, Option.bind]
      cases h : mc.beginRead? with
      | none => rfl
      | some mc' =>
        simp only []
        cases beginReadPrefix rest sz <;> rfl
  | succ off ih =>
    cases mcs with
    | nil => rfl
    | cons mc rest =>
      simp only [beginReadSliceList, ih rest]
      cases beginReadSliceList rest off 1 with
      | none => rfl
      | some rest₁ => simp

theorem endReadSliceList_succ (mcs : List MemCell) (off sz : Nat) :
    endReadSliceList mcs off (sz + 1) =
      (endReadSliceList mcs off 1).bind (fun (vs₁, mcs₁) =>
        (endReadSliceList mcs₁ (off + 1) sz).map (fun (vs₂, mcs₂) => (vs₁ ++ vs₂, mcs₂))) := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => rfl
    | cons mc rest =>
      simp only [endReadSliceList, endReadPrefix, bind, Option.bind]
      cases h : mc.endRead? with
      | none => rfl
      | some p =>
        rcases p with ⟨c, mc'⟩
        simp only []
        cases endReadPrefix rest sz <;> simp
  | succ off ih =>
    cases mcs with
    | nil => rfl
    | cons mc rest =>
      simp only [endReadSliceList, ih rest]
      cases endReadSliceList rest off 1 with
      | none => rfl
      | some p =>
        rcases p with ⟨vs₁, rest₁⟩
        simp only [Option.map_some, Option.bind_some, Option.map_map]
        rfl

theorem beginWriteSliceList_succ (mcs : List MemCell) (off sz : Nat) :
    beginWriteSliceList mcs off (sz + 1) =
      (beginWriteSliceList mcs off 1).bind (fun mcs₁ => beginWriteSliceList mcs₁ (off + 1) sz) := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => rfl
    | cons mc rest =>
      simp only [beginWriteSliceList, beginWritePrefix, bind, Option.bind]
      cases h : mc.beginWrite? with
      | none => rfl
      | some mc' =>
        simp only []
        cases beginWritePrefix rest sz <;> rfl
  | succ off ih =>
    cases mcs with
    | nil => rfl
    | cons mc rest =>
      simp only [beginWriteSliceList, ih rest]
      cases beginWriteSliceList rest off 1 with
      | none => rfl
      | some rest₁ => simp

theorem endWriteSliceList_cons (mcs : List MemCell) (off : Nat) (c : Cell) (rest : List Cell) :
    endWriteSliceList mcs off (c :: rest) =
      (endWriteSliceList mcs off [c]).bind (fun mcs₁ => endWriteSliceList mcs₁ (off + 1) rest) := by
  induction off generalizing mcs with
  | zero =>
    cases mcs with
    | nil => rfl
    | cons mc mcs' =>
      simp only [endWriteSliceList, endWritePrefix, bind, Option.bind]
      cases h : mc.endWrite? c with
      | none => rfl
      | some mc' =>
        simp only []
        cases endWritePrefix mcs' rest <;> rfl
  | succ off ih =>
    cases mcs with
    | nil => rfl
    | cons mc mcs' =>
      simp only [endWriteSliceList, ih mcs']
      cases endWriteSliceList mcs' off [c] with
      | none => rfl
      | some mcs₁ => simp

theorem length_beginReadSliceList {mcs mcs' : List MemCell} {off sz : Nat}
    (h : beginReadSliceList mcs off sz = some mcs') :
    mcs'.length = mcs.length := by
  induction off generalizing mcs mcs' with
  | zero =>
    simp only [beginReadSliceList] at h
    induction sz generalizing mcs mcs' with
    | zero => simp [beginReadPrefix] at h; subst h; rfl
    | succ sz ih =>
      cases mcs with
      | nil => simp [beginReadPrefix] at h
      | cons mc rest =>
        simp only [beginReadPrefix, bind, Option.bind] at h
        cases h₁ : mc.beginRead? with
        | none => rw [h₁] at h; simp at h
        | some mc' =>
          rw [h₁] at h; dsimp only at h
          cases h₂ : beginReadPrefix rest sz with
          | none => rw [h₂] at h; simp at h
          | some rest' =>
            rw [h₂] at h; simp only [Option.some.injEq] at h
            subst h; simp [ih h₂]
  | succ off ih =>
    cases mcs with
    | nil => simp [beginReadSliceList] at h
    | cons mc rest =>
      simp only [beginReadSliceList, Option.map_eq_some_iff] at h
      rcases h with ⟨rest', h', rfl⟩
      simp [ih h']

theorem length_endReadSliceList {mcs mcs' : List MemCell} {off sz : Nat} {vs : PLVal}
    (h : endReadSliceList mcs off sz = some (vs, mcs')) :
    mcs'.length = mcs.length := by
  induction off generalizing mcs mcs' vs with
  | zero =>
    simp only [endReadSliceList] at h
    induction sz generalizing mcs mcs' vs with
    | zero => simp [endReadPrefix] at h; rcases h with ⟨_, rfl⟩; rfl
    | succ sz ih =>
      cases mcs with
      | nil => simp [endReadPrefix] at h
      | cons mc rest =>
        simp only [endReadPrefix, bind, Option.bind] at h
        cases h₁ : mc.endRead? with
        | none => rw [h₁] at h; simp at h
        | some p =>
          rcases p with ⟨c, mc'⟩
          rw [h₁] at h; dsimp only at h
          cases h₂ : endReadPrefix rest sz with
          | none => rw [h₂] at h; simp at h
          | some q =>
            rcases q with ⟨vs', rest'⟩
            rw [h₂] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            simp [ih h₂]
  | succ off ih =>
    cases mcs with
    | nil => simp [endReadSliceList] at h
    | cons mc rest =>
      simp only [endReadSliceList, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨vs', rest'⟩, h', heq⟩
      cases heq
      simp [ih h']

end RtMem

namespace RtState

theorem beginReadSlice_succ (σ : RtState) (addr : Addr) (sz : Nat) :
    σ.beginReadSlice addr (sz + 1) =
      (σ.beginReadSlice addr 1).bind (fun σ₁ => σ₁.beginReadSlice (addr.shift 1) sz) := by
  simp only [RtState.beginReadSlice, RtMem.beginReadSlice, Addr.shift_blockId, Addr.shift_offset]
  cases hget : RtMem.get? σ.heap addr.blockId with
  | none => rfl
  | some mcs =>
    dsimp only
    rw [RtMem.beginReadSliceList_succ]
    cases hb₁ : RtMem.beginReadSliceList mcs addr.offset 1 with
    | none => rfl
    | some mcs₁ =>
      simp only [Option.map_some, Option.bind_some, RtMem.get?_set, beq_self_eq_true, ↓reduceIte]
      cases hb₂ : RtMem.beginReadSliceList mcs₁ (addr.offset + 1) sz with
      | none => rfl
      | some mcs₂ =>
        simp only [Option.map_some]
        congr 2
        ext bi
        simp only [RtMem.get?_set]
        by_cases hbi : bi == addr.blockId <;> simp [hbi]

theorem endReadSlice_succ (σ : RtState) (addr : Addr) (sz : Nat) :
    σ.endReadSlice addr (sz + 1) =
      (σ.endReadSlice addr 1).bind (fun (vs₁, σ₁) =>
        (σ₁.endReadSlice (addr.shift 1) sz).map (fun (vs₂, σ₂) => (vs₁ ++ vs₂, σ₂))) := by
  simp only [RtState.endReadSlice, RtMem.endReadSlice, Addr.shift_blockId, Addr.shift_offset]
  cases hget : RtMem.get? σ.heap addr.blockId with
  | none => rfl
  | some mcs =>
    dsimp only
    rw [RtMem.endReadSliceList_succ]
    cases he₁ : RtMem.endReadSliceList mcs addr.offset 1 with
    | none => rfl
    | some p =>
      rcases p with ⟨vs₁, mcs₁⟩
      simp only [Option.map_some, Option.bind_some, RtMem.get?_set, beq_self_eq_true, ↓reduceIte]
      cases he₂ : RtMem.endReadSliceList mcs₁ (addr.offset + 1) sz with
      | none => rfl
      | some q =>
        rcases q with ⟨vs₂, mcs₂⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        congr 1
        ext bi
        simp only [RtMem.get?_set]
        by_cases hbi : bi == addr.blockId <;> simp [hbi]

theorem beginWriteSlice_succ (σ : RtState) (addr : Addr) (sz : Nat) :
    σ.beginWriteSlice addr (sz + 1) =
      (σ.beginWriteSlice addr 1).bind (fun σ₁ => σ₁.beginWriteSlice (addr.shift 1) sz) := by
  simp only [RtState.beginWriteSlice, RtMem.beginWriteSlice, Addr.shift_blockId, Addr.shift_offset]
  cases hget : RtMem.get? σ.heap addr.blockId with
  | none => rfl
  | some mcs =>
    dsimp only
    rw [RtMem.beginWriteSliceList_succ]
    cases hb₁ : RtMem.beginWriteSliceList mcs addr.offset 1 with
    | none => rfl
    | some mcs₁ =>
      simp only [Option.map_some, Option.bind_some, RtMem.get?_set, beq_self_eq_true, ↓reduceIte]
      cases hb₂ : RtMem.beginWriteSliceList mcs₁ (addr.offset + 1) sz with
      | none => rfl
      | some mcs₂ =>
        simp only [Option.map_some]
        congr 2
        ext bi
        simp only [RtMem.get?_set]
        by_cases hbi : bi == addr.blockId <;> simp [hbi]

theorem endWriteSlice_cons (σ : RtState) (addr : Addr) (c : Cell) (rest : List Cell) :
    σ.endWriteSlice addr (c :: rest) =
      (σ.endWriteSlice addr [c]).bind (fun σ₁ => σ₁.endWriteSlice (addr.shift 1) rest) := by
  simp only [RtState.endWriteSlice, RtMem.endWriteSlice, Addr.shift_blockId, Addr.shift_offset]
  cases hget : RtMem.get? σ.heap addr.blockId with
  | none => rfl
  | some mcs =>
    dsimp only
    rw [RtMem.endWriteSliceList_cons]
    cases he₁ : RtMem.endWriteSliceList mcs addr.offset [c] with
    | none => rfl
    | some mcs₁ =>
      simp only [Option.map_some, Option.bind_some, RtMem.get?_set, beq_self_eq_true, ↓reduceIte]
      cases he₂ : RtMem.endWriteSliceList mcs₁ (addr.offset + 1) rest with
      | none => rfl
      | some mcs₂ =>
        simp only [Option.map_some]
        congr 2
        ext bi
        simp only [RtMem.get?_set]
        by_cases hbi : bi == addr.blockId <;> simp [hbi]

end RtState

/-! ## Section 2: Cell-Map Operations (`insertCells`, `deleteCells`) and `HeapConsistent` -/

/-- Insert a contiguous list of runtime cells `mcs` starting at `addr` into `m : AddrMapF MemCell`. -/
def insertCells (m : AddrMapF MemCell) (addr : Addr) : List MemCell → AddrMapF MemCell
  | [] => m
  | mc :: mcs =>
    Iris.Std.PartialMap.insert (M := AddrMapF) (insertCells m (addr.shift 1) mcs) addr mc

/-- Delete `sz` contiguous cells starting at `addr` from `m : AddrMapF MemCell`. -/
def deleteCells (m : AddrMapF MemCell) (addr : Addr) : Nat → AddrMapF MemCell
  | 0 => m
  | sz + 1 =>
    Iris.Std.PartialMap.delete (M := AddrMapF) (deleteCells m (addr.shift 1) sz) addr

theorem get?_insertCells (m : AddrMapF MemCell) (addr : Addr) (mcs : List MemCell) (a : Addr) :
    Iris.Std.PartialMap.get? (M := AddrMapF) (insertCells m addr mcs) a =
      if a.blockId = addr.blockId ∧ addr.offset ≤ a.offset ∧ a.offset < addr.offset + mcs.length then
        mcs[a.offset - addr.offset]?
      else
        Iris.Std.PartialMap.get? (M := AddrMapF) m a := by
  induction mcs generalizing addr with
  | nil =>
    cases addr; cases a
    simp only [insertCells, List.length_nil, Nat.add_zero]
    split
    · rename_i h; rcases h with ⟨_, h₁, h₂⟩; exact False.elim (Nat.not_le_of_gt h₂ h₁)
    · rfl
  | cons mc mcs ih =>
    simp only [insertCells, List.length_cons]
    by_cases ha : addr = a
    · subst ha
      rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := AddrMapF) rfl]
      have hcond : addr.blockId = addr.blockId ∧ addr.offset ≤ addr.offset ∧ addr.offset < addr.offset + (mcs.length + 1) :=
        ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      simp [hcond, Nat.sub_self]
    · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := AddrMapF) ha, ih (addr.shift 1)]
      simp only [Addr.shift_blockId, Addr.shift_offset]
      by_cases hb : a.blockId = addr.blockId
      · by_cases hle : addr.offset ≤ a.offset
        · have hne_off : a.offset ≠ addr.offset := by
            intro heq; apply ha; cases addr; cases a; simp_all
          have hlt_off : addr.offset + 1 ≤ a.offset :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hne_off))
          by_cases hlt_len : a.offset < addr.offset + (mcs.length + 1)
          · have hlt_len' : a.offset < addr.offset + 1 + mcs.length := by
              rw [Nat.add_right_comm]; exact hlt_len
            have h1 : 1 ≤ a.offset - addr.offset :=
              Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hlt_off)
            have hsub : a.offset - addr.offset = (a.offset - (addr.offset + 1)) + 1 := by
              rw [← Nat.sub_sub, Nat.sub_add_cancel h1]
            simp [hb, hle, hlt_off, hlt_len, hlt_len', hsub]
          · have hlt_len' : ¬ a.offset < addr.offset + 1 + mcs.length := by
              rw [Nat.add_right_comm]; exact hlt_len
            simp [hb, hle, hlt_off, hlt_len, hlt_len']
        · have hlt_off : ¬ addr.offset + 1 ≤ a.offset :=
            fun h => hle (Nat.le_of_succ_le h)
          simp [hb, hle, hlt_off]
      · simp [hb]

theorem get?_insertCells_of_lt {m : AddrMapF MemCell} {bi : BlockId} {off : Nat} {mcs : List MemCell}
    (hnone : ∀ k, off ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m ⟨bi, k⟩ = none) :
    Iris.Std.PartialMap.get? (M := AddrMapF) (insertCells m ⟨bi, off + 1⟩ mcs) ⟨bi, off⟩ = none := by
  rw [get?_insertCells]
  simp only [Nat.not_le_of_gt (Nat.lt_succ_self off), false_and, and_false, ↓reduceIte]
  exact hnone off (Nat.le_refl _)

theorem get?_deleteCells (m : AddrMapF MemCell) (addr : Addr) (sz : Nat) (a : Addr) :
    Iris.Std.PartialMap.get? (M := AddrMapF) (deleteCells m addr sz) a =
      if a.blockId = addr.blockId ∧ addr.offset ≤ a.offset ∧ a.offset < addr.offset + sz then
        none
      else
        Iris.Std.PartialMap.get? (M := AddrMapF) m a := by
  induction sz generalizing addr with
  | zero =>
    cases addr; cases a
    simp only [deleteCells, Nat.add_zero]
    split
    · rename_i h; rcases h with ⟨_, h₁, h₂⟩; exact False.elim (Nat.not_le_of_gt h₂ h₁)
    · rfl
  | succ sz ih =>
    simp only [deleteCells]
    by_cases ha : addr = a
    · subst ha
      rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := AddrMapF) rfl]
      have hcond : addr.blockId = addr.blockId ∧ addr.offset ≤ addr.offset ∧ addr.offset < addr.offset + (sz + 1) :=
        ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      simp [hcond]
    · rw [Iris.Std.LawfulPartialMap.get?_delete_ne (M := AddrMapF) ha, ih (addr.shift 1)]
      simp only [Addr.shift_blockId, Addr.shift_offset]
      by_cases hb : a.blockId = addr.blockId
      · by_cases hle : addr.offset ≤ a.offset
        · have hne_off : a.offset ≠ addr.offset := by
            intro heq; apply ha; cases addr; cases a; simp_all
          have hlt_off : addr.offset + 1 ≤ a.offset :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hne_off))
          by_cases hlt_len : a.offset < addr.offset + (sz + 1)
          · have hlt_len' : a.offset < addr.offset + 1 + sz := by
              rw [Nat.add_right_comm]; exact hlt_len
            simp [hb, hle, hlt_off, hlt_len, hlt_len']
          · have hlt_len' : ¬ a.offset < addr.offset + 1 + sz := by
              rw [Nat.add_right_comm]; exact hlt_len
            simp [hb, hle, hlt_off, hlt_len, hlt_len']
        · have hlt_off : ¬ addr.offset + 1 ≤ a.offset :=
            fun h => hle (Nat.le_of_succ_le h)
          simp [hb, hle, hlt_off]
      · simp [hb]

/-- Coherence invariant connecting the physical `heap : RtMem` with the authoritative
    block-size map `m_sz : MemF Nat` and runtime cell map `m_cell : AddrMapF MemCell`. -/
structure HeapConsistent (heap : RtMem) (m_sz : MemF Nat) (m_cell : AddrMapF MemCell) : Prop where
  size_iff (bi : BlockId) (sz : Nat) :
    Iris.Std.PartialMap.get? (M := MemF) m_sz bi = some sz ↔
      ∃ mcs : List MemCell, RtMem.get? heap bi = some mcs ∧ mcs.length = sz
  cell_iff (addr : Addr) (mc : MemCell) :
    Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = some mc ↔
      ∃ mcs : List MemCell, RtMem.get? heap addr.blockId = some mcs ∧ mcs[addr.offset]? = some mc

namespace HeapConsistent

theorem empty :
    HeapConsistent
      (∅ : RtMem)
      (∅ : MemF Nat)
      (∅ : AddrMapF MemCell) where
  size_iff bi sz := by
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]
    simp [RtMem.get?, Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]
  cell_iff addr mc := by
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := AddrMapF)]
    simp [RtMem.get?, Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]

theorem size_none_of_get?_none {heap : RtMem} {m_sz : MemF Nat} {m_cell : AddrMapF MemCell}
    (hcons : HeapConsistent heap m_sz m_cell) {bi : BlockId}
    (hnone : RtMem.get? heap bi = none) :
    Iris.Std.PartialMap.get? (M := MemF) m_sz bi = none := by
  cases h : Iris.Std.PartialMap.get? (M := MemF) m_sz bi with
  | none => rfl
  | some sz =>
    obtain ⟨mcs, hmcs, _⟩ := (hcons.size_iff bi sz).mp h
    rw [hnone] at hmcs; cases hmcs

theorem cell_none_of_get?_none {heap : RtMem} {m_sz : MemF Nat} {m_cell : AddrMapF MemCell}
    (hcons : HeapConsistent heap m_sz m_cell) {bi : BlockId}
    (hnone : RtMem.get? heap bi = none) (off : Nat) :
    Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ = none := by
  cases h : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ with
  | none => rfl
  | some mc =>
    obtain ⟨mcs, hmcs, _⟩ := (hcons.cell_iff ⟨bi, off⟩ mc).mp h
    rw [hnone] at hmcs; cases hmcs

theorem cell_none_of_ge_length {heap : RtMem} {m_sz : MemF Nat} {m_cell : AddrMapF MemCell}
    (hcons : HeapConsistent heap m_sz m_cell) {bi : BlockId} {mcs : List MemCell}
    (hmcs : RtMem.get? heap bi = some mcs) {off : Nat} (hle : mcs.length ≤ off) :
    Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ = none := by
  cases h : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ with
  | none => rfl
  | some mc =>
    obtain ⟨mcs', hmcs', hget⟩ := (hcons.cell_iff ⟨bi, off⟩ mc).mp h
    rw [hmcs] at hmcs'; injection hmcs' with h_eq; subst h_eq
    have hlt : off < mcs.length := (List.getElem?_eq_some_iff.mp hget).1
    omega

/-- Updating a single `MemCell` at `addr` preserves `HeapConsistent`. -/
theorem update_cell {heap : RtMem} {m_sz : MemF Nat} {m_cell : AddrMapF MemCell}
    (hcons : HeapConsistent heap m_sz m_cell)
    {addr : Addr} {mcs : List MemCell} {mc₀ : MemCell} (mc' : MemCell)
    (hmcs : RtMem.get? heap addr.blockId = some mcs)
    (hmc₀ : mcs[addr.offset]? = some mc₀) :
    HeapConsistent
      (RtMem.set heap addr.blockId (mcs.set addr.offset mc'))
      m_sz
      (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr mc') where
  size_iff bi sz := by
    rw [hcons.size_iff]
    simp only [RtMem.get?_set]
    by_cases hbi : bi = addr.blockId
    · subst hbi
      simp [hmcs, List.length_set]
    · simp [beq_false_of_ne hbi]
  cell_iff a mc := by
    by_cases ha : addr = a
    · subst ha
      rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := AddrMapF) rfl]
      have hlt : addr.offset < mcs.length := (List.getElem?_eq_some_iff.mp hmc₀).1
      simp only [RtMem.get?_set, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
        exists_eq_left', List.getElem?_set_self hlt]
    · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := AddrMapF) ha, hcons.cell_iff]
      simp only [RtMem.get?_set]
      by_cases hb : a.blockId = addr.blockId
      · have hoff : addr.offset ≠ a.offset := by
          intro heq; apply ha; cases addr; cases a; simp_all
        simp [hb, hmcs, List.getElem?_set_ne hoff]
      · simp [beq_false_of_ne hb]

/-- Inserting a fresh block `bi` with cells `mcs` preserves `HeapConsistent`. -/
theorem insert_block {heap : RtMem} {m_sz : MemF Nat} {m_cell : AddrMapF MemCell}
    (hcons : HeapConsistent heap m_sz m_cell)
    {bi : BlockId} (mcs : List MemCell)
    (hnone : RtMem.get? heap bi = none) :
    HeapConsistent
      (RtMem.set heap bi mcs)
      (Iris.Std.PartialMap.insert (M := MemF) m_sz bi mcs.length)
      (insertCells m_cell ⟨bi, 0⟩ mcs) where
  size_iff bi' sz := by
    by_cases hbi : bi = bi'
    · subst hbi
      rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := MemF) rfl]
      simp only [RtMem.get?_set, beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
    · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := MemF) hbi, hcons.size_iff]
      simp [RtMem.get?_set, beq_false_of_ne (Ne.symm hbi)]
  cell_iff a mc := by
    rcases a with ⟨ab, ao⟩
    rw [get?_insertCells]
    simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, _root_.true_and]
    by_cases hb : ab = bi
    · subst hb
      simp only [RtMem.get?_set, beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
      by_cases hlt : ao < mcs.length
      · simp [hlt]
      · simp only [hlt]
        have hcell_none : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨ab, ao⟩ = none :=
          hcons.cell_none_of_get?_none hnone ao
        have hmcs_none : mcs[ao]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp [hcell_none, hmcs_none]
    · simp [hb, RtMem.get?_set, beq_false_of_ne hb, hcons.cell_iff]

/-- Deleting an existing block `bi` preserves `HeapConsistent`. -/
theorem delete_block {heap : RtMem} {m_sz : MemF Nat} {m_cell : AddrMapF MemCell}
    (hcons : HeapConsistent heap m_sz m_cell)
    {bi : BlockId} {mcs : List MemCell}
    (hmcs : RtMem.get? heap bi = some mcs) :
    HeapConsistent
      (RtMem.erase heap bi)
      (Iris.Std.PartialMap.delete (M := MemF) m_sz bi)
      (deleteCells m_cell ⟨bi, 0⟩ mcs.length) where
  size_iff bi' sz := by
    by_cases hbi : bi = bi'
    · subst hbi
      rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := MemF) rfl]
      simp [RtMem.get?_erase]
    · rw [Iris.Std.LawfulPartialMap.get?_delete_ne (M := MemF) hbi, hcons.size_iff]
      simp [RtMem.get?_erase, beq_false_of_ne (Ne.symm hbi)]
  cell_iff a mc := by
    rcases a with ⟨ab, ao⟩
    rw [get?_deleteCells]
    simp only [Nat.zero_le, Nat.zero_add, _root_.true_and]
    by_cases hb : ab = bi
    · subst hb
      simp only [RtMem.get?_erase, beq_self_eq_true, ↓reduceIte]
      by_cases hlt : ao < mcs.length
      · simp [hlt]
      · simp only [hlt]
        have hcell_none : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨ab, ao⟩ = none :=
          hcons.cell_none_of_ge_length hmcs (Nat.le_of_not_lt hlt)
        simp [hcell_none]
    · simp [hb, RtMem.get?_erase, beq_false_of_ne hb, hcons.cell_iff]

end HeapConsistent

/-! ## Section 3: Discrete `NaHeapView` CMRA (`NatAdd`, `CellFrag`, `NaHeapR`, `NaHeapView`) -/

/-- Additive natural-number UCMRA with constant core `⟨0⟩`, used to count active
    concurrent non-atomic readers in `CellFrag`. -/
structure NatAdd where
  val : Nat
  deriving DecidableEq, Repr, Inhabited

instance : COFE NatAdd := COFE.ofDiscrete _
instance : OFE.Discrete NatAdd := ⟨fun h => h⟩
instance {n : NatAdd} : OFE.DiscreteE n := ⟨fun h => h⟩

namespace NatAdd

instance : CMRA NatAdd :=
  CMRA.ofDiscreteTotal
    (fun _ => ⟨0⟩)
    (fun x y => ⟨x.val + y.val⟩)
    (fun _ => True)
    (fun x y z => by simp [Nat.add_assoc])
    (fun x y => by simp [Nat.add_comm])
    (fun x => by cases x; simp)
    (fun _ => rfl)
    (fun _ _ _ => trivial)
    (fun _ _ => ⟨⟨0⟩, rfl⟩)

instance : ORA.Discrete NatAdd where
  discrete_valid := id

instance : UCMRA NatAdd := UORA.ofUCMRAData {
  unit := ⟨0⟩
  unit_valid := trivial
  unit_left_id := by intro x; cases x; simp [ORA.op]
  pcore_unit := rfl
}

instance : ORA.CoreId (⟨0⟩ : NatAdd) where
  core_id := rfl

@[simp] theorem op_eq (x y : NatAdd) : x • y = ⟨x.val + y.val⟩ := rfl
@[simp] theorem valid_eq (x : NatAdd) : ✓ x ↔ True := Iff.rfl

end NatAdd

/-- Ensure `OFE.DiscreteE` synthesizes automatically for `DFrac` values. -/
instance instDiscreteEDFrac (dq : DFrac) : OFE.DiscreteE dq := ⟨fun h => h⟩

/-- Fragment algebra for non-atomic race-detecting heap cells:
    - `.inl (Excl.excl ⟨()⟩)`: exclusive write-active lock (`AccessState.writing`),
    - `.inr (dq, ⟨n⟩, toAgree ⟨c⟩)`: fractional cell ownership (`n = 0`) or active-read lock (`n = 1`). -/
abbrev CellFrag : Type :=
  Csum (Excl (DiscreteO Unit)) (DFrac × NatAdd × Agree (DiscreteO Cell))

/-- Authoritative model type for `NaHeapR`, wrapped in `DiscreteO` for a discrete `OFE`. -/
abbrev NaHeapModel : Type := DiscreteO (AddrMapF MemCell)

/-- Discrete view relation connecting the authoritative `AddrMapF MemCell` to
    fragment maps `AddrMapF CellFrag`. -/
def NaHeapR (_n : Nat) (m : NaHeapModel) (f : AddrMapF CellFrag) : Prop :=
  ∀ (a : Addr) (fv : CellFrag), Iris.Std.PartialMap.get? (M := AddrMapF) f a = some fv →
    ∃ (mc : MemCell) (c_rem : Option CellFrag),
      Iris.Std.PartialMap.get? (M := AddrMapF) m.car a = some mc ∧
      let f_full := fv •? c_rem
      ✓ f_full ∧
      match mc.state with
      | .writing   => f_full = .inl (Excl.excl ⟨()⟩)
      | .idle      => ∃ dq_t, f_full = .inr (dq_t, ⟨0⟩, toAgree ⟨mc.val⟩)
      | .reading k => ∃ dq_t, f_full = .inr (dq_t, ⟨k.val⟩, toAgree ⟨mc.val⟩)

namespace NaHeapR

private theorem opM_assoc_cellFrag (fv : CellFrag) (c₁ c₂ : Option CellFrag) :
    (fv •? c₁) •? c₂ = fv •? (c₁ • c₂) := by
  cases c₁ with
  | none => cases c₂ <;> rfl
  | some x =>
    cases c₂ with
    | none => rfl
    | some y => exact (ORA.assoc (α := CellFrag)).symm

private theorem valid_of_valid_opM {x : CellFrag} {c : Option CellFrag}
    (hv : ✓ (x •? c)) : ✓ x := by
  cases c with
  | none => exact hv
  | some y => exact ORA.valid_op_left hv

instance instIsViewRel : IsViewRel NaHeapR :=
  IsViewRel.ofMonoInc
    (mono := fun {n1 m1 f1 n2 m2 f2} Hrel Hm Hf _ k fv2 Hk => by
      obtain rfl : m1 = m2 := OFE.discrete Hm
      have Hf_inc : f2 ≼ f1 := by
        obtain ⟨z, hz⟩ := Hf
        refine ⟨z, OFE.eq_dist_2 fun n => ?_⟩
        intro a
        exact (OFE.Discrete.discrete_0 (hz a)).dist
      obtain ⟨z, rfl⟩ := Hf_inc
      have Hget1 : Iris.Std.PartialMap.get? (M := AddrMapF) (f2 • z) k =
          some (fv2 •? Iris.Std.PartialMap.get? (M := AddrMapF) z k) := by
        rw [Heap.get?_op, Hk]
        cases Iris.Std.PartialMap.get? (M := AddrMapF) z k <;> rfl
      obtain ⟨mc, c_rem, hm, hval, hmatch⟩ := Hrel k _ Hget1
      refine ⟨mc, Iris.Std.PartialMap.get? (M := AddrMapF) z k • c_rem, hm, ?_, ?_⟩
      · rw [← opM_assoc_cellFrag]; exact hval
      · rw [← opM_assoc_cellFrag]; exact hmatch)
    (rel_validN := fun n m f Hrel k => by
      cases h : Iris.Std.PartialMap.get? (M := AddrMapF) f k with
      | none => trivial
      | some fv =>
        obtain ⟨mc, c_rem, _, hv, _⟩ := Hrel k fv h
        exact (valid_of_valid_opM hv).validN)
    (rel_unit := fun _ => by
      refine ⟨⟨∅⟩, fun a fv h => ?_⟩
      simp [UORA.unit, Heap.unit, Iris.Std.LawfulPartialMap.get?_empty (M := AddrMapF)] at h)

instance instIsViewRelDiscrete : IsViewRelDiscrete NaHeapR where
  discrete _ _ _ h := h

theorem unit (n : Nat) (m : NaHeapModel) : NaHeapR n m UORA.unit := by
  intro a fv h
  simp [UORA.unit, Heap.unit, Iris.Std.LawfulPartialMap.get?_empty (M := AddrMapF)] at h

end NaHeapR

/-- Discrete `View` CMRA for non-atomic race-detecting heap cells. -/
abbrev NaHeapView : Type := View NaHeapR

/-! ## Section 4: Ghost State Typeclasses (`PLGpreS`, `PLGS`) and Canonical `PLS` -/

/-- Pre-initialization ghost functors for `PL.Iris`:
    invariants + two `GhostMapG` instances (functions, block sizes) + discrete `NaHeapView`. -/
class PLGpreS (hlc : outParam HasLC) (GF : BundledGFunctors) extends InvGpreS GF where
  fn_pre : GhostMapG GF FunName FunDecl FnEnvF
  size_pre : GhostMapG GF BlockId Nat MemF
  cell_pre : ElemG GF (constOF NaHeapView)

attribute [reducible, instance] PLGpreS.fn_pre
attribute [reducible, instance] PLGpreS.size_pre
attribute [reducible, instance] PLGpreS.cell_pre

/-- Ghost state for `PL.Iris`, storing the ghost names of the function, block-size, and cell resources. -/
class PLGS (hlc : outParam HasLC) (GF : BundledGFunctors) extends PLGpreS hlc GF where
  -- Not an instance on purpose to avoid diamonds with `IrisGS_gen`
  [invGS : InvGS_gen hlc GF]
  fnName : GName
  sizeName : GName
  cellName : GName

/-- Canonical `BundledGFunctors` bundle for `PL.Iris`. -/
def PLS : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView FunName (Agree (DiscreteO FunDecl)) FnEnvF)⟩
  | 5 => ⟨constOF (HeapView BlockId (Agree (DiscreteO Nat)) MemF)⟩
  | 6 => ⟨constOF NaHeapView⟩
  | _ => ⟨constOF Unit⟩

instance instPLGpreS_PLS : PLGpreS HasLC.hasLC PLS where
  toWsatGpreS := by constructor; exists 0; exists 1; exists 2
  toLcGpreS := by constructor; exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨6, rfl⟩

/-! ## Section 5: Ghost Resources (`f ↦fn fd`, `bi ↦sz{dq} sz`, `addr ↦cell{dq} c`, `addr ↦slice{dq} vs`) -/

section Resources

variable {hlc : HasLC} {GF : BundledGFunctors} [PLGS hlc GF]

/-- **Persistent function points-to** `f ↦fn fd`:
    asserts that function `f` is bound to declaration `fd` in the immutable function environment. -/
def pointsToFn (f : FunName) (fd : FunDecl) : IProp GF :=
  (PLGS.fnName GF) ↪◯MAP[f]{.discard} fd

notation:50 f:50 " ↦fn " fd:50 => pointsToFn f fd

/-- **Fractional block-size token** `bi ↦sz{dq} sz`:
    asserts that block `bi` is currently allocated with total cell length `sz`.
    Since block IDs can be reused after deallocation, this token is `DFrac`-tional
    and non-persistent by default (`dq = .own 1` is required to deallocate `bi`). -/
def blockSize (bi : BlockId) (dq : DFrac) (sz : Nat) : IProp GF :=
  (PLGS.sizeName GF) ↪◯MAP[bi]{dq} sz

notation:50 bi:50 " ↦sz{" dq "} " sz:50 => blockSize bi dq sz
notation:50 bi:50 " ↦sz " sz:50 => blockSize bi (DFrac.own 1) sz

private def cellElem (dq : DFrac) (n : Nat) (c : Cell) : CellFrag :=
  .inr (dq, ⟨n⟩, toAgree ⟨c⟩)

private def writeElem : CellFrag :=
  .inl (Excl.excl ⟨()⟩)

private def naHeapAuth (m_cell : AddrMapF MemCell) : IProp GF :=
  iOwn (E := PLGpreS.cell_pre) (PLGS.cellName GF) (View.Auth (R := NaHeapR) (.own 1) ⟨m_cell⟩)

private def naHeapFrag (addr : Addr) (cf : CellFrag) : IProp GF :=
  iOwn (E := PLGpreS.cell_pre) (PLGS.cellName GF)
    (View.Frag (R := NaHeapR) (Iris.Std.PartialMap.singleton addr cf))

/-- **Non-atomic fractional cell points-to** `addr ↦cell{dq} c`:
    asserts ownership of fraction `dq` of the single memory cell at `addr = ⟨bi, off⟩`
    storing `c : Cell`. -/
def pointsToCell (addr : Addr) (dq : DFrac) (c : Cell) : IProp GF :=
  naHeapFrag addr (cellElem dq 0 c)

notation:50 addr:50 " ↦cell{" dq "} " c:50 => pointsToCell addr dq c
notation:50 addr:50 " ↦cell " c:50 => pointsToCell addr (DFrac.own 1) c
notation:50 addr:50 " ↦na{" dq "} " c:50 => pointsToCell addr dq c
notation:50 addr:50 " ↦na " c:50 => pointsToCell addr (DFrac.own 1) c

/-- **Non-atomic fractional contiguous slice points-to** `addr ↦slice{dq} vs`:
    asserts ownership of fraction `dq` of `vs.length` contiguous cells starting at `addr`. -/
def pointsToSlice (addr : Addr) (dq : DFrac) : PLVal → IProp GF
  | [] => iprop(True)
  | c :: vs => iprop((addr ↦cell{dq} c) ∗ pointsToSlice (addr.shift 1) dq vs)

notation:50 addr:50 " ↦slice{" dq "} " vs:50 => pointsToSlice addr dq vs
notation:50 addr:50 " ↦slice " vs:50 => pointsToSlice addr (DFrac.own 1) vs
notation:50 addr:50 " ↦na_slice{" dq "} " vs:50 => pointsToSlice addr dq vs
notation:50 addr:50 " ↦na_slice " vs:50 => pointsToSlice addr (DFrac.own 1) vs

/-- **Heterogeneous fractional contiguous slice points-to** `pointsToSliceHet addr dcs`:
    each cell `i` may carry its own independent `DFrac` fraction `dcs[i].1` and value `dcs[i].2`. -/
def pointsToSliceHet (addr : Addr) : List (DFrac × Cell) → IProp GF
  | [] => iprop(True)
  | (dq, c) :: dcs => iprop((addr ↦cell{dq} c) ∗ pointsToSliceHet (addr.shift 1) dcs)

/-- Active non-atomic read-lock token for a single cell at `addr`. -/
def readActiveCell (addr : Addr) (dq : DFrac) (c : Cell) : IProp GF :=
  naHeapFrag addr (cellElem dq 1 c)

/-- Active non-atomic read-lock token for a homogeneous slice `vs` at `addr`. -/
def readActiveSlice (addr : Addr) (dq : DFrac) : PLVal → IProp GF
  | [] => iprop(True)
  | c :: vs => iprop(readActiveCell addr dq c ∗ readActiveSlice (addr.shift 1) dq vs)

/-- Active non-atomic read-lock token for a heterogeneous slice `dcs` at `addr`. -/
def readActiveSliceHet (addr : Addr) : List (DFrac × Cell) → IProp GF
  | [] => iprop(True)
  | (dq, c) :: dcs => iprop(readActiveCell addr dq c ∗ readActiveSliceHet (addr.shift 1) dcs)

/-- Active non-atomic exclusive write-lock token for a single cell at `addr`. -/
def writeActiveCell (addr : Addr) : IProp GF :=
  naHeapFrag addr writeElem

/-- Active non-atomic exclusive write-lock token for `sz` contiguous cells starting at `addr`. -/
def writeActiveSlice (addr : Addr) : Nat → IProp GF
  | 0 => iprop(True)
  | sz + 1 => iprop(writeActiveCell addr ∗ writeActiveSlice (addr.shift 1) sz)

/-- State interpretation `PLStateInterp σ` for `PL.Iris`:
    owns the authoritative function map `σ.fns` (discarded/read-only), the authoritative
    block-size map `m_sz`, and the authoritative `NaHeapView` cell map `m_cell`,
    tied to `σ.heap` via `HeapConsistent σ.heap m_sz m_cell`. -/
def PLStateInterp (σ : RtState) : IProp GF := iprop%
  ∃ (m_sz : MemF Nat) (m_cell : AddrMapF MemCell),
    ⌜HeapConsistent σ.heap m_sz m_cell⌝ ∗
    ((PLGS.fnName GF) ↪●MAP{.discard} σ.fns) ∗
    ((PLGS.sizeName GF) ↪●MAP m_sz) ∗
    naHeapAuth m_cell

/-! ### Algebraic Instances & Lemmas for `pointsToFn`, `blockSize`, `pointsToCell`, `pointsToSlice`, `pointsToSliceHet` -/

instance instTimelessPointsToFn (f : FunName) (fd : FunDecl) :
    BI.Timeless (PROP := IProp GF) (f ↦fn fd) := by
  unfold pointsToFn; infer_instance

instance instPersistentPointsToFn (f : FunName) (fd : FunDecl) :
    BI.Persistent (PROP := IProp GF) (f ↦fn fd) := by
  unfold pointsToFn; infer_instance

instance instTimelessBlockSize (bi : BlockId) (dq : DFrac) (sz : Nat) :
    BI.Timeless (PROP := IProp GF) (bi ↦sz{dq} sz) := by
  unfold blockSize; infer_instance

instance instPersistentBlockSizeDiscard (bi : BlockId) (sz : Nat) :
    BI.Persistent (PROP := IProp GF) (bi ↦sz{.discard} sz) := by
  unfold blockSize; infer_instance

instance instFractionalBlockSize (bi : BlockId) (sz : Nat) :
    Fractional (PROP := IProp GF) (fun q => bi ↦sz{.own q} sz) :=
  inferInstanceAs (Fractional (fun q => (PLGS.sizeName GF) ↪◯MAP[bi]{.own q} sz))

instance instAsFractionalBlockSize (bi : BlockId) (sz : Nat) (q : Qp) :
    AsFractional (PROP := IProp GF) (bi ↦sz{.own q} sz) ioΦ (fun q => bi ↦sz{.own q} sz) ioq q :=
  inferInstanceAs
    (AsFractional ((PLGS.sizeName GF) ↪◯MAP[bi]{.own q} sz) ioΦ (fun q => (PLGS.sizeName GF) ↪◯MAP[bi]{.own q} sz) ioq q)

instance (priority := high) instFrameBlockSize (p : Bool) (bi : BlockId) (sz : Nat) (q₁ q₂ r : Qp)
    [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (bi ↦sz{.own q₁} sz) (bi ↦sz{.own q₂} sz) (bi ↦sz{.own r} sz) :=
  frame_fractional (fun q => bi ↦sz{.own q} sz) q₁ q₂ r

theorem blockSize_ne {bi₁ bi₂ : BlockId} {dq : DFrac} {sz₁ sz₂ : Nat} :
    ⊢@{IProp GF} (bi₁ ↦sz sz₁) -∗ (bi₂ ↦sz{dq} sz₂) -∗ ⌜bi₁ ≠ bi₂⌝ := by
  unfold blockSize
  iapply ghost_map_elem_ne

theorem blockSize_persist {bi : BlockId} {q : Qp} {sz : Nat} :
    (bi ↦sz{.own q} sz) ⊢@{IProp GF} |==> (bi ↦sz{.discard} sz) := by
  unfold blockSize
  iapply ghost_map_elem_persist

private theorem cellElem_op (dq₁ dq₂ : DFrac) (n₁ n₂ : Nat) (c : Cell) :
    (cellElem (dq₁ • dq₂) (n₁ + n₂) c : CellFrag) = cellElem dq₁ n₁ c • cellElem dq₂ n₂ c := by
  simp only [cellElem]
  change Csum.inr (dq₁ • dq₂, (⟨n₁ + n₂⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell)) =
    Csum.inr (dq₁ • dq₂, (⟨n₁ + n₂⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell) • toAgree (⟨c⟩ : DiscreteO Cell))
  rw [Agree.idemp]

@[simp] private theorem cellElem_op_inl (dq : DFrac) (n : Nat) (c : Cell) (e : Excl (DiscreteO Unit)) :
    (cellElem dq n c : CellFrag) • Csum.inl e = Csum.invalid := rfl

@[simp] private theorem cellElem_op_invalid (dq : DFrac) (n : Nat) (c : Cell) :
    (cellElem dq n c : CellFrag) • Csum.invalid = Csum.invalid := rfl

@[simp] private theorem writeElem_op_inr (p : DFrac × NatAdd × Agree (DiscreteO Cell)) :
    (writeElem : CellFrag) • Csum.inr p = Csum.invalid := rfl

@[simp] private theorem writeElem_op_inl (e : Excl (DiscreteO Unit)) :
    (writeElem : CellFrag) • Csum.inl e = Csum.inl Excl.invalid := by
  cases e <;> rfl

@[simp] private theorem writeElem_op_invalid :
    (writeElem : CellFrag) • Csum.invalid = Csum.invalid := rfl

@[simp] private theorem valid_csum_invalid_iff :
    (✓ (Csum.invalid : CellFrag)) ↔ False := Iff.rfl

@[simp] private theorem valid_csum_inl_excl_invalid_iff :
    (✓ (Csum.inl (Excl.invalid : Excl (DiscreteO Unit)) : CellFrag)) ↔ False := Iff.rfl

private theorem naHeapFrag_op (addr : Addr) (cf₁ cf₂ : CellFrag) :
    naHeapFrag (GF := GF) addr (cf₁ • cf₂) ⊣⊢ naHeapFrag addr cf₁ ∗ naHeapFrag addr cf₂ := by
  unfold naHeapFrag
  refine .trans ?_ iOwn_op
  refine BIBase.BiEntails.of_eq ?_
  rw [← View.frag_op_eq, Heap.singleton_op_singleton]

instance instTimelessPointsToCell (addr : Addr) (dq : DFrac) (c : Cell) :
    BI.Timeless (PROP := IProp GF) (addr ↦cell{dq} c) := by
  unfold pointsToCell naHeapFrag cellElem; infer_instance

instance instTimelessReadActiveCell (addr : Addr) (dq : DFrac) (c : Cell) :
    BI.Timeless (PROP := IProp GF) (readActiveCell addr dq c) := by
  unfold readActiveCell naHeapFrag cellElem; infer_instance

instance instTimelessWriteActiveCell (addr : Addr) :
    BI.Timeless (PROP := IProp GF) (writeActiveCell addr) := by
  unfold writeActiveCell naHeapFrag writeElem; infer_instance

instance instCoreIdCellFragDiscard (c : Cell) :
    ORA.CoreId (cellElem .discard 0 c) where
  core_id := by
    have hc₁ : ORA.pcore DFrac.discard = some DFrac.discard := ORA.CoreId.core_id
    have hc₂ : ORA.pcore (⟨0⟩ : NatAdd) = some (⟨0⟩ : NatAdd) := ORA.CoreId.core_id
    have hc₃ : ORA.pcore (toAgree (⟨c⟩ : DiscreteO Cell)) = some (toAgree (⟨c⟩ : DiscreteO Cell)) :=
      ORA.CoreId.core_id
    change Option.map Csum.inr (do
      let a ← ORA.pcore DFrac.discard
      let b ← (do let a' ← ORA.pcore (⟨0⟩ : NatAdd); let b' ← ORA.pcore (toAgree (⟨c⟩ : DiscreteO Cell)); pure (a', b'))
      pure (a, b)) = some (cellElem .discard 0 c)
    rw [hc₁, hc₂, hc₃]; rfl

instance instPersistentPointsToCellDiscard (addr : Addr) (c : Cell) :
    BI.Persistent (PROP := IProp GF) (addr ↦cell{.discard} c) := by
  unfold pointsToCell naHeapFrag; infer_instance

instance instFractionalPointsToCell (addr : Addr) (c : Cell) :
    Fractional (PROP := IProp GF) (fun q => addr ↦cell{.own q} c) where
  fractional p q := by
    unfold pointsToCell
    rw [show DFrac.own (p + q) = DFrac.own p • DFrac.own q from rfl]
    rw [show (0 : Nat) = 0 + 0 from rfl, cellElem_op]
    exact naHeapFrag_op addr (cellElem (.own p) 0 c) (cellElem (.own q) 0 c)

instance instAsFractionalPointsToCell (addr : Addr) (c : Cell) (q : Qp) :
    AsFractional (PROP := IProp GF) (addr ↦cell{.own q} c) ioΦ (fun q => addr ↦cell{.own q} c) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := instFractionalPointsToCell addr c

instance (priority := high) instFramePointsToCell (p : Bool) (addr : Addr) (c : Cell) (q₁ q₂ r : Qp)
    [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (addr ↦cell{.own q₁} c) (addr ↦cell{.own q₂} c) (addr ↦cell{.own r} c) :=
  frame_fractional (fun q => addr ↦cell{.own q} c) q₁ q₂ r

theorem pointsToCell_valid_2 {addr : Addr} {dq₁ dq₂ : DFrac} {c₁ c₂ : Cell} :
    (addr ↦cell{dq₁} c₁) ∗ (addr ↦cell{dq₂} c₂) ⊢@{IProp GF} ⌜✓ (dq₁ • dq₂) ∧ c₁ = c₂⌝ := by
  unfold pointsToCell naHeapFrag
  iintro ⟨H1, H2⟩
  ihave %hv := (iOwn_cmraValid_op (γ := PLGS.cellName GF)) $$ [$H1 $H2]
  ipureintro
  rw [← View.frag_op_eq, Heap.singleton_op_singleton] at hv
  obtain ⟨_, hrel⟩ := (View.frag_valid_iff.mp hv) 0
  have hget : Iris.Std.PartialMap.get? (M := AddrMapF)
      (Iris.Std.PartialMap.singleton addr (cellElem dq₁ 0 c₁ • cellElem dq₂ 0 c₂)) addr =
      some (cellElem dq₁ 0 c₁ • cellElem dq₂ 0 c₂) := by
    rw [Iris.Std.LawfulPartialMap.get?_singleton_eq rfl]
  obtain ⟨mc, c_rem, _, hf_val, _⟩ := hrel addr _ hget
  have hv_op := NaHeapR.valid_of_valid_opM hf_val
  change ✓ (Csum.inr (dq₁ • dq₂, (⟨0 + 0⟩ : NatAdd), toAgree (⟨c₁⟩ : DiscreteO Cell) • toAgree (⟨c₂⟩ : DiscreteO Cell))) at hv_op
  rcases hv_op with ⟨hv_dq, _, hv_ag⟩
  exact ⟨hv_dq, congrArg DiscreteO.car (Agree.toAgree_inj (Agree.op_inv hv_ag))⟩

theorem pointsToCell_agree {addr : Addr} {dq₁ dq₂ : DFrac} {c₁ c₂ : Cell} :
    (addr ↦cell{dq₁} c₁) ∗ (addr ↦cell{dq₂} c₂) ⊢@{IProp GF} ⌜c₁ = c₂⌝ := by
  iintro H
  icases pointsToCell_valid_2 $$ H with ⟨-, $⟩

theorem pointsToCell_persist {addr : Addr} {q : Qp} {c : Cell} :
    (addr ↦cell{.own q} c) ⊢@{IProp GF} |==> (addr ↦cell{.discard} c) := by
  unfold pointsToCell naHeapFrag
  iintro H
  iapply iOwn_update $$ H
  refine View.frag_update fun ⟨m⟩ n bf Hrel => ?_
  intro a fv Ha
  rw [Heap.get?_op] at Ha
  by_cases h : a = addr
  · subst h
    rw [Iris.Std.LawfulPartialMap.get?_singleton_eq rfl] at Ha
    have Hrel_addr := Hrel a (cellElem (.own q) 0 c •? Iris.Std.PartialMap.get? (M := AddrMapF) bf a) (by
      rw [Heap.get?_op, Iris.Std.LawfulPartialMap.get?_singleton_eq rfl]
      cases Iris.Std.PartialMap.get? (M := AddrMapF) bf a <;> rfl)
    obtain ⟨mc, c_rem, hm, hval, hmatch⟩ := Hrel_addr
    have hfv : fv = cellElem DFrac.discard 0 c •? Iris.Std.PartialMap.get? (M := AddrMapF) bf a := by
      cases hbf : Iris.Std.PartialMap.get? (M := AddrMapF) bf a
      · rw [hbf] at Ha; exact (Option.some.inj Ha).symm
      · rw [hbf] at Ha; exact (Option.some.inj Ha).symm
    refine ⟨mc, c_rem, hm, ?_, ?_⟩
    · rw [hfv, NaHeapR.opM_assoc_cellFrag]
      rw [NaHeapR.opM_assoc_cellFrag] at hval
      cases hrem : Iris.Std.PartialMap.get? (M := AddrMapF) bf a • c_rem with
      | none =>
        refine ⟨DFrac.valid_discard, trivial, Agree.toAgree_valid⟩
      | some f_rem =>
        rw [hrem] at hval
        cases f_rem with
        | inl _ => simp [ORA.op?] at hval
        | invalid => simp [ORA.op?] at hval
        | inr p =>
          rcases p with ⟨dq_r, n_r, ag_r⟩
          change ✓ (Csum.inr (DFrac.own q • dq_r, (⟨0⟩ : NatAdd) • n_r, toAgree (⟨c⟩ : DiscreteO Cell) • ag_r)) at hval
          rcases hval with ⟨hv_dq, hv_rest⟩
          change ✓ (Csum.inr (DFrac.discard • dq_r, (⟨0⟩ : NatAdd) • n_r, toAgree (⟨c⟩ : DiscreteO Cell) • ag_r))
          exact ⟨DFrac.update_discard 0 (some dq_r) hv_dq, hv_rest⟩
    · rw [hfv, NaHeapR.opM_assoc_cellFrag]
      rw [NaHeapR.opM_assoc_cellFrag] at hmatch
      cases hrem : Iris.Std.PartialMap.get? (M := AddrMapF) bf a • c_rem with
      | none =>
        rw [hrem] at hmatch
        cases hst : mc.state <;> simp only [hst, ORA.op?] at hmatch ⊢
        · rcases hmatch with ⟨_, h_eq⟩
          change cellElem (.own q) 0 c = cellElem _ 0 mc.val at h_eq
          injection h_eq with h_eq'
          have h_ag := congrArg (fun x => x.2.2) h_eq'
          dsimp only at h_ag
          exact ⟨DFrac.discard, by
            change Csum.inr (DFrac.discard, (⟨0⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell)) =
              Csum.inr (DFrac.discard, ⟨0⟩, toAgree ⟨mc.val⟩)
            rw [h_ag]⟩
        · rcases hmatch with ⟨_, h_eq⟩
          change cellElem (.own q) 0 c = cellElem _ _ mc.val at h_eq
          injection h_eq with h_eq'
          have h_n := congrArg (fun x => x.2.1.val) h_eq'
          exact absurd h_n (Nat.ne_of_lt (Subtype.property _))
        · change cellElem (.own q) 0 c = Csum.inl _ at hmatch
          exact absurd hmatch (by nofun)
      | some f_rem =>
        rw [hrem] at hmatch
        cases f_rem with
        | inl _ => cases hst : mc.state <;> simp [hst, ORA.op?] at hmatch
        | invalid => cases hst : mc.state <;> simp [hst, ORA.op?] at hmatch
        | inr p =>
          rcases p with ⟨dq_r, n_r, ag_r⟩
          cases hst : mc.state <;> simp only [hst, ORA.op?] at hmatch ⊢
          · rcases hmatch with ⟨dq_t, h_eq⟩
            change Csum.inr (DFrac.own q • dq_r, (⟨0⟩ : NatAdd) • n_r, toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
              Csum.inr (dq_t, ⟨0⟩, toAgree ⟨mc.val⟩) at h_eq
            injection h_eq with h_eq'
            have h_n := congrArg (fun x => x.2.1) h_eq'
            have h_ag := congrArg (fun x => x.2.2) h_eq'
            dsimp only at h_n h_ag
            exact ⟨DFrac.discard • dq_r, by
              change Csum.inr (DFrac.discard • dq_r, (⟨0⟩ : NatAdd) • n_r, toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
                Csum.inr (DFrac.discard • dq_r, ⟨0⟩, toAgree ⟨mc.val⟩)
              rw [h_n, h_ag]⟩
          · rcases hmatch with ⟨dq_t, h_eq⟩
            change Csum.inr (DFrac.own q • dq_r, (⟨0⟩ : NatAdd) • n_r, toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
              Csum.inr (dq_t, ⟨_⟩, toAgree ⟨mc.val⟩) at h_eq
            injection h_eq with h_eq'
            have h_n := congrArg (fun x => x.2.1) h_eq'
            have h_ag := congrArg (fun x => x.2.2) h_eq'
            dsimp only at h_n h_ag
            exact ⟨DFrac.discard • dq_r, by
              change Csum.inr (DFrac.discard • dq_r, (⟨0⟩ : NatAdd) • n_r, toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
                Csum.inr (DFrac.discard • dq_r, ⟨_⟩, toAgree ⟨mc.val⟩)
              rw [h_n, h_ag]⟩
          · change Csum.inr _ = Csum.inl _ at hmatch
            exact absurd hmatch (by nofun)
  · rw [Iris.Std.LawfulPartialMap.get?_singleton_ne (Ne.symm h)] at Ha
    have Ha' : Iris.Std.PartialMap.get? (M := AddrMapF)
        ((Iris.Std.PartialMap.singleton (M := AddrMapF) addr (cellElem (.own q) 0 c)) • bf) a = some fv := by
      rw [Heap.get?_op, Iris.Std.LawfulPartialMap.get?_singleton_ne (Ne.symm h)]
      exact Ha
    exact Hrel a fv Ha'

@[simp]
theorem pointsToSlice_nil (addr : Addr) (dq : DFrac) :
    (addr ↦slice{dq} [] : IProp GF) = iprop(True) := rfl

@[simp]
theorem pointsToSlice_cons (addr : Addr) (dq : DFrac) (c : Cell) (vs : PLVal) :
    (addr ↦slice{dq} (c :: vs) : IProp GF) = iprop((addr ↦cell{dq} c) ∗ ((addr.shift 1) ↦slice{dq} vs)) := rfl

theorem pointsToSlice_singleton (addr : Addr) (dq : DFrac) (c : Cell) :
    (addr ↦slice{dq} [c]) ⊣⊢@{IProp GF} (addr ↦cell{dq} c) := by
  simp only [pointsToSlice_cons, pointsToSlice_nil, BI.sep_true]

theorem pointsToSlice_append (addr : Addr) (dq : DFrac) (vs₁ vs₂ : PLVal) :
    (addr ↦slice{dq} (vs₁ ++ vs₂)) ⊣⊢@{IProp GF}
      (addr ↦slice{dq} vs₁) ∗ ((addr.shift vs₁.length) ↦slice{dq} vs₂) := by
  induction vs₁ generalizing addr with
  | nil =>
    simp only [List.nil_append, pointsToSlice_nil, List.length_nil, Addr.shift_zero]
    exact BI.true_sep.symm
  | cons c vs₁ ih =>
    simp only [List.cons_append, pointsToSlice_cons, List.length_cons]
    have hshift : (addr.shift 1).shift vs₁.length = addr.shift (vs₁.length + 1) := by
      rw [Addr.shift_shift, Nat.add_comm]
    rw [← hshift]
    exact ⟨(BI.sep_mono .rfl (ih (addr.shift 1)).1).trans BI.sep_assoc.2,
           BI.sep_assoc.1.trans (BI.sep_mono .rfl (ih (addr.shift 1)).2)⟩

instance instTimelessPointsToSlice (addr : Addr) (dq : DFrac) :
    (vs : PLVal) → BI.Timeless (PROP := IProp GF) (addr ↦slice{dq} vs)
  | [] => by unfold pointsToSlice; infer_instance
  | c :: vs => by
    simp only [pointsToSlice_cons]
    haveI := instTimelessPointsToSlice (addr.shift 1) dq vs
    infer_instance

instance instPersistentPointsToSliceDiscard (addr : Addr) :
    (vs : PLVal) → BI.Persistent (PROP := IProp GF) (addr ↦slice{.discard} vs)
  | [] => by unfold pointsToSlice; infer_instance
  | c :: vs => by
    simp only [pointsToSlice_cons]
    haveI := instPersistentPointsToSliceDiscard (addr.shift 1) vs
    infer_instance

theorem pointsToSlice_persist {addr : Addr} {q : Qp} {vs : PLVal} :
    (addr ↦slice{.own q} vs) ⊢@{IProp GF} |==> (addr ↦slice{.discard} vs) := by
  induction vs generalizing addr with
  | nil =>
    simp only [pointsToSlice_nil]
    iintro _
    imodintro
    ipureintro
    trivial
  | cons c vs ih =>
    simp only [pointsToSlice_cons]
    iintro ⟨Hc, Hvs⟩
    imod pointsToCell_persist $$ Hc with Hc'
    imod ih (addr := addr.shift 1) $$ Hvs with Hvs'
    imodintro
    isplitl [Hc']
    · iexact Hc'
    · iexact Hvs'

@[simp]
theorem pointsToSliceHet_nil (addr : Addr) :
    (pointsToSliceHet (GF := GF) addr []) = iprop(True) := rfl

@[simp]
theorem pointsToSliceHet_cons (addr : Addr) (dq : DFrac) (c : Cell) (dcs : List (DFrac × Cell)) :
    (pointsToSliceHet (GF := GF) addr ((dq, c) :: dcs)) =
      iprop((addr ↦cell{dq} c) ∗ pointsToSliceHet (addr.shift 1) dcs) := rfl

theorem pointsToSliceHet_singleton (addr : Addr) (dq : DFrac) (c : Cell) :
    pointsToSliceHet (GF := GF) addr [(dq, c)] ⊣⊢ (addr ↦cell{dq} c) := by
  simp only [pointsToSliceHet_cons, pointsToSliceHet_nil, BI.sep_true]

theorem pointsToSliceHet_append (addr : Addr) (dcs₁ dcs₂ : List (DFrac × Cell)) :
    pointsToSliceHet (GF := GF) addr (dcs₁ ++ dcs₂) ⊣⊢
      pointsToSliceHet addr dcs₁ ∗ pointsToSliceHet (addr.shift dcs₁.length) dcs₂ := by
  induction dcs₁ generalizing addr with
  | nil =>
    simp only [List.nil_append, pointsToSliceHet_nil, List.length_nil, Addr.shift_zero]
    exact BI.true_sep.symm
  | cons hd dcs₁ ih =>
    rcases hd with ⟨dq, c⟩
    simp only [List.cons_append, pointsToSliceHet_cons, List.length_cons]
    have hshift : (addr.shift 1).shift dcs₁.length = addr.shift (dcs₁.length + 1) := by
      rw [Addr.shift_shift, Nat.add_comm]
    rw [← hshift]
    exact ⟨(BI.sep_mono .rfl (ih (addr.shift 1)).1).trans BI.sep_assoc.2,
           BI.sep_assoc.1.trans (BI.sep_mono .rfl (ih (addr.shift 1)).2)⟩

theorem pointsToSlice_eq_het (addr : Addr) (dq : DFrac) (vs : PLVal) :
    (addr ↦slice{dq} vs) ⊣⊢@{IProp GF} pointsToSliceHet addr (vs.map (dq, ·)) := by
  induction vs generalizing addr with
  | nil => exact .rfl
  | cons c vs ih =>
    simp only [pointsToSlice_cons, List.map_cons, pointsToSliceHet_cons]
    exact ⟨BI.sep_mono .rfl (ih (addr.shift 1)).1, BI.sep_mono .rfl (ih (addr.shift 1)).2⟩

instance instTimelessPointsToSliceHet (addr : Addr) :
    (dcs : List (DFrac × Cell)) → BI.Timeless (PROP := IProp GF) (pointsToSliceHet addr dcs)
  | [] => by unfold pointsToSliceHet; infer_instance
  | (dq, c) :: dcs => by
    simp only [pointsToSliceHet_cons]
    haveI := instTimelessPointsToSliceHet (addr.shift 1) dcs
    infer_instance

@[simp]
theorem readActiveSlice_nil (addr : Addr) (dq : DFrac) :
    (readActiveSlice (GF := GF) addr dq []) = iprop(True) := rfl

@[simp]
theorem readActiveSlice_cons (addr : Addr) (dq : DFrac) (c : Cell) (vs : PLVal) :
    (readActiveSlice (GF := GF) addr dq (c :: vs)) =
      iprop(readActiveCell addr dq c ∗ readActiveSlice (addr.shift 1) dq vs) := rfl

@[simp]
theorem readActiveSliceHet_nil (addr : Addr) :
    (readActiveSliceHet (GF := GF) addr []) = iprop(True) := rfl

@[simp]
theorem readActiveSliceHet_cons (addr : Addr) (dq : DFrac) (c : Cell) (dcs : List (DFrac × Cell)) :
    (readActiveSliceHet (GF := GF) addr ((dq, c) :: dcs)) =
      iprop(readActiveCell addr dq c ∗ readActiveSliceHet (addr.shift 1) dcs) := rfl

theorem readActiveSlice_eq_het (addr : Addr) (dq : DFrac) (vs : PLVal) :
    readActiveSlice (GF := GF) addr dq vs ⊣⊢ readActiveSliceHet addr (vs.map (dq, ·)) := by
  induction vs generalizing addr with
  | nil => exact .rfl
  | cons c vs ih =>
    simp only [readActiveSlice_cons, List.map_cons, readActiveSliceHet_cons]
    exact ⟨BI.sep_mono .rfl (ih (addr.shift 1)).1, BI.sep_mono .rfl (ih (addr.shift 1)).2⟩

@[simp]
theorem writeActiveSlice_zero (addr : Addr) :
    (writeActiveSlice (GF := GF) addr 0) = iprop(True) := rfl

@[simp]
theorem writeActiveSlice_succ (addr : Addr) (sz : Nat) :
    (writeActiveSlice (GF := GF) addr (sz + 1)) =
      iprop(writeActiveCell addr ∗ writeActiveSlice (addr.shift 1) sz) := rfl

/-! ## Section 6: `NaHeapView` & `PLStateInterp` Lookup and Update Lemmas -/

private theorem naHeap_lookup {m_cell : AddrMapF MemCell} {addr : Addr} {cf : CellFrag} :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ naHeapFrag addr cf -∗
      ⌜∃ (mc : MemCell) (c_rem : Option CellFrag),
        Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = some mc ∧
        ✓ (cf •? c_rem) ∧
        match mc.state with
        | .writing   => cf •? c_rem = .inl (Excl.excl ⟨()⟩)
        | .idle      => ∃ dq_t, cf •? c_rem = .inr (dq_t, ⟨0⟩, toAgree ⟨mc.val⟩)
        | .reading k => ∃ dq_t, cf •? c_rem = .inr (dq_t, ⟨k.val⟩, toAgree ⟨mc.val⟩)⌝ := by
  unfold naHeapAuth naHeapFrag
  iintro Ha Hf
  ihave %hv := (iOwn_cmraValid_op (γ := PLGS.cellName GF)) $$ [$Ha $Hf]
  ipureintro
  have hrel := (View.auth_one_op_frag_valid_iff.mp hv) 0
  have hget : Iris.Std.PartialMap.get? (M := AddrMapF)
      (Iris.Std.PartialMap.singleton addr cf) addr = some cf :=
    Iris.Std.LawfulPartialMap.get?_singleton_eq rfl
  exact hrel addr cf hget

private theorem naHeap_lookup_keep {m_cell : AddrMapF MemCell} {addr : Addr} {cf : CellFrag} :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ naHeapFrag addr cf -∗
      naHeapAuth m_cell ∗ naHeapFrag addr cf ∗
      ⌜∃ (mc : MemCell) (c_rem : Option CellFrag),
        Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = some mc ∧
        ✓ (cf •? c_rem) ∧
        match mc.state with
        | .writing   => cf •? c_rem = .inl (Excl.excl ⟨()⟩)
        | .idle      => ∃ dq_t, cf •? c_rem = .inr (dq_t, ⟨0⟩, toAgree ⟨mc.val⟩)
        | .reading k => ∃ dq_t, cf •? c_rem = .inr (dq_t, ⟨k.val⟩, toAgree ⟨mc.val⟩)⌝ := by
  unfold naHeapAuth naHeapFrag
  iintro Ha Hf
  icombine Ha Hf gives %hv
  iframe Ha Hf
  ipureintro
  have hrel := (View.auth_one_op_frag_valid_iff.mp hv) 0
  have hget : Iris.Std.PartialMap.get? (M := AddrMapF)
      (Iris.Std.PartialMap.singleton addr cf) addr = some cf :=
    Iris.Std.LawfulPartialMap.get?_singleton_eq rfl
  exact hrel addr cf hget

private theorem naHeap_update {m_cell : AddrMapF MemCell} {addr : Addr} (mc' : MemCell)
    {cf cf' : CellFrag}
    (hloc : ∀ (mc : MemCell) (c_all : Option CellFrag),
      Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = some mc →
      ✓ (cf •? c_all) →
      (match mc.state with
       | .writing   => cf •? c_all = .inl (Excl.excl ⟨()⟩)
       | .idle      => ∃ dq_t, cf •? c_all = .inr (dq_t, ⟨0⟩, toAgree ⟨mc.val⟩)
       | .reading k => ∃ dq_t, cf •? c_all = .inr (dq_t, ⟨k.val⟩, toAgree ⟨mc.val⟩)) →
      ✓ (cf' •? c_all) ∧
      (match mc'.state with
       | .writing   => cf' •? c_all = .inl (Excl.excl ⟨()⟩)
       | .idle      => ∃ dq_t, cf' •? c_all = .inr (dq_t, ⟨0⟩, toAgree ⟨mc'.val⟩)
       | .reading k => ∃ dq_t, cf' •? c_all = .inr (dq_t, ⟨k.val⟩, toAgree ⟨mc'.val⟩))) :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ naHeapFrag addr cf ==∗
      naHeapAuth (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr mc') ∗ naHeapFrag addr cf' := by
  unfold naHeapAuth naHeapFrag
  iintro Ha Hf
  iapply iOwn_op.mp
  iapply (iOwn_update_op (γ := PLGS.cellName GF)) $$ [$Ha $Hf]
  refine View.auth_one_op_frag_update (R := NaHeapR) fun n bf Hrel a fv Ha => ?_
  rw [Heap.get?_op] at Ha
  by_cases h : a = addr
  · subst h
    rw [Iris.Std.LawfulPartialMap.get?_singleton_eq rfl] at Ha
    have hfv : fv = cf' •? Iris.Std.PartialMap.get? (M := AddrMapF) bf a := by
      cases hbf : Iris.Std.PartialMap.get? (M := AddrMapF) bf a
      · rw [hbf] at Ha; exact (Option.some.inj Ha).symm
      · rw [hbf] at Ha; exact (Option.some.inj Ha).symm
    have Hrel_a := Hrel a (cf •? Iris.Std.PartialMap.get? (M := AddrMapF) bf a) (by
      rw [Heap.get?_op, Iris.Std.LawfulPartialMap.get?_singleton_eq rfl]
      cases Iris.Std.PartialMap.get? (M := AddrMapF) bf a <;> rfl)
    obtain ⟨mc, c_rem, hm, hval, hmatch⟩ := Hrel_a
    rw [NaHeapR.opM_assoc_cellFrag] at hval hmatch
    obtain ⟨hval', hmatch'⟩ := hloc mc (Iris.Std.PartialMap.get? (M := AddrMapF) bf a • c_rem) hm hval hmatch
    refine ⟨mc', c_rem, Iris.Std.LawfulPartialMap.get?_insert_eq rfl, ?_, ?_⟩
    · rw [hfv, NaHeapR.opM_assoc_cellFrag]; exact hval'
    · rw [hfv, NaHeapR.opM_assoc_cellFrag]; exact hmatch'
  · rw [Iris.Std.LawfulPartialMap.get?_singleton_ne (Ne.symm h)] at Ha
    have Ha' : Iris.Std.PartialMap.get? (M := AddrMapF)
        (Iris.Std.PartialMap.singleton addr cf • bf) a = some fv := by
      rw [Heap.get?_op, Iris.Std.LawfulPartialMap.get?_singleton_ne (Ne.symm h)]
      exact Ha
    obtain ⟨mc, c_rem, hm, hval, hmatch⟩ := Hrel a fv Ha'
    exact ⟨mc, c_rem, by rw [Iris.Std.LawfulPartialMap.get?_insert_ne (Ne.symm h)]; exact hm, hval, hmatch⟩

private theorem naHeap_insert {m_cell : AddrMapF MemCell} {addr : Addr} (c : Cell)
    (hnone : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = none) :
    ⊢@{IProp GF} naHeapAuth m_cell ==∗
      naHeapAuth (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr { val := c, state := .idle }) ∗
      (addr ↦cell c) := by
  unfold naHeapAuth pointsToCell naHeapFrag cellElem
  iintro Ha
  iapply iOwn_op.mp
  iapply (iOwn_update (γ := PLGS.cellName GF)) $$ Ha
  refine View.auth_one_alloc (R := NaHeapR) fun n bf Hrel a fv Ha => ?_
  have hbf_none : Iris.Std.PartialMap.get? (M := AddrMapF) bf addr = none := by
    cases h : Iris.Std.PartialMap.get? (M := AddrMapF) bf addr with
    | none => rfl
    | some fv' =>
      obtain ⟨mc, _, hm, _, _⟩ := Hrel addr fv' h
      simp [hnone] at hm
  rw [Heap.get?_op] at Ha
  by_cases h : a = addr
  · subst h
    rw [Iris.Std.LawfulPartialMap.get?_singleton_eq rfl, hbf_none] at Ha
    cases Ha
    refine ⟨{ val := c, state := .idle }, none, Iris.Std.LawfulPartialMap.get?_insert_eq rfl, ?_, ?_⟩
    · refine ⟨?_, trivial, ?_⟩
      · simp [DFrac.valid_own]
      · exact Agree.toAgree_valid
    · exact ⟨DFrac.own 1, rfl⟩
  · rw [Iris.Std.LawfulPartialMap.get?_singleton_ne (Ne.symm h)] at Ha
    obtain ⟨mc, c_rem, hm, hval, hmatch⟩ := Hrel a fv Ha
    exact ⟨mc, c_rem, by rw [Iris.Std.LawfulPartialMap.get?_insert_ne (Ne.symm h)]; exact hm, hval, hmatch⟩

private theorem naHeap_delete {m_cell : AddrMapF MemCell} {addr : Addr} (c : Cell) :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ (addr ↦cell c) ==∗
      naHeapAuth (Iris.Std.PartialMap.delete (M := AddrMapF) m_cell addr) := by
  unfold naHeapAuth pointsToCell naHeapFrag
  iintro Ha Hf
  iapply (iOwn_update_op (γ := PLGS.cellName GF)) $$ [$Ha $Hf]
  refine View.auth_one_op_frag_dealloc (R := NaHeapR) fun n bf Hrel a fv Ha => ?_
  have hbf_none : Iris.Std.PartialMap.get? (M := AddrMapF) bf addr = none := by
    cases h : Iris.Std.PartialMap.get? (M := AddrMapF) bf addr with
    | none => rfl
    | some fv' =>
      have Hget : Iris.Std.PartialMap.get? (M := AddrMapF)
          (Iris.Std.PartialMap.singleton addr (cellElem (.own 1) 0 c) • bf) addr =
          some (cellElem (.own 1) 0 c • fv') := by
        rw [Heap.get?_op, Iris.Std.LawfulPartialMap.get?_singleton_eq rfl, h]; rfl
      obtain ⟨_, c_rem, _, hv, _⟩ := Hrel addr _ Hget
      have hv' := NaHeapR.valid_of_valid_opM hv
      cases fv' with
      | inl _ => simp at hv'
      | invalid => simp at hv'
      | inr p =>
        change ✓ (Csum.inr (DFrac.own 1 • p.1, (⟨0⟩ : NatAdd) • p.2.1, toAgree (⟨c⟩ : DiscreteO Cell) • p.2.2)) at hv'
        rcases hv' with ⟨hv_dq, _⟩
        exact False.elim (DFrac.own_whole_exclusive.exclusive0_l _ hv_dq.validN)
  have hne : a ≠ addr := by
    rintro rfl; rw [hbf_none] at Ha; cases Ha
  have Ha' : Iris.Std.PartialMap.get? (M := AddrMapF)
      (Iris.Std.PartialMap.singleton addr (cellElem (.own 1) 0 c) • bf) a = some fv := by
    rw [Heap.get?_op, Iris.Std.LawfulPartialMap.get?_singleton_ne (Ne.symm hne)]
    exact Ha
  obtain ⟨mc, c_rem, hm, hval, hmatch⟩ := Hrel a fv Ha'
  exact ⟨mc, c_rem, by rw [Iris.Std.LawfulPartialMap.get?_delete_ne (Ne.symm hne)]; exact hm, hval, hmatch⟩

/-- Look up a persistent function points-to `f ↦fn fd` in `PLStateInterp σ`. -/
theorem plStateInterp_fn_lookup {σ : RtState} {f : FunName} {fd : FunDecl} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (f ↦fn fd) -∗ ⌜σ.findFun? f = some fd⌝ := by
  unfold PLStateInterp pointsToFn RtState.findFun?
  iintro ⟨%m_sz, %m_cell, %_, Hfn, _, _⟩ Hpt
  iapply ghost_map_lookup $$ Hfn Hpt

/-- Look up a block-size token `bi ↦sz{dq} sz` in `PLStateInterp σ`. -/
theorem plStateInterp_blockSize_lookup {σ : RtState} {bi : BlockId} {dq : DFrac} {sz : Nat} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (bi ↦sz{dq} sz) -∗
      ⌜∃ mcs : List MemCell, RtMem.get? σ.heap bi = some mcs ∧ mcs.length = sz⌝ := by
  unfold PLStateInterp blockSize
  iintro ⟨%m_sz, %m_cell, %hcons, _, Hsz, _⟩ Hpt
  icases ghost_map_lookup $$ Hsz Hpt with %hget
  ipureintro
  exact (hcons.size_iff bi sz).mp hget

private theorem cellElem_valid_nat_irrelevance {dq : DFrac} {n₁ n₂ : Nat} {c : Cell}
    {c_rem : Option CellFrag} (hv : ✓ (cellElem dq n₁ c •? c_rem)) :
    ✓ (cellElem dq n₂ c •? c_rem) := by
  cases c_rem with
  | none => exact hv
  | some f => cases f <;> exact hv

private theorem cellElem_match_inv {mc : MemCell} {dq : DFrac} {n : Nat} {c : Cell}
    {c_rem : Option CellFrag}
    (hmatch : match mc.state with
      | .writing   => cellElem dq n c •? c_rem = .inl (Excl.excl ⟨()⟩)
      | .idle      => ∃ dq_t, cellElem dq n c •? c_rem = .inr (dq_t, ⟨0⟩, toAgree ⟨mc.val⟩)
      | .reading k => ∃ dq_t, cellElem dq n c •? c_rem = .inr (dq_t, ⟨k.val⟩, toAgree ⟨mc.val⟩)) :
    mc.val = c ∧
    match mc.state with
    | .writing => False
    | .idle => n = 0 ∧ (c_rem = none ∨ ∃ dq_r ag_r, c_rem = some (.inr (dq_r, ⟨0⟩, ag_r)) ∧ toAgree (⟨c⟩ : DiscreteO Cell) • ag_r = toAgree ⟨mc.val⟩)
    | .reading k => (c_rem = none ∧ k.val = n) ∨ ∃ dq_r n_r ag_r, c_rem = some (.inr (dq_r, ⟨n_r⟩, ag_r)) ∧ k.val = n + n_r ∧ toAgree (⟨c⟩ : DiscreteO Cell) • ag_r = toAgree ⟨mc.val⟩ := by
  cases hst : mc.state <;> simp only [hst] at hmatch ⊢
  · cases c_rem with
    | none =>
      rcases hmatch with ⟨_, h_eq⟩
      change Csum.inr (dq, (⟨n⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell)) =
        Csum.inr (_, ⟨0⟩, toAgree ⟨mc.val⟩) at h_eq
      injection h_eq with h_eq'
      have h_ag := congrArg (fun x => x.2.2) h_eq'
      have hn0 : n = 0 := congrArg (fun x => x.2.1.val) h_eq'
      have hvc : mc.val = c := congrArg DiscreteO.car (Agree.toAgree_inj h_ag.symm)
      exact ⟨hvc, hn0, Or.inl rfl⟩
    | some f_rem =>
      cases f_rem with
      | inl _ => simp [ORA.op?] at hmatch
      | invalid => simp [ORA.op?] at hmatch
      | inr p =>
        rcases p with ⟨dq_r, ⟨n_r⟩, ag_r⟩
        rcases hmatch with ⟨_, h_eq⟩
        change Csum.inr (dq • dq_r, (⟨n + n_r⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
          Csum.inr (_, ⟨0⟩, toAgree ⟨mc.val⟩) at h_eq
        injection h_eq with h_eq'
        have h_ag := congrArg (fun x => x.2.2) h_eq'
        have hsum : n + n_r = 0 := congrArg (fun x => x.2.1.val) h_eq'
        have h_inc : toAgree (⟨c⟩ : DiscreteO Cell) ≼ toAgree ⟨mc.val⟩ := ⟨ag_r, h_ag.symm⟩
        have hvc : mc.val = c := congrArg DiscreteO.car (Agree.toAgree_included.mp h_inc).symm
        have hn0 : n = 0 := by omega
        have hnr0 : n_r = 0 := by omega
        subst hnr0
        exact ⟨hvc, hn0, Or.inr ⟨dq_r, ag_r, rfl, h_ag⟩⟩
  · rename_i k
    cases c_rem with
    | none =>
      rcases hmatch with ⟨_, h_eq⟩
      change Csum.inr (dq, (⟨n⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell)) =
        Csum.inr (_, ⟨k.val⟩, toAgree ⟨mc.val⟩) at h_eq
      injection h_eq with h_eq'
      have h_ag := congrArg (fun x => x.2.2) h_eq'
      have hkn : k.val = n := (congrArg (fun x => x.2.1.val) h_eq').symm
      have hvc : mc.val = c := congrArg DiscreteO.car (Agree.toAgree_inj h_ag.symm)
      exact ⟨hvc, Or.inl ⟨rfl, hkn⟩⟩
    | some f_rem =>
      cases f_rem with
      | inl _ => simp [ORA.op?] at hmatch
      | invalid => simp [ORA.op?] at hmatch
      | inr p =>
        rcases p with ⟨dq_r, ⟨n_r⟩, ag_r⟩
        rcases hmatch with ⟨_, h_eq⟩
        change Csum.inr (dq • dq_r, (⟨n + n_r⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
          Csum.inr (_, ⟨k.val⟩, toAgree ⟨mc.val⟩) at h_eq
        injection h_eq with h_eq'
        have h_ag := congrArg (fun x => x.2.2) h_eq'
        have hkn : k.val = n + n_r := (congrArg (fun x => x.2.1.val) h_eq').symm
        have h_inc : toAgree (⟨c⟩ : DiscreteO Cell) ≼ toAgree ⟨mc.val⟩ := ⟨ag_r, h_ag.symm⟩
        have hvc : mc.val = c := congrArg DiscreteO.car (Agree.toAgree_included.mp h_inc).symm
        exact ⟨hvc, Or.inr ⟨dq_r, n_r, ag_r, rfl, hkn, h_ag⟩⟩
  · cases c_rem with
    | none => simp [ORA.op?, cellElem] at hmatch
    | some f_rem =>
      cases f_rem with
      | inl _ => simp [ORA.op?] at hmatch
      | invalid => simp [ORA.op?] at hmatch
      | inr p =>
        change Csum.inr _ = Csum.inl _ at hmatch
        exact absurd hmatch (by nofun)

/-- Look up a single cell points-to `addr ↦cell{dq} c` in `PLStateInterp σ`:
    proves block existence, bounds, `mc.val = c`, and `mc.state ≠ .writing`. -/
theorem plStateInterp_cell_lookup {σ : RtState} {addr : Addr} {dq : DFrac} {c : Cell} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦cell{dq} c) -∗
      ⌜∃ (mcs : List MemCell) (mc : MemCell),
        RtMem.get? σ.heap addr.blockId = some mcs ∧
        mcs[addr.offset]? = some mc ∧
        mc.val = c ∧ mc.state ≠ .writing⌝ := by
  unfold PLStateInterp pointsToCell
  iintro ⟨%m_sz, %m_cell, %hcons, _, _, Hcell⟩ Hpt
  icases naHeap_lookup $$ Hcell Hpt with ⟨%mc, %c_rem, %hget, %hval, %hmatch⟩
  ipureintro
  obtain ⟨mcs, hmcs, hget_off⟩ := (hcons.cell_iff addr mc).mp hget
  obtain ⟨hvc, hinv⟩ := cellElem_match_inv hmatch
  refine ⟨mcs, mc, hmcs, hget_off, hvc, ?_⟩
  intro hw; rw [hw] at hinv; exact hinv

/-- Transition a single cell `addr ↦cell{dq} c` to `readActiveCell addr dq c`, updating `σ` via `beginReadSlice`. -/
theorem plStateInterp_beginReadCell {σ : RtState} {addr : Addr} {dq : DFrac} {c : Cell} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦cell{dq} c) ==∗
      ∃ σ', ⌜σ.beginReadSlice addr 1 = some σ'⌝ ∗ PLStateInterp σ' ∗ readActiveCell addr dq c := by
  unfold PLStateInterp pointsToCell readActiveCell
  iintro ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩ Hpt
  icases naHeap_lookup $$ Hcell Hpt with ⟨%mc, %c_rem, %hget, %hval, %hmatch⟩
  obtain ⟨mcs, hmcs, hget_off⟩ := (hcons.cell_iff addr mc).mp hget
  obtain ⟨hmc_val, hinv⟩ := cellElem_match_inv hmatch
  have hs'_ex : ∃ s', mc.state.beginRead? = some s' := by
    cases hst : mc.state with
    | idle => exact ⟨_, rfl⟩
    | reading k => exact ⟨_, rfl⟩
    | writing => rw [hst] at hinv; exact False.elim hinv
  rcases hs'_ex with ⟨s', hs'⟩
  let mc' : MemCell := { val := mc.val, state := s' }
  have hmc_step : mc.beginRead? = some mc' := by simp [MemCell.beginRead?, hs', mc']
  imod naHeap_update mc' (cf := cellElem dq 0 c) (cf' := cellElem dq 1 c) (fun mc₀ c_all hm₀ hv₀ hmatch₀ => by
    rw [hm₀] at hget; cases Option.some.inj hget
    refine ⟨cellElem_valid_nat_irrelevance hv₀, ?_⟩
    have hinv₀ := (cellElem_match_inv hmatch₀).2
    cases hst₀ : mc.state with
    | writing => rw [hst₀] at hinv₀; exact False.elim hinv₀
    | idle =>
      rw [hst₀] at hinv₀ hs'
      injection hs' with hs''
      subst hs''
      rcases hinv₀ with ⟨_, rfl | ⟨dq_r, ag_r, rfl, h_ag⟩⟩
      · exact ⟨dq, by simp [mc', cellElem, ORA.op?, hmc_val]⟩
      · exact ⟨dq • dq_r, by
          change Csum.inr (dq • dq_r, (⟨1 + 0⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
            Csum.inr (dq • dq_r, ⟨1⟩, toAgree ⟨mc'.val⟩)
          simp [mc', h_ag]⟩
    | reading k =>
      rw [hst₀] at hinv₀ hs'
      injection hs' with hs''
      subst hs''
      rcases hinv₀ with ⟨rfl, hk0⟩ | ⟨dq_r, n_r, ag_r, rfl, hkn, h_ag⟩
      · exact ⟨dq, by
          change Csum.inr (dq, (⟨1⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell)) =
            Csum.inr (dq, ⟨k.val + 1⟩, toAgree ⟨mc'.val⟩)
          simp [mc', hk0, hmc_val]⟩
      · exact ⟨dq • dq_r, by
          change Csum.inr (dq • dq_r, (⟨1 + n_r⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
            Csum.inr (dq • dq_r, ⟨k.val + 1⟩, toAgree ⟨mc'.val⟩)
          simp [mc', h_ag, hkn, Nat.add_comm]⟩
    ) $$ Hcell Hpt with ⟨Hcell', Hpt'⟩
  imodintro
  let σ' : RtState := { σ with heap := RtMem.set σ.heap addr.blockId (mcs.set addr.offset mc') }
  iexists σ'
  have hread : σ.beginReadSlice addr 1 = some σ' := by
    simp [RtState.beginReadSlice, RtMem.beginReadSlice, hmcs,
      RtMem.beginReadSliceList_singleton_of_getElem? hget_off hmc_step, σ']
  iframe Hpt'
  isplit
  · ipureintro; exact hread
  · iexists m_sz, (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr mc')
    iframe Hfn Hsz Hcell'
    ipureintro
    exact hcons.update_cell mc' hmcs hget_off

/-- Transition a single `readActiveCell addr dq c` back to `addr ↦cell{dq} c`, updating `σ` via `endReadSlice`. -/
theorem plStateInterp_endReadCell {σ : RtState} {addr : Addr} {dq : DFrac} {c : Cell} :
    ⊢@{IProp GF} PLStateInterp σ -∗ readActiveCell addr dq c ==∗
      ∃ σ', ⌜σ.endReadSlice addr 1 = some ([c], σ')⌝ ∗ PLStateInterp σ' ∗ (addr ↦cell{dq} c) := by
  unfold PLStateInterp readActiveCell pointsToCell
  iintro ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩ Hpt
  icases naHeap_lookup $$ Hcell Hpt with ⟨%mc, %c_rem, %hget, %hval, %hmatch⟩
  obtain ⟨mcs, hmcs, hget_off⟩ := (hcons.cell_iff addr mc).mp hget
  obtain ⟨hmc_val, hinv⟩ := cellElem_match_inv hmatch
  have hmc_k : ∃ k : PosNat, mc.state = .reading k := by
    cases hst : mc.state with
    | idle => rw [hst] at hinv; omega
    | writing => rw [hst] at hinv; exact False.elim hinv
    | reading k => exact ⟨k, rfl⟩
  rcases hmc_k with ⟨⟨k, hk_pos⟩, hmc_st⟩
  have hs'_ex : ∃ s', mc.state.endRead? = some s' := by
    rw [hmc_st]
    rcases k with _ | _ | m
    · exact absurd hk_pos (Nat.lt_irrefl 0)
    · exact ⟨.idle, rfl⟩
    · exact ⟨.reading ⟨m + 1, Nat.succ_pos _⟩, rfl⟩
  rcases hs'_ex with ⟨s', hs'⟩
  let mc' : MemCell := { val := mc.val, state := s' }
  have hmc_step : mc.endRead? = some (c, mc') := by
    simp [MemCell.endRead?, hs', hmc_val, mc']
  imod naHeap_update mc' (cf := cellElem dq 1 c) (cf' := cellElem dq 0 c) (fun mc₀ c_all hm₀ hv₀ hmatch₀ => by
    rw [hm₀] at hget; cases Option.some.inj hget
    refine ⟨cellElem_valid_nat_irrelevance hv₀, ?_⟩
    have hinv₀ := (cellElem_match_inv hmatch₀).2
    rw [hmc_st] at hinv₀ hs'
    rcases hinv₀ with ⟨rfl, hk1⟩ | ⟨dq_r, n_r, ag_r, rfl, hkn, h_ag⟩
    · have hk1' : k = 1 := hk1
      subst hk1'
      injection hs' with hs''
      subst hs''
      exact ⟨dq, by simp [mc', cellElem, ORA.op?, hmc_val]⟩
    · have hkn' : k = 1 + n_r := hkn
      rcases k with _ | _ | m
      · exact absurd hk_pos (Nat.lt_irrefl 0)
      · have hn0 : n_r = 0 := by omega
        subst hn0
        injection hs' with hs''
        subst hs''
        exact ⟨dq • dq_r, by
          change Csum.inr (dq • dq_r, (⟨0 + 0⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
            Csum.inr (dq • dq_r, ⟨0⟩, toAgree ⟨mc'.val⟩)
          simp [mc', h_ag]⟩
      · have hnm : n_r = m + 1 := by omega
        injection hs' with hs''
        subst hs''
        exact ⟨dq • dq_r, by
          change Csum.inr (dq • dq_r, (⟨0 + n_r⟩ : NatAdd), toAgree (⟨c⟩ : DiscreteO Cell) • ag_r) =
            Csum.inr (dq • dq_r, ⟨m + 1⟩, toAgree ⟨mc'.val⟩)
          simp [mc', h_ag, hnm]⟩
    ) $$ Hcell Hpt with ⟨Hcell', Hpt'⟩
  imodintro
  let σ' : RtState := { σ with heap := RtMem.set σ.heap addr.blockId (mcs.set addr.offset mc') }
  iexists σ'
  have hread : σ.endReadSlice addr 1 = some ([c], σ') := by
    simp [RtState.endReadSlice, RtMem.endReadSlice, hmcs,
      RtMem.endReadSliceList_singleton_of_getElem? hget_off hmc_step, σ']
  iframe Hpt'
  isplit
  · ipureintro; exact hread
  · iexists m_sz, (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr mc')
    iframe Hfn Hsz Hcell'
    ipureintro
    exact hcons.update_cell mc' hmcs hget_off

/-- Begin reading a heterogeneous slice `pointsToSliceHet addr dcs` (`dcs ≠ []`). -/
theorem plStateInterp_beginReadSliceHet {σ : RtState} {addr : Addr} {dcs : List (DFrac × Cell)}
    (hne : dcs ≠ []) :
    ⊢@{IProp GF} PLStateInterp σ -∗ pointsToSliceHet addr dcs ==∗
      ∃ σ', ⌜σ.beginReadSlice addr dcs.length = some σ'⌝ ∗
        PLStateInterp σ' ∗ readActiveSliceHet addr dcs := by
  induction dcs generalizing σ addr with
  | nil => exact False.elim (hne rfl)
  | cons hd rest ih =>
    rcases hd with ⟨dq, c⟩
    cases rest with
    | nil =>
      simp only [pointsToSliceHet_cons, pointsToSliceHet_nil, readActiveSliceHet_cons,
        readActiveSliceHet_nil, List.length_singleton]
      iintro Hσ ⟨Hc, -⟩
      imod plStateInterp_beginReadCell $$ Hσ Hc with ⟨%σ', %hr, Hσ', Hc'⟩
      imodintro
      iexists σ'
      iframe Hσ' Hc'
      ipureintro; exact hr
    | cons hd₂ rest₂ =>
      rw [pointsToSliceHet_cons, readActiveSliceHet_cons, List.length_cons]
      iintro Hσ ⟨Hc, Hrest⟩
      imod plStateInterp_beginReadCell $$ Hσ Hc with ⟨%σ₁, %hr₁, Hσ₁, Hc'⟩
      imod ih (by nofun) (σ := σ₁) (addr := addr.shift 1) $$ Hσ₁ Hrest with ⟨%σ₂, %hr₂, Hσ₂, Hrest'⟩
      imodintro
      iexists σ₂
      iframe Hσ₂ Hc' Hrest'
      ipureintro
      rw [RtState.beginReadSlice_succ, hr₁, Option.bind_some, hr₂]

/-- End reading a heterogeneous slice `readActiveSliceHet addr dcs` (`dcs ≠ []`). -/
theorem plStateInterp_endReadSliceHet {σ : RtState} {addr : Addr} {dcs : List (DFrac × Cell)}
    (hne : dcs ≠ []) :
    ⊢@{IProp GF} PLStateInterp σ -∗ readActiveSliceHet addr dcs ==∗
      ∃ σ', ⌜σ.endReadSlice addr dcs.length = some (dcs.map Prod.snd, σ')⌝ ∗
        PLStateInterp σ' ∗ pointsToSliceHet addr dcs := by
  induction dcs generalizing σ addr with
  | nil => exact False.elim (hne rfl)
  | cons hd rest ih =>
    rcases hd with ⟨dq, c⟩
    cases rest with
    | nil =>
      simp only [readActiveSliceHet_cons, readActiveSliceHet_nil, pointsToSliceHet_cons,
        pointsToSliceHet_nil, List.length_singleton, List.map_cons, List.map_nil]
      iintro Hσ ⟨Hc, -⟩
      imod plStateInterp_endReadCell $$ Hσ Hc with ⟨%σ', %hr, Hσ', Hc'⟩
      imodintro
      iexists σ'
      iframe Hσ' Hc'
      ipureintro; exact hr
    | cons hd₂ rest₂ =>
      rw [readActiveSliceHet_cons, pointsToSliceHet_cons, List.length_cons, List.map_cons]
      iintro Hσ ⟨Hc, Hrest⟩
      imod plStateInterp_endReadCell $$ Hσ Hc with ⟨%σ₁, %hr₁, Hσ₁, Hc'⟩
      imod ih (by nofun) (σ := σ₁) (addr := addr.shift 1) $$ Hσ₁ Hrest with ⟨%σ₂, %hr₂, Hσ₂, Hrest'⟩
      imodintro
      iexists σ₂
      iframe Hσ₂ Hc' Hrest'
      ipureintro
      rw [RtState.endReadSlice_succ, hr₁, Option.bind_some]
      dsimp only
      rw [hr₂]
      simp

/-- Begin reading a homogeneous non-empty slice `addr ↦slice{dq} vs` (`vs ≠ []`). -/
theorem plStateInterp_beginReadSlice {σ : RtState} {addr : Addr} {dq : DFrac} {vs : PLVal}
    (hne : vs ≠ []) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦slice{dq} vs) ==∗
      ∃ σ', ⌜σ.beginReadSlice addr vs.length = some σ'⌝ ∗
        PLStateInterp σ' ∗ readActiveSlice addr dq vs := by
  iintro Hσ Hsl
  icases (pointsToSlice_eq_het addr dq vs).mp $$ Hsl with Hhet
  have hne_het : vs.map (dq, ·) ≠ [] := by intro h; apply hne; exact List.map_eq_nil_iff.mp h
  imod plStateInterp_beginReadSliceHet hne_het $$ Hσ Hhet with ⟨%σ', %hr, Hσ', Hra⟩
  imodintro
  iexists σ'
  rw [List.length_map] at hr
  iframe Hσ'
  isplit
  · ipureintro; exact hr
  · iapply (readActiveSlice_eq_het addr dq vs).mpr $$ Hra

/-- End reading a homogeneous non-empty slice `readActiveSlice addr dq vs` (`vs ≠ []`). -/
theorem plStateInterp_endReadSlice {σ : RtState} {addr : Addr} {dq : DFrac} {vs : PLVal}
    (hne : vs ≠ []) :
    ⊢@{IProp GF} PLStateInterp σ -∗ readActiveSlice addr dq vs ==∗
      ∃ σ', ⌜σ.endReadSlice addr vs.length = some (vs, σ')⌝ ∗
        PLStateInterp σ' ∗ (addr ↦slice{dq} vs) := by
  iintro Hσ Hra
  icases (readActiveSlice_eq_het addr dq vs).mp $$ Hra with Hhet
  have hne_het : vs.map (dq, ·) ≠ [] := by intro h; apply hne; exact List.map_eq_nil_iff.mp h
  imod plStateInterp_endReadSliceHet hne_het $$ Hσ Hhet with ⟨%σ', %hr, Hσ', Hsl⟩
  imodintro
  iexists σ'
  rw [List.length_map, List.map_map] at hr
  have hmap : List.map (Prod.snd ∘ fun x => (dq, x)) vs = vs := by simp [Function.comp_def]
  rw [hmap] at hr
  iframe Hσ'
  isplit
  · ipureintro; exact hr
  · iapply (pointsToSlice_eq_het addr dq vs).mpr $$ Hsl

/-- Begin reading a slice (including `vs = []`) using `addr.blockId ↦sz{dq'} bsz` with `addr.offset + vs.length ≤ bsz`. -/
theorem plStateInterp_beginReadSlice_with_size {σ : RtState} {addr : Addr} {dq dq' : DFrac}
    {vs : PLVal} {bsz : Nat} (hle : addr.offset + vs.length ≤ bsz) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr.blockId ↦sz{dq'} bsz) -∗ (addr ↦slice{dq} vs) ==∗
      ∃ σ', ⌜σ.beginReadSlice addr vs.length = some σ'⌝ ∗
        PLStateInterp σ' ∗ (addr.blockId ↦sz{dq'} bsz) ∗ readActiveSlice addr dq vs := by
  by_cases hne : vs = []
  · subst hne
    iintro Hσ Hsz _
    icases plStateInterp_blockSize_lookup $$ Hσ Hsz with %hblk
    obtain ⟨mcs, hmcs, rfl⟩ := hblk
    imodintro
    iexists σ
    iframe Hσ Hsz
    isplit
    · ipureintro
      simp only [RtState.beginReadSlice, RtMem.beginReadSlice, hmcs, List.length_nil]
      rw [RtMem.beginReadSliceList_zero_of_le (by simpa using hle)]
      simp [RtMem.set_eq_self hmcs]
    · simp [readActiveSlice]; itrivial
  · iintro Hσ Hsz Hsl
    imod plStateInterp_beginReadSlice hne $$ Hσ Hsl with ⟨%σ', %hr, Hσ', Hra⟩
    imodintro
    iexists σ'
    iframe Hσ' Hsz Hra
    ipureintro; exact hr

/-- End reading a slice (including `vs = []`) using `addr.blockId ↦sz{dq'} bsz` with `addr.offset + vs.length ≤ bsz`. -/
theorem plStateInterp_endReadSlice_with_size {σ : RtState} {addr : Addr} {dq dq' : DFrac}
    {vs : PLVal} {bsz : Nat} (hle : addr.offset + vs.length ≤ bsz) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr.blockId ↦sz{dq'} bsz) -∗ readActiveSlice addr dq vs ==∗
      ∃ σ', ⌜σ.endReadSlice addr vs.length = some (vs, σ')⌝ ∗
        PLStateInterp σ' ∗ (addr.blockId ↦sz{dq'} bsz) ∗ (addr ↦slice{dq} vs) := by
  by_cases hne : vs = []
  · subst hne
    iintro Hσ Hsz _
    icases plStateInterp_blockSize_lookup $$ Hσ Hsz with %hblk
    obtain ⟨mcs, hmcs, rfl⟩ := hblk
    imodintro
    iexists σ
    iframe Hσ Hsz
    isplit
    · ipureintro
      simp only [RtState.endReadSlice, RtMem.endReadSlice, hmcs, List.length_nil]
      rw [RtMem.endReadSliceList_zero_of_le (by simpa using hle)]
      simp [RtMem.set_eq_self hmcs]
    · simp [pointsToSlice]; itrivial
  · iintro Hσ Hsz Hra
    imod plStateInterp_endReadSlice hne $$ Hσ Hra with ⟨%σ', %hr, Hσ', Hsl⟩
    imodintro
    iexists σ'
    iframe Hσ' Hsz Hsl
    ipureintro; exact hr

/-- Helper: owning full `addr ↦cell c` against `naHeapAuth m_cell` implies `m_cell[addr] = some { val := c, state := .idle }`. -/
private theorem cellElem_own_one_rem_none {n : Nat} {c : Cell} {c_rem : Option CellFrag}
    (hval : ✓ (cellElem (.own 1) n c •? c_rem)) : c_rem = none := by
  cases c_rem with
  | none => rfl
  | some f_rem =>
    exfalso
    cases f_rem with
    | inl _ => simp [ORA.op?] at hval
    | invalid => simp [ORA.op?] at hval
    | inr p =>
      change ✓ (Csum.inr (DFrac.own 1 • p.1, (⟨n⟩ : NatAdd) • p.2.1, toAgree (⟨c⟩ : DiscreteO Cell) • p.2.2)) at hval
      rcases hval with ⟨hv_dq, _⟩
      exact DFrac.own_whole_exclusive.exclusive0_l _ hv_dq.validN

private theorem writeElem_rem_none {c_rem : Option CellFrag}
    (hval : ✓ (writeElem •? c_rem)) : c_rem = none := by
  cases c_rem with
  | none => rfl
  | some f_rem =>
    exfalso
    cases f_rem with
    | inr _ => simp [ORA.op?] at hval
    | invalid => simp [ORA.op?] at hval
    | inl _ => simp [ORA.op?] at hval

private theorem naHeap_lookup_full_idle {m_cell : AddrMapF MemCell} {addr : Addr} {c : Cell} :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ (addr ↦cell c) -∗
      ⌜Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = some { val := c, state := .idle }⌝ := by
  unfold pointsToCell
  iintro Ha Hf
  icases naHeap_lookup $$ Ha Hf with ⟨%mc, %c_rem, %hget, %hval, %hmatch⟩
  ipureintro
  have hrem_none : c_rem = none := cellElem_own_one_rem_none hval
  subst hrem_none
  obtain ⟨hvc, hinv⟩ := cellElem_match_inv hmatch
  cases hst : mc.state with
  | writing => rw [hst] at hinv; exact False.elim hinv
  | reading k =>
    rw [hst] at hinv
    rcases hinv with ⟨_, hk0⟩ | ⟨_, _, _, hsome, _⟩
    · exact absurd k.property (by omega)
    · cases hsome
  | idle =>
    rw [hget]; congr 1; cases mc; simp_all

private theorem naHeap_lookup_full_idle_keep {m_cell : AddrMapF MemCell} {addr : Addr} {c : Cell} :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ (addr ↦cell c) -∗
      naHeapAuth m_cell ∗ (addr ↦cell c) ∗
      ⌜Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = some { val := c, state := .idle }⌝ := by
  unfold pointsToCell
  iintro Ha Hf
  icases naHeap_lookup_keep $$ Ha Hf with ⟨Ha', Hf', %mc, %c_rem, %hget, %hval, %hmatch⟩
  iframe Ha' Hf'
  ipureintro
  have hrem_none : c_rem = none := cellElem_own_one_rem_none hval
  subst hrem_none
  obtain ⟨hvc, hinv⟩ := cellElem_match_inv hmatch
  cases hst : mc.state with
  | writing => rw [hst] at hinv; exact False.elim hinv
  | reading k =>
    rw [hst] at hinv
    rcases hinv with ⟨_, hk0⟩ | ⟨_, _, _, hsome, _⟩
    · exact absurd k.property (by omega)
    · cases hsome
  | idle =>
    rw [hget]; congr 1; cases mc; simp_all

/-- Transition exclusive `addr ↦cell c` to `writeActiveCell addr`, updating `σ` via `beginWriteSlice`. -/
theorem plStateInterp_beginWriteCell {σ : RtState} {addr : Addr} {c : Cell} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦cell c) ==∗
      ∃ σ', ⌜σ.beginWriteSlice addr 1 = some σ'⌝ ∗ PLStateInterp σ' ∗ writeActiveCell addr := by
  unfold PLStateInterp writeActiveCell
  iintro ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩ Hpt
  icases naHeap_lookup_full_idle_keep $$ Hcell Hpt with ⟨Hcell, Hpt, %hget⟩
  obtain ⟨mcs, hmcs, hget_off⟩ := (hcons.cell_iff addr { val := c, state := .idle }).mp hget
  let mc' : MemCell := { val := c, state := .writing }
  have hmc_step : ({ val := c, state := .idle } : MemCell).beginWrite? = some mc' := rfl
  unfold pointsToCell
  imod naHeap_update mc' (cf := cellElem (.own 1) 0 c) (cf' := writeElem) (fun mc₀ c_all hm₀ hv₀ _ => by
    rw [hm₀] at hget; cases Option.some.inj hget
    have hrem_none : c_all = none := cellElem_own_one_rem_none hv₀
    subst hrem_none
    exact ⟨by simp [writeElem, ORA.Valid, Csum.valid, Excl.Valid]; trivial, rfl⟩
    ) $$ Hcell Hpt with ⟨Hcell', Hpt'⟩
  imodintro
  let σ' : RtState := { σ with heap := RtMem.set σ.heap addr.blockId (mcs.set addr.offset mc') }
  iexists σ'
  have hwrite : σ.beginWriteSlice addr 1 = some σ' := by
    simp [RtState.beginWriteSlice, RtMem.beginWriteSlice, hmcs,
      RtMem.beginWriteSliceList_singleton_of_getElem? hget_off hmc_step, σ']
  iframe Hpt'
  isplit
  · ipureintro; exact hwrite
  · iexists m_sz, (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr mc')
    iframe Hfn Hsz Hcell'
    ipureintro
    exact hcons.update_cell mc' hmcs hget_off

/-- Transition `writeActiveCell addr` to `addr ↦cell c'`, updating `σ` via `endWriteSlice`. -/
theorem plStateInterp_endWriteCell {σ : RtState} {addr : Addr} (c' : Cell) :
    ⊢@{IProp GF} PLStateInterp σ -∗ writeActiveCell addr ==∗
      ∃ σ', ⌜σ.endWriteSlice addr [c'] = some σ'⌝ ∗ PLStateInterp σ' ∗ (addr ↦cell c') := by
  unfold PLStateInterp writeActiveCell pointsToCell
  iintro ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩ Hpt
  icases naHeap_lookup $$ Hcell Hpt with ⟨%mc, %c_rem, %hget, %hval, %hmatch⟩
  obtain ⟨mcs, hmcs, hget_off⟩ := (hcons.cell_iff addr mc).mp hget
  have hrem_none : c_rem = none := writeElem_rem_none hval
  subst hrem_none
  have hmc_st : mc.state = .writing := by
    cases hst : mc.state <;> simp [hst, ORA.op?, writeElem] at hmatch
    rfl
  let mc' : MemCell := { val := c', state := .idle }
  have hmc_step : mc.endWrite? c' = some mc' := by simp [MemCell.endWrite?, hmc_st, mc']
  imod naHeap_update mc' (cf := writeElem) (cf' := cellElem (.own 1) 0 c') (fun mc₀ c_all hm₀ hv₀ _ => by
    rw [hm₀] at hget; cases Option.some.inj hget
    have hrem_none : c_all = none := writeElem_rem_none hv₀
    subst hrem_none
    refine ⟨⟨?_, trivial, ?_⟩, ⟨.own 1, rfl⟩⟩
    · simp [DFrac.valid_own]
    · exact Agree.toAgree_valid
    ) $$ Hcell Hpt with ⟨Hcell', Hpt'⟩
  imodintro
  let σ' : RtState := { σ with heap := RtMem.set σ.heap addr.blockId (mcs.set addr.offset mc') }
  iexists σ'
  have hwrite : σ.endWriteSlice addr [c'] = some σ' := by
    simp [RtState.endWriteSlice, RtMem.endWriteSlice, hmcs,
      RtMem.endWriteSliceList_singleton_of_getElem? hget_off hmc_step, σ']
  iframe Hpt'
  isplit
  · ipureintro; exact hwrite
  · iexists m_sz, (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr mc')
    iframe Hfn Hsz Hcell'
    ipureintro
    exact hcons.update_cell mc' hmcs hget_off

/-- Begin writing a non-empty slice `addr ↦slice vs` (`vs ≠ []`), acquiring `writeActiveSlice addr vs.length`. -/
theorem plStateInterp_beginWriteSlice {σ : RtState} {addr : Addr} {vs : PLVal}
    (hne : vs ≠ []) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦slice vs) ==∗
      ∃ σ', ⌜σ.beginWriteSlice addr vs.length = some σ'⌝ ∗
        PLStateInterp σ' ∗ writeActiveSlice addr vs.length := by
  induction vs generalizing σ addr with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [pointsToSlice_cons, pointsToSlice_nil, List.length_singleton,
        writeActiveSlice_succ, writeActiveSlice_zero]
      iintro Hσ ⟨Hc, -⟩
      imod plStateInterp_beginWriteCell $$ Hσ Hc with ⟨%σ', %hw, Hσ', Hw'⟩
      imodintro
      iexists σ'
      iframe Hσ' Hw'
      ipureintro; exact hw
    | cons c₂ rest₂ =>
      rw [pointsToSlice_cons, List.length_cons, writeActiveSlice_succ]
      iintro Hσ ⟨Hc, Hrest⟩
      imod plStateInterp_beginWriteCell $$ Hσ Hc with ⟨%σ₁, %hw₁, Hσ₁, Hw₁⟩
      imod ih (by nofun) (σ := σ₁) (addr := addr.shift 1) $$ Hσ₁ Hrest with ⟨%σ₂, %hw₂, Hσ₂, Hw₂⟩
      imodintro
      iexists σ₂
      iframe Hσ₂ Hw₁ Hw₂
      ipureintro
      rw [RtState.beginWriteSlice_succ, hw₁, Option.bind_some, hw₂]

/-- End writing a non-empty value `v` (`v ≠ []`) using `writeActiveSlice addr v.length`. -/
theorem plStateInterp_endWriteSlice {σ : RtState} {addr : Addr} {v : PLVal}
    (hne : v ≠ []) :
    ⊢@{IProp GF} PLStateInterp σ -∗ writeActiveSlice addr v.length ==∗
      ∃ σ', ⌜σ.endWriteSlice addr v = some σ'⌝ ∗ PLStateInterp σ' ∗ (addr ↦slice v) := by
  induction v generalizing σ addr with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, writeActiveSlice_succ, writeActiveSlice_zero,
        pointsToSlice_cons, pointsToSlice_nil]
      iintro Hσ ⟨Hw, -⟩
      imod plStateInterp_endWriteCell c $$ Hσ Hw with ⟨%σ', %hw, Hσ', Hc'⟩
      imodintro
      iexists σ'
      iframe Hσ' Hc'
      ipureintro; exact hw
    | cons c₂ rest₂ =>
      rw [List.length_cons, writeActiveSlice_succ, pointsToSlice_cons]
      iintro Hσ ⟨Hw, Hrest⟩
      imod plStateInterp_endWriteCell c $$ Hσ Hw with ⟨%σ₁, %hw₁, Hσ₁, Hc'⟩
      imod ih (by nofun) (σ := σ₁) (addr := addr.shift 1) $$ Hσ₁ Hrest with ⟨%σ₂, %hw₂, Hσ₂, Hrest'⟩
      imodintro
      iexists σ₂
      iframe Hσ₂ Hc' Hrest'
      ipureintro
      rw [RtState.endWriteSlice_cons, hw₁, Option.bind_some, hw₂]

/-- Helper: allocate a contiguous list of all-idle cells `vs` at `⟨bi, off⟩` in `m_cell`. -/
private theorem naHeap_insertCells {m_cell : AddrMapF MemCell} {bi : BlockId} (off : Nat) (vs : List Cell)
    (hnone : ∀ k, off ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, k⟩ = none) :
    ⊢@{IProp GF} naHeapAuth m_cell ==∗
      naHeapAuth (insertCells m_cell ⟨bi, off⟩ (RtMem.ofPLVal vs)) ∗ (⟨bi, off⟩ ↦slice vs) := by
  induction vs generalizing off with
  | nil =>
    simp only [RtMem.ofPLVal, List.map_nil, insertCells, pointsToSlice_nil]
    iintro Hcell; imodintro; iframe Hcell
  | cons c vs ih =>
    have heq_list : RtMem.ofPLVal (c :: vs) = { val := c, state := .idle } :: RtMem.ofPLVal vs := rfl
    rw [heq_list, insertCells, pointsToSlice_cons, Addr.shift]
    iintro Hcell
    have hnone' : ∀ k, off + 1 ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, k⟩ = none :=
      fun k hk => hnone k (by omega)
    imod ih (off + 1) hnone' $$ Hcell with ⟨Hcell₁, Hvs⟩
    have hget_off : Iris.Std.PartialMap.get? (M := AddrMapF)
        (insertCells m_cell ⟨bi, off + 1⟩ (RtMem.ofPLVal vs)) ⟨bi, off⟩ = none :=
      get?_insertCells_of_lt hnone
    imod naHeap_insert c hget_off $$ Hcell₁ with ⟨Hcell₂, Hc⟩
    imodintro
    iframe Hcell₂ Hc Hvs

/-- Allocate a fresh block `RtMem.allocBlock σ.heap vs = (bi, heap')`, updating `PLStateInterp σ`
    and producing `bi ↦sz vs.length` and `⟨bi, 0⟩ ↦slice vs`. -/
theorem plStateInterp_allocBlock {σ : RtState} {vs : PLVal} {bi : BlockId} {heap' : RtMem}
    (halloc : RtMem.allocBlock σ.heap vs = (bi, heap')) :
    ⊢@{IProp GF} PLStateInterp σ ==∗
      PLStateInterp { σ with heap := heap' } ∗ (bi ↦sz vs.length) ∗ (⟨bi, 0⟩ ↦slice vs) := by
  have hbi : bi = RtMem.freshBlock σ.heap := by injection halloc with h₁ _; exact h₁.symm
  subst hbi
  have hheap' : heap' = RtMem.set σ.heap (RtMem.freshBlock σ.heap) (RtMem.ofPLVal vs) := by
    injection halloc with _ h₂; exact h₂.symm
  subst hheap'
  have hfresh : RtMem.get? σ.heap (RtMem.freshBlock σ.heap) = none := RtMem.get?_freshBlock σ.heap
  unfold PLStateInterp blockSize
  iintro ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩
  have hsz_none := hcons.size_none_of_get?_none hfresh
  have hcell_none : ∀ k, 0 ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨RtMem.freshBlock σ.heap, k⟩ = none :=
    fun k _ => hcons.cell_none_of_get?_none hfresh k
  imod ghost_map_insert (RtMem.freshBlock σ.heap) vs.length hsz_none $$ Hsz with ⟨Hsz', Hbi_sz⟩
  imod naHeap_insertCells 0 vs hcell_none $$ Hcell with ⟨Hcell', Hbi_sl⟩
  imodintro
  iframe Hbi_sz Hbi_sl
  iexists (Iris.Std.PartialMap.insert (M := MemF) m_sz (RtMem.freshBlock σ.heap) vs.length),
          (insertCells m_cell ⟨RtMem.freshBlock σ.heap, 0⟩ (RtMem.ofPLVal vs))
  iframe Hfn Hsz' Hcell'
  ipureintro
  have h := hcons.insert_block (RtMem.ofPLVal vs) hfresh
  simpa only [RtMem.length_ofPLVal] using h

/-- Helper: delete a contiguous slice `⟨bi, off⟩ ↦slice vs` from `m_cell`. -/
private theorem naHeap_deleteCells {m_cell : AddrMapF MemCell} {bi : BlockId} (off : Nat) (vs : List Cell) :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ (⟨bi, off⟩ ↦slice vs) ==∗
      naHeapAuth (deleteCells m_cell ⟨bi, off⟩ vs.length) := by
  induction vs generalizing off with
  | nil =>
    simp only [pointsToSlice_nil, List.length_nil, deleteCells]
    iintro Hcell _; imodintro; iexact Hcell
  | cons c vs ih =>
    rw [pointsToSlice_cons, List.length_cons, deleteCells, Addr.shift]
    iintro Hcell ⟨Hc, Hvs⟩
    imod ih (off + 1) $$ Hcell Hvs with Hcell₁
    iapply naHeap_delete c $$ Hcell₁ Hc

private theorem naHeap_slice_getElem?_idle {m_cell : AddrMapF MemCell} {bi : BlockId}
    (off : Nat) (vs : PLVal) :
    ⊢@{IProp GF} naHeapAuth m_cell -∗ (⟨bi, off⟩ ↦slice vs) -∗
      ⌜∀ i (hi : i < vs.length),
        Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off + i⟩ = some { val := vs[i], state := .idle }⌝ := by
  induction vs generalizing off with
  | nil =>
    iintro _ _; ipureintro; intro i hi; simp at hi
  | cons c vs ih =>
    rw [pointsToSlice_cons, Addr.shift]
    iintro Hcell ⟨Hc, Hvs⟩
    icases naHeap_lookup_full_idle_keep $$ Hcell Hc with ⟨Hcell, _, %hc⟩
    icases ih (off + 1) $$ Hcell Hvs with %hrest
    ipureintro
    intro i hi
    cases i with
    | zero => simpa using hc
    | succ i =>
      have h := hrest i (Nat.lt_of_succ_lt_succ hi)
      have heq : off + (i + 1) = off + 1 + i := by omega
      rw [heq]; exact h

/-- Helper: owning `⟨bi, off⟩ ↦slice vs` (full `.own 1`) against `PLStateInterp σ` entails
    that for every `i < vs.length`, `blk[off + i]? = some { val := vs[i], state := .idle }`. -/
private theorem plStateInterp_slice_getElem?_idle {σ : RtState} {bi : BlockId} {off : Nat}
    {vs : PLVal} {blk : List MemCell}
    (hblk : RtMem.get? σ.heap bi = some blk) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (⟨bi, off⟩ ↦slice vs) -∗
      ⌜∀ i (hi : i < vs.length), blk[off + i]? = some { val := vs[i], state := .idle }⌝ := by
  unfold PLStateInterp
  iintro ⟨%m_sz, %m_cell, %hcons, _, _, Hcell⟩ Hsl
  icases naHeap_slice_getElem?_idle off vs $$ Hcell Hsl with %hcells
  ipureintro
  intro i hi
  obtain ⟨blk', hblk', hget⟩ := (hcons.cell_iff ⟨bi, off + i⟩ { val := vs[i], state := .idle }).mp (hcells i hi)
  rw [hblk] at hblk'; cases Option.some.inj hblk'
  simpa using hget

/-- Deallocate a block `bi` given full ownership of `bi ↦sz sz` and `⟨bi, 0⟩ ↦slice vs`
    with `vs.length = sz` (which proves every cell in `bi` is `.idle`). -/
theorem plStateInterp_deallocBlock {σ : RtState} {bi : BlockId} {sz : Nat} {vs : PLVal}
    (hlen : vs.length = sz) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (bi ↦sz sz) -∗ (⟨bi, 0⟩ ↦slice vs) ==∗
      ⌜RtMem.get? σ.heap bi = some (RtMem.ofPLVal vs) ∧
        RtMem.deallocBlock σ.heap bi = some (RtMem.erase σ.heap bi)⌝ ∗
      PLStateInterp { σ with heap := RtMem.erase σ.heap bi } := by
  subst hlen
  iintro Hσ Hbi_sz Hbi_sl
  icases plStateInterp_blockSize_lookup $$ Hσ Hbi_sz with %hblk
  obtain ⟨blk, hblk_get, hblk_len⟩ := hblk
  icases plStateInterp_slice_getElem?_idle hblk_get $$ Hσ Hbi_sl with %hblk_cells
  have hblk_eq : blk = RtMem.ofPLVal vs := by
    apply List.ext_getElem (by simp [hblk_len])
    intro i h₁ h₂
    have hg := hblk_cells i (by simpa [RtMem.length_ofPLVal] using h₂)
    simp only [Nat.zero_add, List.getElem?_eq_getElem h₁, Option.some.injEq] at hg
    simp [RtMem.ofPLVal, RtMem.cellOfIdle, hg]
  subst blk
  have hall_idle : RtMem.allIdle (RtMem.ofPLVal vs) = true := by
    rw [RtMem.allIdle_eq_true_iff]
    intro mc hmem
    simp only [RtMem.ofPLVal, RtMem.cellOfIdle, List.mem_map] at hmem
    rcases hmem with ⟨c, _, rfl⟩
    rfl
  unfold PLStateInterp blockSize
  icases Hσ with ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩
  let sz₀ := vs.length
  imod (ghost_map_delete bi sz₀) $$ Hsz Hbi_sz with Hsz'
  imod naHeap_deleteCells 0 vs $$ Hcell Hbi_sl with Hcell'
  imodintro
  isplit
  · ipureintro
    exact ⟨hblk_get, by simp [RtMem.deallocBlock, hblk_get, hall_idle]⟩
  · iexists (Iris.Std.PartialMap.delete (M := MemF) m_sz bi),
            (deleteCells m_cell ⟨bi, 0⟩ sz₀)
    iframe Hfn Hsz' Hcell'
    ipureintro
    have h := hcons.delete_block hblk_get
    simpa only [RtMem.length_ofPLVal] using h

/-! ### Call-Frame Block Ownership (`ownBlocks`) and Frame Allocation / Deallocation Lemmas -/

/-- Full ownership of a list of allocated blocks paired with their current cell arrays `(bi, vs)`:
    owns `bi ↦sz vs.length` and `⟨bi, 0⟩ ↦slice vs` for each `(bi, vs)` in the list. -/
def ownBlocks : List (BlockId × PLVal) → IProp GF
  | [] => iprop(True)
  | (bi, vs) :: rest =>
    iprop((bi ↦sz vs.length) ∗ (⟨bi, 0⟩ ↦slice vs) ∗ ownBlocks rest)

@[simp]
theorem ownBlocks_nil : (ownBlocks [] : IProp GF) = iprop(True) := rfl

@[simp]
theorem ownBlocks_cons (bi : BlockId) (vs : PLVal) (rest : List (BlockId × PLVal)) :
    (ownBlocks ((bi, vs) :: rest) : IProp GF) =
      iprop((bi ↦sz vs.length) ∗ (⟨bi, 0⟩ ↦slice vs) ∗ ownBlocks rest) := rfl

theorem ownBlocks_append (bvs₁ bvs₂ : List (BlockId × PLVal)) :
    ownBlocks (bvs₁ ++ bvs₂) ⊣⊢@{IProp GF} ownBlocks bvs₁ ∗ ownBlocks bvs₂ := by
  induction bvs₁ with
  | nil =>
    simp only [List.nil_append, ownBlocks_nil]
    exact BI.true_sep.symm
  | cons hd tl ih =>
    rcases hd with ⟨bi, vs⟩
    rw [List.cons_append, ownBlocks_cons, ownBlocks_cons]
    refine ⟨?_, ?_⟩
    · iintro ⟨Hsz, Hsl, Hrest⟩
      icases (ih).1 $$ Hrest with ⟨H₁, H₂⟩
      iframe Hsz Hsl H₁ H₂
    · iintro ⟨⟨Hsz, Hsl, H₁⟩, H₂⟩
      iframe Hsz Hsl
      iapply (ih).2
      iframe H₁ H₂

/-- Allocate parameter blocks via `allocParams`, producing `ownBlocks (paramBlocks.zip argVals)`. -/
theorem plStateInterp_allocParams {σ : RtState} {vmap vmap' : VarMap} {heap' : RtMem}
    {params : List Var} {argVals : List PLVal} {paramBlocks : List BlockId}
    (halloc : allocParams vmap σ.heap params argVals = some (vmap', heap', paramBlocks)) :
    ⊢@{IProp GF} PLStateInterp σ ==∗
      PLStateInterp { σ with heap := heap' } ∗ ownBlocks (paramBlocks.zip argVals) := by
  induction params generalizing σ vmap argVals paramBlocks with
  | nil =>
    cases argVals with
    | nil =>
      simp only [allocParams, Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨rfl, rfl, rfl⟩
      simp only [List.zip_nil_left, ownBlocks_nil]
      iintro Hσ; imodintro; iframe Hσ
    | cons _ _ => simp [allocParams] at halloc
  | cons x xs ih =>
    cases argVals with
    | nil => simp [allocParams] at halloc
    | cons v vs =>
      simp only [allocParams] at halloc
      cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
      | some _ => rw [hget] at halloc; simp at halloc
      | none =>
        rw [hget] at halloc
        simp only [] at halloc
        cases halloc' : allocParams
            (Iris.Std.PartialMap.insert (M := VarMapF) vmap x (RtMem.allocBlock σ.heap v).1)
            (RtMem.allocBlock σ.heap v).2 xs vs with
        | none => rw [halloc'] at halloc; simp at halloc
        | some res =>
          rcases res with ⟨vmap₂, heap₂, bis⟩
          rw [halloc'] at halloc
          simp only [Option.some.injEq, Prod.mk.injEq] at halloc
          rcases halloc with ⟨rfl, rfl, rfl⟩
          iintro Hσ
          imod plStateInterp_allocBlock (bi := (RtMem.allocBlock σ.heap v).1)
            (heap' := (RtMem.allocBlock σ.heap v).2) rfl $$ Hσ with ⟨Hσ₁, Hsz, Hsl⟩
          imod ih (σ := { σ with heap := (RtMem.allocBlock σ.heap v).2 }) halloc' $$ Hσ₁
            with ⟨Hσ₂, Hrest⟩
          imodintro
          rw [List.zip_cons_cons, ownBlocks_cons]
          iframe Hσ₂ Hsz Hsl Hrest

/-- Allocate local variable blocks via `allocLocals`, producing
    `ownBlocks (localBlocks.zip (vars.map (fun p => List.replicate p.2 .bot)))`. -/
theorem plStateInterp_allocLocals {σ : RtState} {vmap vmap' : VarMap} {heap' : RtMem}
    {vars : List (Var × Nat)} {localBlocks : List BlockId}
    (halloc : allocLocals vmap σ.heap vars = some (vmap', heap', localBlocks)) :
    ⊢@{IProp GF} PLStateInterp σ ==∗
      PLStateInterp { σ with heap := heap' } ∗
      ownBlocks (localBlocks.zip (vars.map (fun p => List.replicate p.2 .bot))) := by
  induction vars generalizing σ vmap localBlocks with
  | nil =>
    simp only [allocLocals, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨rfl, rfl, rfl⟩
    simp only [List.map_nil, List.zip_nil_left, ownBlocks_nil]
    iintro Hσ; imodintro; iframe Hσ
  | cons hd rest ih =>
    rcases hd with ⟨x, sz⟩
    simp only [allocLocals] at halloc
    cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => rw [hget] at halloc; simp at halloc
    | none =>
      rw [hget] at halloc
      simp only [] at halloc
      cases halloc' : allocLocals
          (Iris.Std.PartialMap.insert (M := VarMapF) vmap x
            (RtMem.allocBlock σ.heap (List.replicate sz .bot)).1)
          (RtMem.allocBlock σ.heap (List.replicate sz .bot)).2 rest with
      | none => rw [halloc'] at halloc; simp at halloc
      | some res =>
        rcases res with ⟨vmap₂, heap₂, bis⟩
        rw [halloc'] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl, rfl⟩
        iintro Hσ
        imod plStateInterp_allocBlock
          (bi := (RtMem.allocBlock σ.heap (List.replicate sz .bot)).1)
          (heap' := (RtMem.allocBlock σ.heap (List.replicate sz .bot)).2) rfl $$ Hσ
          with ⟨Hσ₁, Hsz, Hsl⟩
        imod ih (σ := { σ with heap := (RtMem.allocBlock σ.heap (List.replicate sz .bot)).2 })
          halloc' $$ Hσ₁ with ⟨Hσ₂, Hrest⟩
        imodintro
        rw [List.map_cons, List.zip_cons_cons, ownBlocks_cons]
        iframe Hσ₂ Hsz Hsl Hrest

/-- Ghost state update for `initCallFrame`: allocates the parameter, return, and local blocks
    in `PLStateInterp σ`, yielding `retBlock ↦sz fd.retSz`,
    `⟨retBlock, 0⟩ ↦slice (List.replicate fd.retSz .bot)`, and `ownBlocks bvs`
    with `bvs.map Prod.fst = localBlocks`. -/
theorem plStateInterp_initCallFrame {σ : RtState} {fd : FunDecl} {argVals : List PLVal}
    {calleeEnv : VarEnv} {heap' : RtMem} {localBlocks : List BlockId} {retBlock : BlockId}
    (hinit : initCallFrame σ.heap fd argVals = some (calleeEnv, heap', localBlocks, retBlock)) :
    ⊢@{IProp GF} PLStateInterp σ ==∗
      ∃ (paramBlocks localBlocks' : List BlockId),
        ⌜localBlocks = paramBlocks ++ localBlocks' ∧
          paramBlocks.length = argVals.length ∧
          localBlocks'.length = fd.locals.length⌝ ∗
        PLStateInterp { σ with heap := heap' } ∗
        (retBlock ↦sz fd.retSz) ∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retSz .bot)) ∗
        ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (fd.locals.map (fun p => List.replicate p.2 .bot))) := by
  simp only [initCallFrame] at hinit
  cases hparams : allocParams (Iris.Std.PartialMap.empty (M := VarMapF)) σ.heap fd.params argVals with
  | none => rw [hparams] at hinit; simp at hinit
  | some res₁ =>
    rcases res₁ with ⟨vmap₁, heap₁, paramBlocks⟩
    rw [hparams] at hinit
    dsimp only [bind, Option.bind] at hinit
    cases hlocals : allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals) with
    | none => rw [hlocals] at hinit; simp at hinit
    | some res₂ =>
      rcases res₂ with ⟨vmap₂, heap₂, retAndLocals⟩
      rw [hlocals] at hinit
      dsimp only [bind, Option.bind] at hinit
      cases retAndLocals with
      | nil => simp at hinit
      | cons rb localBlocks' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hinit
        rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
        have hlen_p : paramBlocks.length = argVals.length := allocParams_length hparams
        have hlen_l : localBlocks'.length = fd.locals.length :=
          Nat.succ.inj (allocLocals_length hlocals)
        have hcons :
            ownBlocks (GF := GF)
              ((rb :: localBlocks').zip (((fd.retVar, fd.retSz) :: fd.locals).map
                (fun p => List.replicate p.2 Cell.bot))) ⊢
            (rb ↦sz fd.retSz) ∗ (⟨rb, 0⟩ ↦slice List.replicate fd.retSz .bot) ∗
              ownBlocks (localBlocks'.zip (fd.locals.map (fun p => List.replicate p.2 .bot))) := by
          simp [ownBlocks_cons]
        iintro Hσ
        imod plStateInterp_allocParams hparams $$ Hσ with ⟨Hσ₁, Hparams⟩
        imod plStateInterp_allocLocals (σ := { σ with heap := heap₁ }) hlocals $$ Hσ₁
          with ⟨Hσ₂, Hlocals⟩
        imodintro
        icases hcons $$ Hlocals with ⟨Hret_sz, Hret_sl, Hlocals'⟩
        iexists paramBlocks, localBlocks'
        iframe Hσ₂ Hret_sz Hret_sl
        isplit
        · ipureintro; exact ⟨rfl, hlen_p, hlen_l⟩
        · iapply (ownBlocks_append _ _).mpr
          iframe Hparams Hlocals'

/-- Deallocate a list of blocks `(bvs.map Prod.fst)` given `ownBlocks bvs`. -/
theorem plStateInterp_deallocBlocks {σ : RtState} (bvs : List (BlockId × PLVal)) :
    ⊢@{IProp GF} PLStateInterp σ -∗ ownBlocks bvs ==∗
      ∃ heap', ⌜RtMem.deallocBlocks σ.heap (bvs.map Prod.fst) = some heap'⌝ ∗
        PLStateInterp { σ with heap := heap' } := by
  induction bvs generalizing σ with
  | nil =>
    simp only [ownBlocks_nil, List.map_nil, RtMem.deallocBlocks]
    iintro Hσ _; imodintro; iexists σ.heap; iframe Hσ; ipureintro; rfl
  | cons hd tl ih =>
    rcases hd with ⟨bi, vs⟩
    rw [ownBlocks_cons, List.map_cons]
    iintro Hσ ⟨Hsz, Hsl, Hrest⟩
    imod plStateInterp_deallocBlock rfl $$ Hσ Hsz Hsl with ⟨%hdealloc, Hσ₁⟩
    imod ih (σ := { σ with heap := RtMem.erase σ.heap bi }) $$ Hσ₁ Hrest with ⟨%heap', %hrest, Hσ₂⟩
    imodintro
    iexists heap'
    iframe Hσ₂
    ipureintro
    simp only [RtMem.deallocBlocks, hdealloc.2]
    exact hrest

/-- Pop a call frame (`popCallFrame`) given `ownBlocks bvs` (where `bvs.map Prod.fst = localBlocks`)
    and `(retBlock ↦sz retSz) ∗ (⟨retBlock, 0⟩ ↦slice v_ret)` with `v_ret.length = retSz`. -/
theorem plStateInterp_popCallFrame {σ : RtState} (bvs : List (BlockId × PLVal))
    {retBlock : BlockId} {retSz : Nat} {v_ret : PLVal}
    (hlen : v_ret.length = retSz) :
    ⊢@{IProp GF} PLStateInterp σ -∗ ownBlocks bvs -∗
      (retBlock ↦sz retSz) -∗ (⟨retBlock, 0⟩ ↦slice v_ret) ==∗
      ∃ heap',
        ⌜popCallFrame σ.heap (bvs.map Prod.fst) retBlock retSz = some (v_ret, heap')⌝ ∗
        PLStateInterp { σ with heap := heap' } := by
  iintro Hσ Hbvs Hret_sz Hret_sl
  imod plStateInterp_deallocBlocks bvs $$ Hσ Hbvs with ⟨%heap₁, %hdealloc_locals, Hσ₁⟩
  imod plStateInterp_deallocBlock hlen $$ Hσ₁ Hret_sz Hret_sl with ⟨%hret, Hσ₂⟩
  imodintro
  iexists (RtMem.erase heap₁ retBlock)
  iframe Hσ₂
  ipureintro
  rcases hret with ⟨hget_ret, hdealloc_ret⟩
  subst hlen
  simp [popCallFrame, hdealloc_locals, hget_ret, hdealloc_ret, RtMem.toPLVal_ofPLVal,
    PLVal.getSlice_zero, PLVal.takeExact_self]

end Resources

/-! ## Section 7: Ghost State Initialization for Adequacy -/

section Initialization

variable {hlc : HasLC} {GF : BundledGFunctors}

private theorem ghost_map_elems_persist [PLGpreS hlc GF] (γfn : GName) (fns : FnEnv) :
    ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, γfn ↪◯MAP[f] fd) ==∗
      ([∗map] f ↦ fd ∈ fns, γfn ↪◯MAP[f]{.discard} fd) := by
  iintro H
  iapply BigSepM.bigSepM_bupd
  iapply BigSepM.bigSepM_impl $$ H
  iintro !> %f %fd %_ H
  iapply ghost_map_elem_persist $$ H

/-- Allocate ghost state for an initial runtime state `σ : RtState` when `σ.heap = ∅`,
    yielding ghost names `(γfn, γsz, γcell)` for `PLGS hlc GF`, `PLStateInterp σ`,
    and persistent `f ↦fn fd` for all `(f, fd) ∈ σ.fns`. -/
theorem plGhost_init_empty_names [PLGpreS hlc GF] [inst : InvGS_gen hlc GF] (fns : FnEnv) :
    ⊢@{IProp GF} |==> ∃ (γfn γsz γcell : GName),
      letI : PLGS hlc GF :=
        { toPLGpreS := inferInstance
          invGS := inst
          fnName := γfn
          sizeName := γsz
          cellName := γcell }
      iprop(PLStateInterp { fns := fns, heap := (∅ : RtMem) } ∗
        [∗map] f ↦ fd ∈ fns, (f ↦fn fd)) := by
  imod ghost_map_alloc (H := FnEnvF) fns with ⟨%γfn, Hfn_auth, Hfn_elems⟩
  imod (ghost_map_auth_persist γfn (DFrac.own 1) fns) $$ Hfn_auth with Hfn_auth_p
  imod (ghost_map_elems_persist γfn fns) $$ Hfn_elems with Hfn_elems_p
  imod ghost_map_alloc_empty (K := BlockId) (V := Nat) (H := MemF) with ⟨%γsz, Hsz_auth⟩
  imod iOwn_alloc (E := PLGpreS.cell_pre)
    (View.Auth (R := NaHeapR) (.own 1) ⟨(∅ : AddrMapF MemCell)⟩)
    (View.auth_one_valid_iff.mpr (fun n => NaHeapR.unit n ⟨∅⟩)) with ⟨%γcell, Hcell_auth⟩
  imodintro
  iexists γfn, γsz, γcell
  letI instPLGS : PLGS hlc GF :=
    { toPLGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  unfold PLStateInterp pointsToFn naHeapAuth
  iframe Hfn_elems_p
  iexists (∅ : MemF Nat), (∅ : AddrMapF MemCell)
  iframe Hfn_auth_p Hsz_auth Hcell_auth
  ipureintro
  exact HeapConsistent.empty

end Initialization

end LeanDev.PL.Iris
