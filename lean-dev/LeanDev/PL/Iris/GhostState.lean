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

theorem setSlice_nil_of_le {xs : List Cell} {off : Nat} (hle : off ≤ xs.length) :
    setSlice xs off [] = some xs := by
  induction off generalizing xs with
  | zero => rfl
  | succ off ih =>
    cases xs with
    | nil => simp at hle
    | cons x xs =>
      simp only [setSlice, ih (Nat.le_of_succ_le_succ hle), Option.map_some]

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

namespace RtState

theorem readSlice_cons_iff {σ : RtState} {addr : Addr} {c : Cell} {rest : List Cell} :
    σ.readSlice addr (c :: rest).length = some (c :: rest) ↔
      σ.readSlice addr 1 = some [c] ∧ σ.readSlice (addr.shift 1) rest.length = some rest := by
  simp only [RtState.readSlice, Mem.readSlice, Addr.shift_blockId, Addr.shift_offset, List.length_cons]
  cases Mem.get? σ.heap addr.blockId with
  | none => simp
  | some xs => exact PLVal.getSlice_succ_eq_some_iff

theorem writeSlice_cons (σ : RtState) (addr : Addr) (c : Cell) (rest : List Cell) :
    σ.writeSlice addr (c :: rest) =
      (σ.writeSlice addr [c]).bind (fun σ₁ => σ₁.writeSlice (addr.shift 1) rest) := by
  simp only [RtState.writeSlice, Mem.writeSlice, Addr.shift_blockId, Addr.shift_offset]
  cases hget : Mem.get? σ.heap addr.blockId with
  | none => rfl
  | some xs =>
    dsimp only
    rw [PLVal.setSlice_cons]
    cases hset₁ : PLVal.setSlice xs addr.offset [c] with
    | none => rfl
    | some xs₁ =>
      dsimp only [Option.bind_some, Option.map_some]
      simp only [Mem.get?_set, beq_self_eq_true, ↓reduceIte]
      cases hset₂ : PLVal.setSlice xs₁ (addr.offset + 1) rest with
      | none => rfl
      | some xs₂ =>
        simp only [Option.map_some]
        congr 2
        apply Mem.ext
        intro bi
        simp only [Mem.get?_set]
        by_cases hbi : bi == addr.blockId <;> simp [hbi]

theorem writeSlice_nil_of_readSlice_one {σ : RtState} {addr : Addr} {c : Cell}
    (hread : σ.readSlice addr 1 = some [c]) :
    σ.writeSlice (addr.shift 1) [] = some σ := by
  simp only [RtState.readSlice, Mem.readSlice] at hread
  cases hget : Mem.get? σ.heap addr.blockId with
  | none => simp [hget] at hread
  | some xs =>
    rw [hget] at hread
    have hbounds : addr.offset + 1 ≤ xs.length := PLVal.getSlice_bounds hread
    simp only [RtState.writeSlice, Mem.writeSlice, Addr.shift_blockId, Addr.shift_offset,
      hget, PLVal.setSlice_nil_of_le hbounds, Option.map_some]
    congr 1
    cases σ
    congr 1
    apply Mem.ext
    intro bi
    simp only [Mem.get?_set]
    by_cases hbi : bi = addr.blockId
    · subst hbi; simp [hget]
    · simp [beq_false_of_ne hbi]

end RtState

/-! ## Section 2: Cell-Map Operations (`insertCells` and `deleteCells`) and `HeapConsistent` -/

/-- Insert a contiguous list of cells `vs` starting at `addr` into `m : AddrMapF Cell`. -/
def insertCells (m : AddrMapF Cell) (addr : Addr) : List Cell → AddrMapF Cell
  | [] => m
  | c :: cs =>
    Iris.Std.PartialMap.insert (M := AddrMapF) (insertCells m (addr.shift 1) cs) addr c

/-- Delete `sz` contiguous cells starting at `addr` from `m : AddrMapF Cell`. -/
def deleteCells (m : AddrMapF Cell) (addr : Addr) : Nat → AddrMapF Cell
  | 0 => m
  | sz + 1 =>
    Iris.Std.PartialMap.delete (M := AddrMapF) (deleteCells m (addr.shift 1) sz) addr

theorem get?_insertCells (m : AddrMapF Cell) (addr : Addr) (vs : List Cell) (a : Addr) :
    Iris.Std.PartialMap.get? (M := AddrMapF) (insertCells m addr vs) a =
      if a.blockId = addr.blockId ∧ addr.offset ≤ a.offset ∧ a.offset < addr.offset + vs.length then
        vs[a.offset - addr.offset]?
      else
        Iris.Std.PartialMap.get? (M := AddrMapF) m a := by
  induction vs generalizing addr with
  | nil =>
    cases addr; cases a
    simp only [insertCells, List.length_nil, Nat.add_zero]
    split
    · rename_i h; rcases h with ⟨_, h₁, h₂⟩; exact False.elim (Nat.not_le_of_gt h₂ h₁)
    · rfl
  | cons c cs ih =>
    simp only [insertCells, List.length_cons]
    by_cases ha : addr = a
    · subst ha
      rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := AddrMapF) rfl]
      have hcond : addr.blockId = addr.blockId ∧ addr.offset ≤ addr.offset ∧ addr.offset < addr.offset + (cs.length + 1) :=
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
          by_cases hlt_len : a.offset < addr.offset + (cs.length + 1)
          · have hlt_len' : a.offset < addr.offset + 1 + cs.length := by
              rw [Nat.add_right_comm]; exact hlt_len
            have h1 : 1 ≤ a.offset - addr.offset :=
              Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hlt_off)
            have hsub : a.offset - addr.offset = (a.offset - (addr.offset + 1)) + 1 := by
              rw [← Nat.sub_sub, Nat.sub_add_cancel h1]
            simp [hb, hle, hlt_off, hlt_len, hlt_len', hsub]
          · have hlt_len' : ¬ a.offset < addr.offset + 1 + cs.length := by
              rw [Nat.add_right_comm]; exact hlt_len
            simp [hb, hle, hlt_off, hlt_len, hlt_len']
        · have hlt_off : ¬ addr.offset + 1 ≤ a.offset :=
            fun h => hle (Nat.le_of_succ_le h)
          simp [hb, hle, hlt_off]
      · simp [hb]

theorem get?_insertCells_of_lt {m : AddrMapF Cell} {bi : BlockId} {off : Nat} {vs : List Cell}
    (hnone : ∀ k, off ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m ⟨bi, k⟩ = none) :
    Iris.Std.PartialMap.get? (M := AddrMapF) (insertCells m ⟨bi, off + 1⟩ vs) ⟨bi, off⟩ = none := by
  rw [get?_insertCells]
  simp only [Nat.not_le_of_gt (Nat.lt_succ_self off), false_and, and_false, ↓reduceIte]
  exact hnone off (Nat.le_refl _)

theorem get?_deleteCells (m : AddrMapF Cell) (addr : Addr) (sz : Nat) (a : Addr) :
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

/-- Coherence invariant connecting the physical `heap : Mem` with the authoritative
    block-size map `m_sz : MemF Nat` and cell map `m_cell : AddrMapF Cell`. -/
structure HeapConsistent (heap : Mem) (m_sz : MemF Nat) (m_cell : AddrMapF Cell) : Prop where
  size_iff (bi : BlockId) (sz : Nat) :
    Iris.Std.PartialMap.get? (M := MemF) m_sz bi = some sz ↔
      ∃ vs : PLVal, Mem.get? heap bi = some vs ∧ vs.length = sz
  cell_iff (addr : Addr) (c : Cell) :
    Iris.Std.PartialMap.get? (M := AddrMapF) m_cell addr = some c ↔
      ∃ vs : PLVal, Mem.get? heap addr.blockId = some vs ∧ vs[addr.offset]? = some c

namespace HeapConsistent

theorem empty :
    HeapConsistent
      (∅ : Mem)
      (∅ : MemF Nat)
      (∅ : AddrMapF Cell) where
  size_iff bi sz := by
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]
    simp [Mem.get?, Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]
  cell_iff addr c := by
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := AddrMapF)]
    simp [Mem.get?, Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]

theorem size_none_of_get?_none {heap : Mem} {m_sz : MemF Nat} {m_cell : AddrMapF Cell}
    (hcons : HeapConsistent heap m_sz m_cell) {bi : BlockId}
    (hnone : Mem.get? heap bi = none) :
    Iris.Std.PartialMap.get? (M := MemF) m_sz bi = none := by
  cases h : Iris.Std.PartialMap.get? (M := MemF) m_sz bi with
  | none => rfl
  | some sz =>
    obtain ⟨vs, hvs, _⟩ := (hcons.size_iff bi sz).mp h
    rw [hnone] at hvs; cases hvs

theorem cell_none_of_get?_none {heap : Mem} {m_sz : MemF Nat} {m_cell : AddrMapF Cell}
    (hcons : HeapConsistent heap m_sz m_cell) {bi : BlockId}
    (hnone : Mem.get? heap bi = none) (off : Nat) :
    Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ = none := by
  cases h : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ with
  | none => rfl
  | some c =>
    obtain ⟨vs, hvs, _⟩ := (hcons.cell_iff ⟨bi, off⟩ c).mp h
    rw [hnone] at hvs; cases hvs

theorem cell_none_of_ge_length {heap : Mem} {m_sz : MemF Nat} {m_cell : AddrMapF Cell}
    (hcons : HeapConsistent heap m_sz m_cell) {bi : BlockId} {vs : PLVal}
    (hvs : Mem.get? heap bi = some vs) {off : Nat} (hle : vs.length ≤ off) :
    Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ = none := by
  cases h : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, off⟩ with
  | none => rfl
  | some c =>
    obtain ⟨vs', hvs', hget⟩ := (hcons.cell_iff ⟨bi, off⟩ c).mp h
    rw [hvs] at hvs'; injection hvs' with h_eq; subst h_eq
    have hlt : off < vs.length := (List.getElem?_eq_some_iff.mp hget).1
    omega

/-- Updating a single cell at `addr` preserves `HeapConsistent`. -/
theorem update_cell {heap : Mem} {m_sz : MemF Nat} {m_cell : AddrMapF Cell}
    (hcons : HeapConsistent heap m_sz m_cell)
    {addr : Addr} {vs : PLVal} {c₀ : Cell} (c' : Cell)
    (hvs : Mem.get? heap addr.blockId = some vs)
    (hc₀ : vs[addr.offset]? = some c₀) :
    HeapConsistent
      (Mem.set heap addr.blockId (vs.set addr.offset c'))
      m_sz
      (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr c') where
  size_iff bi sz := by
    rw [hcons.size_iff]
    simp only [Mem.get?_set]
    by_cases hbi : bi = addr.blockId
    · subst hbi
      simp [hvs, List.length_set]
    · simp [beq_false_of_ne hbi]
  cell_iff a c := by
    by_cases ha : addr = a
    · subst ha
      rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := AddrMapF) rfl]
      have hlt : addr.offset < vs.length := (List.getElem?_eq_some_iff.mp hc₀).1
      simp only [Mem.get?_set, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
        exists_eq_left', List.getElem?_set_self hlt]
    · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := AddrMapF) ha, hcons.cell_iff]
      simp only [Mem.get?_set]
      by_cases hb : a.blockId = addr.blockId
      · have hoff : addr.offset ≠ a.offset := by
          intro heq; apply ha; cases addr; cases a; simp_all
        simp [hb, hvs, List.getElem?_set_ne hoff]
      · simp [beq_false_of_ne hb]

/-- Inserting a fresh block `bi` with cells `vs` preserves `HeapConsistent`. -/
theorem insert_block {heap : Mem} {m_sz : MemF Nat} {m_cell : AddrMapF Cell}
    (hcons : HeapConsistent heap m_sz m_cell)
    {bi : BlockId} (vs : PLVal)
    (hnone : Mem.get? heap bi = none) :
    HeapConsistent
      (Mem.set heap bi vs)
      (Iris.Std.PartialMap.insert (M := MemF) m_sz bi vs.length)
      (insertCells m_cell ⟨bi, 0⟩ vs) where
  size_iff bi' sz := by
    by_cases hbi : bi = bi'
    · subst hbi
      rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := MemF) rfl]
      simp only [Mem.get?_set, beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
    · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := MemF) hbi, hcons.size_iff]
      simp [Mem.get?_set, beq_false_of_ne (Ne.symm hbi)]
  cell_iff a c := by
    rcases a with ⟨ab, ao⟩
    rw [get?_insertCells]
    simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, _root_.true_and]
    by_cases hb : ab = bi
    · subst hb
      simp only [Mem.get?_set, beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
      by_cases hlt : ao < vs.length
      · simp [hlt]
      · simp only [hlt]
        have hcell_none : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨ab, ao⟩ = none :=
          hcons.cell_none_of_get?_none hnone ao
        have hvs_none : vs[ao]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp [hcell_none, hvs_none]
    · simp [hb, Mem.get?_set, beq_false_of_ne hb, hcons.cell_iff]

/-- Deleting an existing block `bi` of length `sz` preserves `HeapConsistent`. -/
theorem delete_block {heap : Mem} {m_sz : MemF Nat} {m_cell : AddrMapF Cell}
    (hcons : HeapConsistent heap m_sz m_cell)
    {bi : BlockId} {vs : PLVal}
    (hvs : Mem.get? heap bi = some vs) :
    HeapConsistent
      (Mem.erase heap bi)
      (Iris.Std.PartialMap.delete (M := MemF) m_sz bi)
      (deleteCells m_cell ⟨bi, 0⟩ vs.length) where
  size_iff bi' sz := by
    by_cases hbi : bi = bi'
    · subst hbi
      rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := MemF) rfl]
      simp [Mem.get?_erase]
    · rw [Iris.Std.LawfulPartialMap.get?_delete_ne (M := MemF) hbi, hcons.size_iff]
      simp [Mem.get?_erase, beq_false_of_ne (Ne.symm hbi)]
  cell_iff a c := by
    rcases a with ⟨ab, ao⟩
    rw [get?_deleteCells]
    simp only [Nat.zero_le, Nat.zero_add, _root_.true_and]
    by_cases hb : ab = bi
    · subst hb
      simp only [Mem.get?_erase, beq_self_eq_true, ↓reduceIte]
      by_cases hlt : ao < vs.length
      · simp [hlt]
      · simp only [hlt]
        have hcell_none : Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨ab, ao⟩ = none :=
          hcons.cell_none_of_ge_length hvs (Nat.le_of_not_lt hlt)
        simp [hcell_none]
    · simp [hb, Mem.get?_erase, beq_false_of_ne hb, hcons.cell_iff]

end HeapConsistent

/-! ## Section 3: Ghost State Typeclasses (`PLGpreS`, `PLGS`) and Canonical `PLS` -/

/-- Pre-initialization ghost functors for `PL.Iris`:
    invariants + three `GhostMapG` instances (functions, block sizes, and memory cells). -/
class PLGpreS (hlc : outParam HasLC) (GF : BundledGFunctors) extends InvGpreS GF where
  fn_pre : GhostMapG GF FunName FunDecl FnEnvF
  size_pre : GhostMapG GF BlockId Nat MemF
  cell_pre : GhostMapG GF Addr Cell AddrMapF

attribute [reducible, instance] PLGpreS.fn_pre
attribute [reducible, instance] PLGpreS.size_pre
attribute [reducible, instance] PLGpreS.cell_pre

/-- Ghost state for `PL.Iris`, storing the ghost names of the three ghost maps. -/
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
  | 6 => ⟨constOF (HeapView Addr (Agree (DiscreteO Cell)) AddrMapF)⟩
  | _ => ⟨constOF Unit⟩

instance instPLGpreS_PLS : PLGpreS HasLC.hasLC PLS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨⟨6, rfl⟩⟩

/-! ## Section 4: Ghost Resources (`f ↦fn fd`, `bi ↦sz{dq} sz`, `addr ↦cell{dq} c`, `addr ↦slice{dq} vs`) -/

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

/-- **Fractional cell points-to** `addr ↦cell{dq} c`:
    asserts ownership of fraction `dq` of the single memory cell at `addr = ⟨bi, off⟩`
    storing `c : Cell`. -/
def pointsToCell (addr : Addr) (dq : DFrac) (c : Cell) : IProp GF :=
  (PLGS.cellName GF) ↪◯MAP[addr]{dq} c

notation:50 addr:50 " ↦cell{" dq "} " c:50 => pointsToCell addr dq c
notation:50 addr:50 " ↦cell " c:50 => pointsToCell addr (DFrac.own 1) c

/-- **Fractional contiguous slice points-to** `addr ↦slice{dq} vs`:
    asserts ownership of fraction `dq` of `vs.length` contiguous cells starting at `addr`. -/
def pointsToSlice (addr : Addr) (dq : DFrac) : PLVal → IProp GF
  | [] => iprop(True)
  | c :: vs => iprop((addr ↦cell{dq} c) ∗ pointsToSlice (addr.shift 1) dq vs)

notation:50 addr:50 " ↦slice{" dq "} " vs:50 => pointsToSlice addr dq vs
notation:50 addr:50 " ↦slice " vs:50 => pointsToSlice addr (DFrac.own 1) vs

/-- State interpretation `PLStateInterp σ` for `PL.Iris`:
    owns the authoritative function map `σ.fns` (discarded/read-only), the authoritative
    block-size map `m_sz`, and the authoritative cell map `m_cell`, tied to `σ.heap`
    via `HeapConsistent σ.heap m_sz m_cell`. -/
def PLStateInterp (σ : RtState) : IProp GF := iprop%
  ∃ (m_sz : MemF Nat) (m_cell : AddrMapF Cell),
    ⌜HeapConsistent σ.heap m_sz m_cell⌝ ∗
    ((PLGS.fnName GF) ↪●MAP{.discard} σ.fns) ∗
    ((PLGS.sizeName GF) ↪●MAP m_sz) ∗
    ((PLGS.cellName GF) ↪●MAP m_cell)

/-! ### Algebraic Instances & Lemmas for `pointsToFn`, `blockSize`, `pointsToCell`, `pointsToSlice` -/

instance instTimelessPointsToFn (f : FunName) (fd : FunDecl) :
    BI.Timeless (PROP := IProp GF) (f ↦fn fd) := by
  unfold pointsToFn; infer_instance

instance instPersistentPointsToFn (f : FunName) (fd : FunDecl) :
    BI.Persistent (PROP := IProp GF) (f ↦fn fd) := by
  unfold pointsToFn; infer_instance

theorem pointsToFn_agree {f : FunName} {fd₁ fd₂ : FunDecl} :
    (f ↦fn fd₁) ∗ (f ↦fn fd₂) ⊢@{IProp GF} ⌜fd₁ = fd₂⌝ := by
  unfold pointsToFn
  iapply ghost_map_elem_agree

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

theorem blockSize_agree {bi : BlockId} {dq₁ dq₂ : DFrac} {sz₁ sz₂ : Nat} :
    (bi ↦sz{dq₁} sz₁) ∗ (bi ↦sz{dq₂} sz₂) ⊢@{IProp GF} ⌜sz₁ = sz₂⌝ := by
  unfold blockSize
  iapply ghost_map_elem_agree

theorem blockSize_combine {bi : BlockId} {dq₁ dq₂ : DFrac} {sz₁ sz₂ : Nat} :
    ⊢@{IProp GF} (bi ↦sz{dq₁} sz₁) -∗ (bi ↦sz{dq₂} sz₂) -∗
      (bi ↦sz{dq₁ • dq₂} sz₁) ∗ ⌜sz₁ = sz₂⌝ := by
  unfold blockSize
  iapply ghost_map_elem_combine

theorem blockSize_ne {bi₁ bi₂ : BlockId} {dq : DFrac} {sz₁ sz₂ : Nat} :
    ⊢@{IProp GF} (bi₁ ↦sz sz₁) -∗ (bi₂ ↦sz{dq} sz₂) -∗ ⌜bi₁ ≠ bi₂⌝ := by
  unfold blockSize
  iapply ghost_map_elem_ne

theorem blockSize_persist {bi : BlockId} {dq : DFrac} {sz : Nat} :
    ⊢@{IProp GF} (bi ↦sz{dq} sz) ==∗ (bi ↦sz{.discard} sz) := by
  unfold blockSize
  iapply ghost_map_elem_persist

instance instTimelessPointsToCell (addr : Addr) (dq : DFrac) (c : Cell) :
    BI.Timeless (PROP := IProp GF) (addr ↦cell{dq} c) := by
  unfold pointsToCell; infer_instance

instance instPersistentPointsToCellDiscard (addr : Addr) (c : Cell) :
    BI.Persistent (PROP := IProp GF) (addr ↦cell{.discard} c) := by
  unfold pointsToCell; infer_instance

instance instFractionalPointsToCell (addr : Addr) (c : Cell) :
    Fractional (PROP := IProp GF) (fun q => addr ↦cell{.own q} c) :=
  inferInstanceAs (Fractional (fun q => (PLGS.cellName GF) ↪◯MAP[addr]{.own q} c))

instance instAsFractionalPointsToCell (addr : Addr) (c : Cell) (q : Qp) :
    AsFractional (PROP := IProp GF) (addr ↦cell{.own q} c) ioΦ (fun q => addr ↦cell{.own q} c) ioq q :=
  inferInstanceAs
    (AsFractional ((PLGS.cellName GF) ↪◯MAP[addr]{.own q} c) ioΦ (fun q => (PLGS.cellName GF) ↪◯MAP[addr]{.own q} c) ioq q)

instance (priority := high) instFramePointsToCell (p : Bool) (addr : Addr) (c : Cell) (q₁ q₂ r : Qp)
    [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (addr ↦cell{.own q₁} c) (addr ↦cell{.own q₂} c) (addr ↦cell{.own r} c) :=
  frame_fractional (fun q => addr ↦cell{.own q} c) q₁ q₂ r

theorem pointsToCell_agree {addr : Addr} {dq₁ dq₂ : DFrac} {c₁ c₂ : Cell} :
    (addr ↦cell{dq₁} c₁) ∗ (addr ↦cell{dq₂} c₂) ⊢@{IProp GF} ⌜c₁ = c₂⌝ := by
  unfold pointsToCell
  iapply ghost_map_elem_agree

theorem pointsToCell_combine {addr : Addr} {dq₁ dq₂ : DFrac} {c₁ c₂ : Cell} :
    ⊢@{IProp GF} (addr ↦cell{dq₁} c₁) -∗ (addr ↦cell{dq₂} c₂) -∗
      (addr ↦cell{dq₁ • dq₂} c₁) ∗ ⌜c₁ = c₂⌝ := by
  unfold pointsToCell
  iapply ghost_map_elem_combine

theorem pointsToCell_ne {addr₁ addr₂ : Addr} {dq : DFrac} {c₁ c₂ : Cell} :
    ⊢@{IProp GF} (addr₁ ↦cell c₁) -∗ (addr₂ ↦cell{dq} c₂) -∗ ⌜addr₁ ≠ addr₂⌝ := by
  unfold pointsToCell
  iapply ghost_map_elem_ne

theorem pointsToCell_persist {addr : Addr} {dq : DFrac} {c : Cell} :
    ⊢@{IProp GF} (addr ↦cell{dq} c) ==∗ (addr ↦cell{.discard} c) := by
  unfold pointsToCell
  iapply ghost_map_elem_persist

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

/-! ## Section 5: `PLStateInterp` Lookup and Update Lemmas -/

/-- Look up a persistent function points-to `f ↦fn fd` in `PLStateInterp σ`. -/
theorem plStateInterp_fn_lookup {σ : RtState} {f : FunName} {fd : FunDecl} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (f ↦fn fd) -∗ ⌜σ.findFun? f = some fd⌝ := by
  unfold PLStateInterp pointsToFn RtState.findFun?
  iintro ⟨%m_sz, %m_cell, %_, Hfn, _, _⟩ Hpt
  iapply ghost_map_lookup $$ Hfn Hpt

/-- Look up a block-size token `bi ↦sz{dq} sz` in `PLStateInterp σ`. -/
theorem plStateInterp_blockSize_lookup {σ : RtState} {bi : BlockId} {dq : DFrac} {sz : Nat} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (bi ↦sz{dq} sz) -∗
      ⌜∃ vs : PLVal, Mem.get? σ.heap bi = some vs ∧ vs.length = sz⌝ := by
  unfold PLStateInterp blockSize
  iintro ⟨%m_sz, %m_cell, %hcons, _, Hsz, _⟩ Hpt
  icases ghost_map_lookup $$ Hsz Hpt with %hget
  ipureintro
  exact (hcons.size_iff bi sz).mp hget

/-- Look up a single cell points-to `addr ↦cell{dq} c` in `PLStateInterp σ`. -/
theorem plStateInterp_cell_lookup {σ : RtState} {addr : Addr} {dq : DFrac} {c : Cell} :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦cell{dq} c) -∗
      ⌜σ.readSlice addr 1 = some [c]⌝ := by
  unfold PLStateInterp pointsToCell
  iintro ⟨%m_sz, %m_cell, %hcons, _, _, Hcell⟩ Hpt
  icases ghost_map_lookup $$ Hcell Hpt with %hget
  ipureintro
  obtain ⟨vs, hvs, hc⟩ := (hcons.cell_iff addr c).mp hget
  simp only [RtState.readSlice, Mem.readSlice, hvs]
  exact PLVal.getSlice_one_eq_some_iff.mpr hc

/-- Look up a non-empty slice points-to `addr ↦slice{dq} vs` (`vs ≠ []`) in `PLStateInterp σ`. -/
theorem plStateInterp_slice_lookup {σ : RtState} {addr : Addr} {dq : DFrac} {vs : PLVal}
    (hne : vs ≠ []) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦slice{dq} vs) -∗
      ⌜σ.readSlice addr vs.length = some vs⌝ := by
  induction vs generalizing addr with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [pointsToSlice_cons, pointsToSlice_nil, List.length_singleton]
      iintro Hσ ⟨Hc, -⟩
      iapply plStateInterp_cell_lookup $$ Hσ Hc
    | cons c₂ rest' =>
      rw [pointsToSlice_cons]
      iintro Hσ ⟨Hc, Hrest⟩
      icases plStateInterp_cell_lookup $$ Hσ Hc with %hc
      icases ih (by nofun) (addr := addr.shift 1) $$ Hσ Hrest with %hrest
      ipureintro
      exact RtState.readSlice_cons_iff.mpr ⟨hc, hrest⟩

/-- Look up a slice points-to `addr ↦slice{dq} vs` (including `vs = []`) when accompanied by
    a block-size token `addr.blockId ↦sz{dq'} sz` with `addr.offset + vs.length ≤ sz`. -/
theorem plStateInterp_slice_lookup_with_size {σ : RtState} {addr : Addr} {dq dq' : DFrac}
    {vs : PLVal} {sz : Nat} (hle : addr.offset + vs.length ≤ sz) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr.blockId ↦sz{dq'} sz) -∗ (addr ↦slice{dq} vs) -∗
      ⌜σ.readSlice addr vs.length = some vs⌝ := by
  by_cases hne : vs = []
  · subst hne
    iintro Hσ Hsz _
    icases plStateInterp_blockSize_lookup $$ Hσ Hsz with %hblk
    ipureintro
    obtain ⟨blk, hblk, rfl⟩ := hblk
    simp only [RtState.readSlice, Mem.readSlice, hblk, List.length_nil]
    exact PLVal.getSlice_zero_eq_some_iff.mpr (by simpa using hle)
  · iintro Hσ _ Hsl
    iapply plStateInterp_slice_lookup hne $$ Hσ Hsl

/-- Update a single cell `addr ↦cell c` to `addr ↦cell c'` in `PLStateInterp σ`. -/
theorem plStateInterp_cell_update {σ : RtState} {addr : Addr} {c : Cell} (c' : Cell) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦cell c) ==∗
      ∃ σ', ⌜σ.writeSlice addr [c'] = some σ'⌝ ∗ PLStateInterp σ' ∗ (addr ↦cell c') := by
  unfold PLStateInterp pointsToCell
  iintro ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩ Hpt
  icases ghost_map_lookup $$ Hcell Hpt with %hget
  obtain ⟨vs, hvs, hc⟩ := (hcons.cell_iff addr c).mp hget
  imod ghost_map_update c' $$ Hcell Hpt with ⟨Hcell', Hpt'⟩
  imodintro
  let σ' : RtState := { σ with heap := Mem.set σ.heap addr.blockId (vs.set addr.offset c') }
  iexists σ'
  have hwrite : σ.writeSlice addr [c'] = some σ' := by
    simp [RtState.writeSlice, Mem.writeSlice, hvs, PLVal.setSlice_singleton_of_getElem? hc c', σ']
  iframe Hpt'
  isplit
  · ipureintro; exact hwrite
  · iexists m_sz, (Iris.Std.PartialMap.insert (M := AddrMapF) m_cell addr c')
    iframe Hfn Hsz Hcell'
    ipureintro
    exact hcons.update_cell c' hvs hc

/-- Update a non-empty slice `addr ↦slice vs` (`vs ≠ []`) to `addr ↦slice vs'` (`vs'.length = vs.length`)
    in `PLStateInterp σ`. -/
theorem plStateInterp_slice_update {σ : RtState} {addr : Addr} {vs vs' : PLVal}
    (hne : vs ≠ []) (hlen : vs'.length = vs.length) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (addr ↦slice vs) ==∗
      ∃ σ', ⌜σ.writeSlice addr vs' = some σ'⌝ ∗ PLStateInterp σ' ∗ (addr ↦slice vs') := by
  induction vs generalizing σ addr vs' with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases vs' with
    | nil => simp at hlen
    | cons c' rest' =>
      have hlen' : rest'.length = rest.length := Nat.succ.inj hlen
      cases rest with
      | nil =>
        cases rest' with
        | nil =>
          simp only [pointsToSlice_cons, pointsToSlice_nil]
          iintro Hσ ⟨Hc, -⟩
          imod plStateInterp_cell_update c' $$ Hσ Hc with ⟨%σ', %hw, Hσ', Hc'⟩
          imodintro
          iexists σ'
          iframe Hσ' Hc'
          ipureintro
          exact hw
        | cons _ _ => simp at hlen'
      | cons c₂ rest₂ =>
        rw [pointsToSlice_cons, pointsToSlice_cons (vs := rest')]
        iintro Hσ ⟨Hc, Hrest⟩
        imod plStateInterp_cell_update c' $$ Hσ Hc with ⟨%σ₁, %hw₁, Hσ₁, Hc'⟩
        imod ih (by nofun) hlen' (σ := σ₁) (addr := addr.shift 1) $$ Hσ₁ Hrest
          with ⟨%σ₂, %hw₂, Hσ₂, Hrest'⟩
        imodintro
        iexists σ₂
        iframe Hσ₂ Hc' Hrest'
        ipureintro
        rw [RtState.writeSlice_cons, hw₁, Option.bind_some, hw₂]

/-- Helper: allocate a contiguous list of cells `vs` at `⟨bi, off⟩` in `m_cell`
    when all offsets `≥ off` at block `bi` are currently `none` in `m_cell`. -/
private theorem ghost_map_insertCells {m_cell : AddrMapF Cell} {bi : BlockId} (off : Nat) (vs : List Cell)
    (hnone : ∀ k, off ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, k⟩ = none) :
    ⊢@{IProp GF} ((PLGS.cellName GF) ↪●MAP m_cell) ==∗
      ((PLGS.cellName GF) ↪●MAP (insertCells m_cell ⟨bi, off⟩ vs)) ∗ (⟨bi, off⟩ ↦slice vs) := by
  induction vs generalizing off with
  | nil =>
    simp only [insertCells, pointsToSlice_nil]
    iintro Hcell; imodintro; iframe Hcell
  | cons c vs ih =>
    rw [insertCells, pointsToSlice_cons, Addr.shift]
    iintro Hcell
    have hnone' : ∀ k, off + 1 ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨bi, k⟩ = none :=
      fun k hk => hnone k (by omega)
    imod ih (off + 1) hnone' $$ Hcell with ⟨Hcell₁, Hvs⟩
    have hget_off : Iris.Std.PartialMap.get? (M := AddrMapF) (insertCells m_cell ⟨bi, off + 1⟩ vs) ⟨bi, off⟩ = none :=
      get?_insertCells_of_lt hnone
    imod ghost_map_insert ⟨bi, off⟩ c hget_off $$ Hcell₁ with ⟨Hcell₂, Hc⟩
    imodintro
    unfold pointsToCell
    iframe Hcell₂ Hc Hvs

/-- Allocate a fresh block `Mem.allocBlock σ.heap vs = (bi, heap')`, updating `PLStateInterp σ`
    and producing `bi ↦sz vs.length` and `⟨bi, 0⟩ ↦slice vs`. -/
theorem plStateInterp_allocBlock {σ : RtState} {vs : PLVal} {bi : BlockId} {heap' : Mem}
    (halloc : Mem.allocBlock σ.heap vs = (bi, heap')) :
    ⊢@{IProp GF} PLStateInterp σ ==∗
      PLStateInterp { σ with heap := heap' } ∗ (bi ↦sz vs.length) ∗ (⟨bi, 0⟩ ↦slice vs) := by
  have hbi : bi = Mem.freshBlock σ.heap := by injection halloc with h₁ _; exact h₁.symm
  subst hbi
  have hheap' : heap' = Mem.set σ.heap (Mem.freshBlock σ.heap) vs := by
    injection halloc with _ h₂; exact h₂.symm
  subst hheap'
  have hfresh : Mem.get? σ.heap (Mem.freshBlock σ.heap) = none := Mem.get?_freshBlock σ.heap
  unfold PLStateInterp blockSize
  iintro ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩
  have hsz_none := hcons.size_none_of_get?_none hfresh
  have hcell_none : ∀ k, 0 ≤ k → Iris.Std.PartialMap.get? (M := AddrMapF) m_cell ⟨Mem.freshBlock σ.heap, k⟩ = none :=
    fun k _ => hcons.cell_none_of_get?_none hfresh k
  imod ghost_map_insert (Mem.freshBlock σ.heap) vs.length hsz_none $$ Hsz with ⟨Hsz', Hbi_sz⟩
  imod ghost_map_insertCells 0 vs hcell_none $$ Hcell with ⟨Hcell', Hbi_sl⟩
  imodintro
  iframe Hbi_sz Hbi_sl
  iexists (Iris.Std.PartialMap.insert (M := MemF) m_sz (Mem.freshBlock σ.heap) vs.length),
          (insertCells m_cell ⟨Mem.freshBlock σ.heap, 0⟩ vs)
  iframe Hfn Hsz' Hcell'
  ipureintro
  exact hcons.insert_block vs hfresh

/-- Helper: delete a contiguous slice `⟨bi, off⟩ ↦slice vs` from `m_cell`. -/
private theorem ghost_map_deleteCells {m_cell : AddrMapF Cell} {bi : BlockId} (off : Nat) (vs : List Cell) :
    ⊢@{IProp GF} ((PLGS.cellName GF) ↪●MAP m_cell) -∗ (⟨bi, off⟩ ↦slice vs) ==∗
      ((PLGS.cellName GF) ↪●MAP (deleteCells m_cell ⟨bi, off⟩ vs.length)) := by
  induction vs generalizing off with
  | nil =>
    simp only [pointsToSlice_nil, List.length_nil, deleteCells]
    iintro Hcell _; imodintro; iexact Hcell
  | cons c vs ih =>
    rw [pointsToSlice_cons, List.length_cons, deleteCells, Addr.shift]
    iintro Hcell ⟨Hc, Hvs⟩
    imod ih (off + 1) $$ Hcell Hvs with Hcell₁
    unfold pointsToCell
    iapply ghost_map_delete ⟨bi, off⟩ c $$ Hcell₁ Hc

/-- Helper: owning `⟨bi, off⟩ ↦slice vs` against `PLStateInterp σ` entails that for every `i < vs.length`,
    the block `blk` at `bi` satisfies `blk[off + i]? = vs[i]?`. -/
private theorem plStateInterp_slice_getElem? {σ : RtState} {bi : BlockId} {off : Nat}
    {dq : DFrac} {vs : PLVal} {blk : PLVal}
    (hblk : Mem.get? σ.heap bi = some blk) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (⟨bi, off⟩ ↦slice{dq} vs) -∗
      ⌜∀ i, i < vs.length → blk[off + i]? = vs[i]?⌝ := by
  induction vs generalizing off with
  | nil =>
    iintro _ _; ipureintro; intro i hi; simp at hi
  | cons c vs ih =>
    rw [pointsToSlice_cons, Addr.shift]
    iintro Hσ ⟨Hc, Hvs⟩
    icases plStateInterp_cell_lookup $$ Hσ Hc with %hc
    icases ih (off := off + 1) $$ Hσ Hvs with %hrest
    ipureintro
    intro i hi
    cases i with
    | zero =>
      simp only [RtState.readSlice, Mem.readSlice, hblk] at hc
      simpa using PLVal.getSlice_one_eq_some_iff.mp hc
    | succ i =>
      have hi' : i < vs.length := Nat.lt_of_succ_lt_succ hi
      have h := hrest i hi'
      have heq : off + (i + 1) = off + 1 + i := by omega
      rw [heq, List.getElem?_cons_succ]
      exact h

/-- Deallocate a block `bi` given full ownership of `bi ↦sz sz` and `⟨bi, 0⟩ ↦slice vs`
    with `vs.length = sz`. -/
theorem plStateInterp_deallocBlock {σ : RtState} {bi : BlockId} {sz : Nat} {vs : PLVal}
    (hlen : vs.length = sz) :
    ⊢@{IProp GF} PLStateInterp σ -∗ (bi ↦sz sz) -∗ (⟨bi, 0⟩ ↦slice vs) ==∗
      ⌜Mem.get? σ.heap bi = some vs ∧ Mem.deallocBlock σ.heap bi = some (Mem.erase σ.heap bi)⌝ ∗
      PLStateInterp { σ with heap := Mem.erase σ.heap bi } := by
  subst hlen
  iintro Hσ Hbi_sz Hbi_sl
  icases plStateInterp_blockSize_lookup $$ Hσ Hbi_sz with %hblk
  obtain ⟨blk, hblk_get, hblk_len⟩ := hblk
  icases plStateInterp_slice_getElem? hblk_get $$ Hσ Hbi_sl with %hblk_cells
  have hblk_eq : blk = vs := by
    refine PLVal.eq_of_length_eq_of_getElem? hblk_len (fun i hi => ?_)
    simpa using hblk_cells i (by omega)
  subst blk
  unfold PLStateInterp blockSize
  icases Hσ with ⟨%m_sz, %m_cell, %hcons, Hfn, Hsz, Hcell⟩
  let sz₀ := vs.length
  imod (ghost_map_delete bi sz₀) $$ Hsz Hbi_sz with Hsz'
  imod ghost_map_deleteCells 0 vs $$ Hcell Hbi_sl with Hcell'
  imodintro
  isplit
  · ipureintro
    exact ⟨hblk_get, by simp [Mem.deallocBlock, hblk_get]⟩
  · iexists (Iris.Std.PartialMap.delete (M := MemF) m_sz bi),
            (deleteCells m_cell ⟨bi, 0⟩ sz₀)
    iframe Hfn Hsz' Hcell'
    ipureintro
    exact hcons.delete_block hblk_get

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
theorem plStateInterp_allocParams {σ : RtState} {vmap vmap' : VarMap} {heap' : Mem}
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
            (Iris.Std.PartialMap.insert (M := VarMapF) vmap x (Mem.allocBlock σ.heap v).1)
            (Mem.allocBlock σ.heap v).2 xs vs with
        | none => rw [halloc'] at halloc; simp at halloc
        | some res =>
          rcases res with ⟨vmap₂, heap₂, bis⟩
          rw [halloc'] at halloc
          simp only [Option.some.injEq, Prod.mk.injEq] at halloc
          rcases halloc with ⟨rfl, rfl, rfl⟩
          iintro Hσ
          imod plStateInterp_allocBlock (bi := (Mem.allocBlock σ.heap v).1)
            (heap' := (Mem.allocBlock σ.heap v).2) rfl $$ Hσ with ⟨Hσ₁, Hsz, Hsl⟩
          imod ih (σ := { σ with heap := (Mem.allocBlock σ.heap v).2 }) halloc' $$ Hσ₁
            with ⟨Hσ₂, Hrest⟩
          imodintro
          rw [List.zip_cons_cons, ownBlocks_cons]
          iframe Hσ₂ Hsz Hsl Hrest

/-- Allocate local variable blocks via `allocLocals`, producing
    `ownBlocks (localBlocks.zip (vars.map (fun p => List.replicate p.2 .bot)))`. -/
theorem plStateInterp_allocLocals {σ : RtState} {vmap vmap' : VarMap} {heap' : Mem}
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
            (Mem.allocBlock σ.heap (List.replicate sz .bot)).1)
          (Mem.allocBlock σ.heap (List.replicate sz .bot)).2 rest with
      | none => rw [halloc'] at halloc; simp at halloc
      | some res =>
        rcases res with ⟨vmap₂, heap₂, bis⟩
        rw [halloc'] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl, rfl⟩
        iintro Hσ
        imod plStateInterp_allocBlock
          (bi := (Mem.allocBlock σ.heap (List.replicate sz .bot)).1)
          (heap' := (Mem.allocBlock σ.heap (List.replicate sz .bot)).2) rfl $$ Hσ
          with ⟨Hσ₁, Hsz, Hsl⟩
        imod ih (σ := { σ with heap := (Mem.allocBlock σ.heap (List.replicate sz .bot)).2 })
          halloc' $$ Hσ₁ with ⟨Hσ₂, Hrest⟩
        imodintro
        rw [List.map_cons, List.zip_cons_cons, ownBlocks_cons]
        iframe Hσ₂ Hsz Hsl Hrest

/-- Ghost state update for `initCallFrame`: allocates the parameter, return, and local blocks
    in `PLStateInterp σ`, yielding `retBlock ↦sz fd.retSz`,
    `⟨retBlock, 0⟩ ↦slice (List.replicate fd.retSz .bot)`, and `ownBlocks bvs`
    with `bvs.map Prod.fst = localBlocks`. -/
theorem plStateInterp_initCallFrame {σ : RtState} {fd : FunDecl} {argVals : List PLVal}
    {calleeEnv : VarEnv} {heap' : Mem} {localBlocks : List BlockId} {retBlock : BlockId}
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
      ∃ heap', ⌜Mem.deallocBlocks σ.heap (bvs.map Prod.fst) = some heap'⌝ ∗
        PLStateInterp { σ with heap := heap' } := by
  induction bvs generalizing σ with
  | nil =>
    simp only [ownBlocks_nil, List.map_nil, Mem.deallocBlocks]
    iintro Hσ _; imodintro; iexists σ.heap; iframe Hσ; ipureintro; rfl
  | cons hd tl ih =>
    rcases hd with ⟨bi, vs⟩
    rw [ownBlocks_cons, List.map_cons]
    iintro Hσ ⟨Hsz, Hsl, Hrest⟩
    imod plStateInterp_deallocBlock rfl $$ Hσ Hsz Hsl with ⟨%hdealloc, Hσ₁⟩
    imod ih (σ := { σ with heap := Mem.erase σ.heap bi }) $$ Hσ₁ Hrest with ⟨%heap', %hrest, Hσ₂⟩
    imodintro
    iexists heap'
    iframe Hσ₂
    ipureintro
    simp only [Mem.deallocBlocks, hdealloc.2]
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
  iexists (Mem.erase heap₁ retBlock)
  iframe Hσ₂
  ipureintro
  rcases hret with ⟨hget_ret, hdealloc_ret⟩
  have hread_ret : Mem.readSlice heap₁ ⟨retBlock, 0⟩ retSz = some v_ret := by
    subst hlen
    simp only [Mem.readSlice, hget_ret, PLVal.getSlice_zero]
    exact PLVal.takeExact_self v_ret
  simp [popCallFrame, hdealloc_locals, hread_ret, hdealloc_ret]

end Resources

/-! ## Section 6: Ghost State Initialization for Adequacy -/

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
      iprop(PLStateInterp { fns := fns, heap := (∅ : Mem) } ∗
        [∗map] f ↦ fd ∈ fns, (f ↦fn fd)) := by
  imod ghost_map_alloc (H := FnEnvF) fns with ⟨%γfn, Hfn_auth, Hfn_elems⟩
  imod (ghost_map_auth_persist γfn (DFrac.own 1) fns) $$ Hfn_auth with Hfn_auth_p
  imod (ghost_map_elems_persist γfn fns) $$ Hfn_elems with Hfn_elems_p
  imod ghost_map_alloc_empty (K := BlockId) (V := Nat) (H := MemF) with ⟨%γsz, Hsz_auth⟩
  imod ghost_map_alloc_empty (K := Addr) (V := Cell) (H := AddrMapF) with ⟨%γcell, Hcell_auth⟩
  imodintro
  iexists γfn, γsz, γcell
  letI instPLGS : PLGS hlc GF :=
    { toPLGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  unfold PLStateInterp pointsToFn
  iframe Hfn_elems_p
  iexists (∅ : MemF Nat), (∅ : AddrMapF Cell)
  iframe Hfn_auth_p Hsz_auth Hcell_auth
  ipureintro
  exact HeapConsistent.empty

/-- Allocate ghost state for an initial runtime state `σ : RtState` when `σ.heap = ∅`,
    yielding `PLGS hlc GF`, `PLStateInterp σ`, and persistent `f ↦fn fd` for all `(f, fd) ∈ σ.fns`. -/
theorem plGhost_init_empty [PLGpreS hlc GF] [InvGS_gen hlc GF] (fns : FnEnv) :
    ⊢@{IProp GF} |==> ∃ (_ : PLGS hlc GF),
      PLStateInterp { fns := fns, heap := (∅ : Mem) } ∗
      [∗map] f ↦ fd ∈ fns, (f ↦fn fd) := by
  imod plGhost_init_empty_names (GF := GF) fns with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  imodintro
  letI instPLGS : PLGS hlc GF :=
    { toPLGpreS := inferInstance
      invGS := inferInstance
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  iexists instPLGS
  iframe Hσ Hfns

end Initialization

end LeanDev.PL.Iris
