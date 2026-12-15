/-
  Pure Mathematical Specification, Whole-File Flat-Block Compaction Correspondence,
  and Descending-`Vec<Int>` Min-Priority-Queue Loop Invariants for
  Advent of Code 2024 Day 09 Part 2 (`flatChecksum 0 (compactWholeFiles (expandDisk disk))`).
-/
import LeanDev.Examples.Aoc.Aoc2024Day09Part1Spec

namespace LeanDev.LLBC.Aoc2024Day09

/-! ## Section 1: Declarative Flat-Block Whole-File Compaction (`compactWholeFiles`) -/

/-- Decidable check that `[start, start + len)` lies in bounds and consists entirely of `none`. -/
def isFreeSpan (blocks : List (Option Nat)) (start len : Nat) : Bool :=
  decide (start + len ≤ blocks.length) &&
    ((List.range len).all fun off => blocks[start + off]? == some none)

theorem isFreeSpan_iff (blocks : List (Option Nat)) (start len : Nat) :
    isFreeSpan blocks start len = true ↔ start + len ≤ blocks.length ∧
      ∀ k, start ≤ k → k < start + len → blocks[k]? = some none := by
  simp only [isFreeSpan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨hlen, hall⟩ => ⟨hlen, fun k hk1 hk2 => ?_⟩,
    fun ⟨hlen, hnone⟩ => ⟨hlen, fun off hoff => hnone (start + off) (by omega) (by omega)⟩⟩
  have h := hall (k - start) (by omega); rwa [show start + (k - start) = k by omega] at h

/-- Scan upward from `g` below `limit` for the leftmost free span of length `len`. -/
def findLeftmostGapAux (blocks : List (Option Nat)) (len limit g : Nat) : Option Nat :=
  if g < limit then
    if isFreeSpan blocks g len then some g else findLeftmostGapAux blocks len limit (g + 1)
  else none
termination_by limit - g

/-- Find the smallest starting index `g < limit` with `isFreeSpan blocks g len = true`. -/
def findLeftmostGap (blocks : List (Option Nat)) (len limit : Nat) : Option Nat :=
  findLeftmostGapAux blocks len limit 0

def findLeftmostGapFuel (blocks : List (Option Nat)) (len g : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 => if isFreeSpan blocks g len then some g else findLeftmostGapFuel blocks len (g + 1) rem

theorem findLeftmostGapAux_eq_fuel (blocks : List (Option Nat)) (len : Nat) :
    ∀ (rem limit g : Nat), limit - g = rem →
      findLeftmostGapAux blocks len limit g = findLeftmostGapFuel blocks len g rem
  | 0, limit, g, _ => by rw [findLeftmostGapAux]; simp [findLeftmostGapFuel, show ¬ (g < limit) by omega]
  | rem + 1, limit, g, _ => by
    rw [findLeftmostGapAux]; simp only [show g < limit by omega, ↓reduceIte, findLeftmostGapFuel]
    split
    · rfl
    · exact findLeftmostGapAux_eq_fuel blocks len rem limit (g + 1) (by omega)

theorem findLeftmostGap_eq_fuel (blocks : List (Option Nat)) (len limit : Nat) :
    findLeftmostGap blocks len limit = findLeftmostGapFuel blocks len 0 limit :=
  findLeftmostGapAux_eq_fuel blocks len limit limit 0 (Nat.sub_zero limit)

theorem findLeftmostGapAux_spec (blocks : List (Option Nat)) (len limit g : Nat) :
    (∀ g', g ≤ g' → g' < limit → (findLeftmostGapAux blocks len limit g = some g' ↔
      isFreeSpan blocks g' len = true ∧ ∀ k, g ≤ k → k < g' → isFreeSpan blocks k len = false)) ∧
    (findLeftmostGapAux blocks len limit g = none ↔
      ∀ k, g ≤ k → k < limit → isFreeSpan blocks k len = false) ∧
    (∀ g', findLeftmostGapAux blocks len limit g = some g' → g ≤ g' ∧ g' < limit) := by
  induction hd : limit - g generalizing g with
  | zero =>
    have hnot : ¬ (g < limit) := by omega
    rw [findLeftmostGapAux]; simp only [hnot, ↓reduceIte, reduceCtorEq, true_iff]
    exact ⟨fun _ hg1 hg2 => absurd (Nat.lt_of_le_of_lt hg1 hg2) hnot,
      fun _ hk1 hk2 => absurd (Nat.lt_of_le_of_lt hk1 hk2) hnot, fun _ h => by simp at h⟩
  | succ d ih =>
    have hlt : g < limit := by omega
    rcases ih (g + 1) (by omega) with ⟨ih_some, ih_none, ih_rng⟩
    rw [findLeftmostGapAux]; simp only [hlt, ↓reduceIte]
    by_cases hspan : isFreeSpan blocks g len = true
    · simp only [hspan, ↓reduceIte, Option.some.injEq, reduceCtorEq]
      refine ⟨fun g' hg1 _ => ?_, ⟨fun h => by simp at h, fun hall => ?_⟩,
        fun g' h => by subst h; exact ⟨Nat.le_refl _, hlt⟩⟩
      · refine ⟨fun heq => by subst heq; exact ⟨hspan, fun _ _ _ => by omega⟩, fun ⟨_, hmin⟩ => ?_⟩
        exact if hne : g = g' then hne else by
          have hf := hmin g (Nat.le_refl _) (by omega); rw [hspan] at hf; cases hf
      · have hf := hall g (Nat.le_refl _) hlt; rw [hspan] at hf; cases hf
    · have hspan_f : isFreeSpan blocks g len = false := Bool.eq_false_iff.mpr hspan
      simp only [hspan_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun g' hg1 hg2 => ?_, ?_, fun g' h => by have := ih_rng g' h; omega⟩
      · by_cases hgg' : g = g'
        · subst hgg'; exact ⟨fun h => by have := ih_rng g h; omega,
            fun ⟨htrue, _⟩ => by rw [hspan_f] at htrue; cases htrue⟩
        · rw [ih_some g' (by omega) hg2]
          refine ⟨fun ⟨htrue, hmin⟩ => ⟨htrue, fun k hk1 hk2 =>
              if hkg : k = g then hkg ▸ hspan_f else hmin k (by omega) hk2⟩,
            fun ⟨htrue, hmin⟩ => ⟨htrue, fun k hk1 hk2 => hmin k (by omega) hk2⟩⟩
      · rw [ih_none]
        exact ⟨fun hall k hk1 hk2 => if hkg : k = g then hkg ▸ hspan_f else hall k (by omega) hk2,
          fun hall k hk1 hk2 => hall k (by omega) hk2⟩

theorem findLeftmostGap_some_iff (blocks : List (Option Nat)) (len limit g : Nat) :
    findLeftmostGap blocks len limit = some g ↔ g < limit ∧ isFreeSpan blocks g len = true ∧
      ∀ g', g' < g → isFreeSpan blocks g' len = false := by
  rcases findLeftmostGapAux_spec blocks len limit 0 with ⟨hsome, _, hrng⟩
  refine ⟨fun hfound => ?_, fun ⟨hlt, hspan, hmin⟩ =>
    (hsome g (Nat.zero_le _) hlt).mpr ⟨hspan, fun k _ hk => hmin k hk⟩⟩
  have hlt := (hrng g hfound).2; have hm := (hsome g (Nat.zero_le _) hlt).mp hfound
  exact ⟨hlt, hm.1, fun g' hg' => hm.2 g' (Nat.zero_le _) hg'⟩

theorem findLeftmostGap_none_iff (blocks : List (Option Nat)) (len limit : Nat) :
    findLeftmostGap blocks len limit = none ↔ ∀ g, g < limit → isFreeSpan blocks g len = false := by
  have h := (findLeftmostGapAux_spec blocks len limit 0).2.1
  exact ⟨fun hnone g hg => h.mp hnone g (Nat.zero_le _) hg, fun hall => h.mpr fun g _ hg => hall g hg⟩

/-- Overwrite `[start, start + len)` in `blocks` with value `v`. -/
def writeRun (blocks : List (Option Nat)) (start len : Nat) (v : Option Nat) : List (Option Nat) :=
  blocks.mapIdx fun k x => if start ≤ k ∧ k < start + len then v else x

@[simp] theorem writeRun_length (blocks : List (Option Nat)) (start len : Nat) (v : Option Nat) :
    (writeRun blocks start len v).length = blocks.length := by simp [writeRun]

theorem writeRun_getElem?_in (blocks : List (Option Nat)) (start len : Nat) (v : Option Nat)
    (k : Nat) (hk : k < blocks.length) (h1 : start ≤ k) (h2 : k < start + len) :
    (writeRun blocks start len v)[k]? = some v := by simp [writeRun, hk, h1, h2]

theorem writeRun_getElem?_out (blocks : List (Option Nat)) (start len : Nat) (v : Option Nat)
    (k : Nat) (hout : ¬ (start ≤ k ∧ k < start + len)) :
    (writeRun blocks start len v)[k]? = blocks[k]? := by
  by_cases hk : k < blocks.length
  · simp [writeRun, hk, hout]
  · have hge : blocks.length ≤ k := by omega
    rw [List.getElem?_eq_none (by simpa [writeRun] using hge), List.getElem?_eq_none hge]

theorem writeRun_zero_len (blocks : List (Option Nat)) (start : Nat) (v : Option Nat) :
    writeRun blocks start 0 v = blocks := by
  apply List.ext_getElem (by simp [writeRun]); intro k _ _; simp [writeRun]; omega

theorem writeRun_cons (x : Option Nat) (xs : List (Option Nat)) (start len : Nat) (v : Option Nat) :
    writeRun (x :: xs) start len v = (if start ≤ 0 ∧ 0 < start + len then v else x) ::
      (match start with | 0 => writeRun xs 0 (len - 1) v | start' + 1 => writeRun xs start' len v) := by
  simp only [writeRun, List.mapIdx_cons]; congr 1
  rcases start with _ | start'
  · rcases len with _ | len'
    · apply List.ext_getElem (by simp); intro k _ _; simp [List.getElem_mapIdx]
    · apply List.ext_getElem (by simp); intro k _ _
      simp [List.getElem_mapIdx]
  · dsimp only; apply List.ext_getElem (by simp); intro k _ _
    simp [List.getElem_mapIdx, show (k + 1 < start' + 1 + len ↔ k < start' + len) by omega]

/-- Maximum file ID appearing as `some id` in `blocks` (or `0` if none). -/
def maxFileId : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => maxFileId rest
  | some id :: rest => max id (maxFileId rest)

theorem le_maxFileId_of_mem (blocks : List (Option Nat)) (id : Nat) (hmem : some id ∈ blocks) :
    id ≤ maxFileId blocks := by
  induction blocks with
  | nil => simp at hmem
  | cons x rest ih =>
    rcases x with _ | id0
    · simp only [List.mem_cons, reduceCtorEq, false_or] at hmem; exact ih hmem
    · rcases (by simpa using hmem : id = id0 ∨ some id ∈ rest) with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

theorem maxFileId_le_of_forall (blocks : List (Option Nat)) (M : Nat)
    (hbound : ∀ id, some id ∈ blocks → id ≤ M) : maxFileId blocks ≤ M := by
  induction blocks with
  | nil => simp [maxFileId]
  | cons x rest ih =>
    rcases x with _ | id0
    · exact ih fun id hid => hbound id (List.mem_cons_of_mem none hid)
    · exact Nat.max_le.mpr ⟨hbound id0 List.mem_cons_self,
        ih fun id hid => hbound id (List.mem_cons_of_mem (some id0) hid)⟩

/-- Attempt to move whole file `id` to the leftmost free span strictly before its start `pos`. -/
def moveFileWhole (blocks : List (Option Nat)) (id : Nat) : List (Option Nat) :=
  match blocks.idxOf? (some id) with
  | none => blocks
  | some pos =>
    let len := blocks.count (some id)
    match findLeftmostGap blocks len pos with
    | none => blocks
    | some g => writeRun (writeRun blocks pos len none) g len (some id)

/-- Whole-file compaction pass processing file IDs from `m` down to `0`. -/
def compactWholeFilesFrom (blocks : List (Option Nat)) : Nat → List (Option Nat)
  | 0 => moveFileWhole blocks 0
  | m + 1 => compactWholeFilesFrom (moveFileWhole blocks (m + 1)) m

/-- Top-level declarative flat-block whole-file compaction for `part2`. -/
def compactWholeFiles (blocks : List (Option Nat)) : List (Option Nat) :=
  compactWholeFilesFrom blocks (maxFileId blocks)

def moveFileWholeFuel (blocks : List (Option Nat)) (id : Nat) : List (Option Nat) :=
  match blocks.idxOf? (some id) with
  | none => blocks
  | some pos =>
    let len := blocks.count (some id)
    match findLeftmostGapFuel blocks len 0 pos with
    | none => blocks
    | some g => writeRun (writeRun blocks pos len none) g len (some id)

theorem moveFileWhole_eq_fuel (blocks : List (Option Nat)) (id : Nat) :
    moveFileWhole blocks id = moveFileWholeFuel blocks id := by
  simp only [moveFileWhole, moveFileWholeFuel, findLeftmostGap_eq_fuel]

def compactWholeFilesFromFuel (blocks : List (Option Nat)) : Nat → List (Option Nat)
  | 0 => moveFileWholeFuel blocks 0
  | m + 1 => compactWholeFilesFromFuel (moveFileWholeFuel blocks (m + 1)) m

theorem compactWholeFilesFrom_eq_fuel (blocks : List (Option Nat)) (m : Nat) :
    compactWholeFilesFrom blocks m = compactWholeFilesFromFuel blocks m := by
  induction m generalizing blocks with
  | zero => exact moveFileWhole_eq_fuel blocks 0
  | succ m ih =>
    simp only [compactWholeFilesFrom, compactWholeFilesFromFuel, ← moveFileWhole_eq_fuel]
    exact ih (moveFileWhole blocks (m + 1))

def compactWholeFilesFuel (blocks : List (Option Nat)) : List (Option Nat) :=
  compactWholeFilesFromFuel blocks (maxFileId blocks)

theorem compactWholeFiles_eq_fuel (blocks : List (Option Nat)) :
    compactWholeFiles blocks = compactWholeFilesFuel blocks :=
  compactWholeFilesFrom_eq_fuel blocks (maxFileId blocks)

/-! ### List Indexing and Checksum Delta Lemmas -/

theorem idxOf?_eq_some_of_span {α : Type _} [BEq α] [LawfulBEq α]
    (xs : List α) (a : α) (pos len : Nat) (hlen : 0 < len) (hbd : pos + len ≤ xs.length)
    (hspan : ∀ k, xs[k]? = some a ↔ pos ≤ k ∧ k < pos + len) : xs.idxOf? a = some pos := by
  induction xs generalizing pos with
  | nil => simp at hbd; omega
  | cons x rest ih =>
    rcases pos with _ | pos'
    · have h0 : (x :: rest)[0]? = some a := (hspan 0).mpr ⟨Nat.le_refl _, by omega⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
      simp [List.idxOf?_cons]
    · have hxne : x ≠ a := fun h => by have hc := (hspan 0).mp (by simp [h]); omega
      have hrest : ∀ k, rest[k]? = some a ↔ pos' ≤ k ∧ k < pos' + len := fun k => by
        have hk := hspan (k + 1); simp only [List.getElem?_cons_succ] at hk; rw [hk]; omega
      simp [List.idxOf?_cons, beq_false_of_ne hxne, ih pos' (by simp at hbd; omega) hrest]

theorem idxOf?_eq_none_of_empty {α : Type _} [BEq α] [LawfulBEq α]
    (xs : List α) (a : α) (hempty : ∀ k : Nat, xs[k]? ≠ some a) : xs.idxOf? a = none := by
  rw [List.idxOf?_eq_none_iff]; intro hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  exact hempty k (by rw [List.getElem?_eq_getElem hk, hget])

theorem count_eq_of_span {α : Type _} [BEq α] [LawfulBEq α]
    (xs : List α) (a : α) (pos len : Nat) (hbd : pos + len ≤ xs.length)
    (hspan : ∀ k, xs[k]? = some a ↔ pos ≤ k ∧ k < pos + len) : xs.count a = len := by
  induction xs generalizing pos len with
  | nil =>
    simp at hbd
    by_cases hl0 : len = 0
    · subst hl0; simp
    · have h0 := (hspan pos).mpr ⟨Nat.le_refl _, by omega⟩; simp at h0
  | cons x rest ih =>
    rcases pos with _ | pos'
    · rcases len with _ | len'
      · have hempty : ∀ k : Nat, rest[k]? ≠ some a := fun k hk => by
          have := (hspan (k + 1)).mp (by simp [hk]); omega
        have hxne : x ≠ a := fun h => by have := (hspan 0).mp (by simp [h]); omega
        have hc0 : rest.count a = 0 := List.count_eq_zero.mpr fun ha => by
          rcases List.mem_iff_getElem.mp ha with ⟨k, hk, hget⟩
          exact hempty k (by simp [List.getElem?_eq_getElem hk, hget])
        simp [List.count_cons, beq_false_of_ne hxne, hc0]
      · have hx : x = a := by simpa using (hspan 0).mpr ⟨Nat.le_refl _, Nat.zero_lt_succ _⟩
        subst hx
        have hrest : ∀ k, rest[k]? = some x ↔ 0 ≤ k ∧ k < 0 + len' := fun k => by
          have hk := hspan (k + 1); simp only [List.getElem?_cons_succ] at hk; rw [hk]; omega
        simp [ih 0 len' (by simp at hbd; omega) hrest]
    · have hxne : x ≠ a := fun h => by have := (hspan 0).mp (by simp [h]); omega
      have hrest : ∀ k, rest[k]? = some a ↔ pos' ≤ k ∧ k < pos' + len := fun k => by
        have hk := hspan (k + 1); simp only [List.getElem?_cons_succ] at hk; rw [hk]; omega
      simp [List.count_cons, beq_false_of_ne hxne, ih pos' len (by simp at hbd; omega) hrest]

theorem flatChecksum_writeRun_erase (blocks : List (Option Nat)) (p start len m : Nat)
    (hlen : start + len ≤ blocks.length)
    (hmem : ∀ k, start ≤ k → k < start + len → blocks[k]? = some (some m)) :
    flatChecksum p (writeRun blocks start len none) + rangeChecksum (p + start) len m =
      flatChecksum p blocks := by
  induction blocks generalizing p start len with
  | nil => simp at hlen; simp [hlen.2, writeRun, flatChecksum]
  | cons x xs ih =>
    rw [writeRun_cons]
    rcases start with _ | start'
    · rcases len with _ | len'
      · simp [writeRun_zero_len xs 0 none, rangeChecksum]
      · have hx : x = some m := by simpa using hmem 0 (Nat.le_refl _) (Nat.zero_lt_succ _)
        subst hx
        have ih_res := ih (p + 1) 0 len' (by simp at hlen; omega)
          (fun k _ hk => by simpa using hmem (k + 1) (Nat.zero_le _) (by omega))
        simp only [Nat.zero_le, Nat.zero_add, Nat.zero_lt_succ, and_self, ↓reduceIte,
          Nat.add_sub_cancel, flatChecksum, Nat.add_zero, rangeChecksum_succ] at ih_res ⊢
        omega
    · have h0not : ¬ (start' + 1 ≤ 0 ∧ 0 < start' + 1 + len) := by omega
      have ih_res := ih (p + 1) start' len (by simp at hlen; omega)
        (fun k hk1 hk2 => by simpa using hmem (k + 1) (by omega) (by omega))
      rw [show p + 1 + start' = p + (start' + 1) by omega] at ih_res
      simp only [h0not, ↓reduceIte]
      rcases x with _ | xid <;> simp only [flatChecksum] <;> omega

theorem flatChecksum_writeRun_fill (blocks : List (Option Nat)) (p start len m : Nat)
    (hlen : start + len ≤ blocks.length)
    (hnone : ∀ k, start ≤ k → k < start + len → blocks[k]? = some none) :
    flatChecksum p (writeRun blocks start len (some m)) =
      flatChecksum p blocks + rangeChecksum (p + start) len m := by
  induction blocks generalizing p start len with
  | nil => simp at hlen; simp [hlen.2, writeRun, flatChecksum]
  | cons x xs ih =>
    rw [writeRun_cons]
    rcases start with _ | start'
    · rcases len with _ | len'
      · simp [writeRun_zero_len xs 0 (some m), rangeChecksum]
      · have hx : x = none := by simpa using hnone 0 (Nat.le_refl _) (Nat.zero_lt_succ _)
        subst hx
        have ih_res := ih (p + 1) 0 len' (by simp at hlen; omega)
          (fun k _ hk => by simpa using hnone (k + 1) (Nat.zero_le _) (by omega))
        simp only [Nat.zero_le, Nat.zero_add, Nat.zero_lt_succ, and_self, ↓reduceIte,
          Nat.add_sub_cancel, flatChecksum, rangeChecksum_succ, Nat.add_zero] at ih_res ⊢
        omega
    · have h0not : ¬ (start' + 1 ≤ 0 ∧ 0 < start' + 1 + len) := by omega
      have ih_res := ih (p + 1) start' len (by simp at hlen; omega)
        (fun k hk1 hk2 => by simpa using hnone (k + 1) (by omega) (by omega))
      rw [show p + 1 + start' = p + (start' + 1) by omega] at ih_res
      simp only [h0not, ↓reduceIte]
      rcases x with _ | xid <;> simp only [flatChecksum, ih_res] <;> omega

/-! ## Section 2: Disk Expansion Geometry, `GapBuckets`, `SpaceIndexValid`, & `buildSpaceIndex` -/

@[simp] theorem expandFrom_length (idx : Nat) (xs : List Item) :
    (expandFrom idx xs).length = sumLens xs := by
  induction xs generalizing idx with
  | nil => simp [expandFrom]
  | cons _ _ ih => simp [expandFrom, ih (idx + 1)]

@[simp] theorem expandDisk_length (disk : List Item) : (expandDisk disk).length = sumLens disk :=
  expandFrom_length 0 disk

theorem validDisk_sumLens_eq_last (disk : List Item) (hv : ValidDisk disk) :
    sumLens disk = (disk[disk.length - 1]'(by have := hv.length_pos; omega)).1.toNat +
      (disk[disk.length - 1]'(by have := hv.length_pos; omega)).2.toNat := by
  have hlast_lt : disk.length - 1 < disk.length := by have := hv.length_pos; omega
  have hsucc := sumLens_take_succ disk (disk.length - 1) hlast_lt
  rwa [show disk.length - 1 + 1 = disk.length by omega, List.take_length,
    ← hv.pos_toNat_eq_sumLens (disk.length - 1) hlast_lt] at hsucc

theorem expandFrom_getElem?_spec (idx : Nat) (xs : List Item) (base : Nat)
    (hlen : ∀ t (ht : t < xs.length), 0 ≤ xs[t].2)
    (h0 : ∀ h : 0 < xs.length, xs[0].1 = (base : Int))
    (hstep : ∀ t (ht : t + 1 < xs.length), xs[t + 1].1 = xs[t].1 + xs[t].2)
    (k : Nat) (hk : k < sumLens xs) :
    ∃ (t : Nat) (ht : t < xs.length), xs[t].1.toNat ≤ base + k ∧
      base + k < xs[t].1.toNat + xs[t].2.toNat ∧
      (expandFrom idx xs)[k]? = some (if (idx + t) % 2 = 0 then some ((idx + t) / 2) else none) := by
  induction xs generalizing idx base k with
  | nil => simp at hk
  | cons x rest ih =>
    have hx_pos : x.1 = (base : Int) := h0 (Nat.zero_lt_succ _)
    have hx_len_nn : 0 ≤ x.2 := hlen 0 (Nat.zero_lt_succ _)
    have hx_pos_nat : x.1.toNat = base := by omega
    by_cases hkx : k < x.2.toNat
    · refine ⟨0, Nat.zero_lt_succ _, by simp [hx_pos_nat], by simp [hx_pos_nat]; omega, ?_⟩
      simp only [expandFrom, Nat.add_zero]; rw [List.getElem?_append_left (by simp [hkx])]
      simp [List.getElem?_eq_getElem (by simp [hkx] : k < (List.replicate x.2.toNat _).length)]
    · have hkrest : k - x.2.toNat < sumLens rest := by simp only [sumLens_cons] at hk; omega
      have hrest0 : ∀ h : 0 < rest.length, rest[0].1 = ((base + x.2.toNat : Nat) : Int) := fun h => by
        have hs := hstep 0 (Nat.succ_lt_succ h)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hs; rw [hs, hx_pos]; omega
      rcases ih (idx + 1) (base + x.2.toNat) (fun t ht => hlen (t + 1) (Nat.succ_lt_succ ht))
          hrest0 (fun t ht => hstep (t + 1) (Nat.succ_lt_succ ht)) (k - x.2.toNat) hkrest with
        ⟨t', ht', hlo, hhi, hget⟩
      refine ⟨t' + 1, Nat.succ_lt_succ ht', by simp only [List.getElem_cons_succ]; omega,
        by simp only [List.getElem_cons_succ]; omega, ?_⟩
      simp only [expandFrom]; rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        hget, show idx + 1 + t' = idx + (t' + 1) by omega]

theorem expandDisk_getElem?_spec (disk : List Item) (hv : ValidDisk disk) (k : Nat)
    (hk : k < sumLens disk) : ∃ (t : Nat) (ht : t < disk.length),
      disk[t].1.toNat ≤ k ∧ k < disk[t].1.toNat + disk[t].2.toNat ∧
      (expandDisk disk)[k]? = some (if t % 2 = 0 then some (t / 2) else none) := by
  rcases expandFrom_getElem?_spec 0 disk 0 hv.2.1
      (fun h => by simpa using hv.2.2.2.1 h) hv.2.2.2.2 k hk with ⟨t, ht, hlo, hhi, hspec⟩
  exact ⟨t, ht, by simpa using hlo, by simpa using hhi, by simpa [expandDisk] using hspec⟩

theorem validDisk_span_unique (disk : List Item) (hv : ValidDisk disk)
    (t₁ t₂ k : Nat) (ht₁ : t₁ < disk.length) (ht₂ : t₂ < disk.length)
    (h1a : disk[t₁].1.toNat ≤ k) (h1b : k < disk[t₁].1.toNat + disk[t₁].2.toNat)
    (h2a : disk[t₂].1.toNat ≤ k) (h2b : k < disk[t₂].1.toNat + disk[t₂].2.toNat) : t₁ = t₂ := by
  by_cases hne : t₁ = t₂
  · exact hne
  · exfalso
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have htake : sumLens (disk.take (t₁ + 1)) ≤ sumLens (disk.take t₂) := by
        rw [show disk.take (t₁ + 1) = (disk.take t₂).take (t₁ + 1) by
          rw [List.take_take, Nat.min_eq_left hlt]]; exact sumLens_take_le _ _
      rw [sumLens_take_succ disk t₁ ht₁, ← hv.pos_toNat_eq_sumLens t₁ ht₁,
        ← hv.pos_toNat_eq_sumLens t₂ ht₂] at htake; omega
    · have htake : sumLens (disk.take (t₂ + 1)) ≤ sumLens (disk.take t₁) := by
        rw [show disk.take (t₂ + 1) = (disk.take t₁).take (t₂ + 1) by
          rw [List.take_take, Nat.min_eq_left hgt]]; exact sumLens_take_le _ _
      rw [sumLens_take_succ disk t₂ ht₂, ← hv.pos_toNat_eq_sumLens t₂ ht₂,
        ← hv.pos_toNat_eq_sumLens t₁ ht₁] at htake; omega

def unprocessedChecksum (disk : List Item) (j : Nat) : Nat :=
  if j > 0 then
    let f := disk.getD j defaultItem
    rangeChecksum f.1.toNat f.2.toNat (j / 2) + unprocessedChecksum disk (j - 2)
  else 0
termination_by j

@[simp] theorem unprocessedChecksum_zero (disk : List Item) : unprocessedChecksum disk 0 = 0 := by
  rw [unprocessedChecksum]; simp

theorem flatChecksum_append (xs ys : List (Option Nat)) (p : Nat) :
    flatChecksum p (xs ++ ys) = flatChecksum p xs + flatChecksum (p + xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [flatChecksum]
  | cons a xs ih =>
    rcases a with _ | aid <;>
      simp only [List.cons_append, flatChecksum, List.length_cons, ih (p + 1)] <;>
      rw [show p + 1 + xs.length = p + (xs.length + 1) by omega] <;> omega

theorem flatChecksum_replicate_none (k p : Nat) (xs : List (Option Nat)) :
    flatChecksum p (List.replicate k none ++ xs) = flatChecksum (p + k) xs := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, flatChecksum, ih (p + 1)]
    rw [show p + 1 + k = p + (k + 1) by omega]

theorem flatChecksum_expandFrom_eq (disk : List Item) (hv : ValidDisk disk) (j : Nat)
    (hj : j < disk.length) (hjeven : j % 2 = 0) :
    flatChecksum 0 (expandFrom 0 (disk.take (j + 1))) = unprocessedChecksum disk j := by
  induction hn : j using Nat.strongRecOn generalizing j with
  | _ n ih =>
    subst hn
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : disk.take 1 = [disk[0]] := by rcases disk with _ | ⟨_, _⟩ <;> simp at hj ⊢
      rw [h0, expandFrom, expandFrom]
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, unprocessedChecksum_zero]
      rw [flatChecksum_replicate_some]; simp [flatChecksum]
    · have hj2 : 2 ≤ j := by omega
      have hj1_lt : j - 1 < disk.length := by omega
      have htake1 : disk.take (j + 1) = disk.take j ++ [disk[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
      have htake0 : disk.take j = disk.take (j - 1) ++ [disk[j - 1]] := by
        conv => lhs; rw [show j = (j - 1) + 1 by omega]
        rw [List.take_add_one, List.getElem?_eq_getElem hj1_lt, Option.toList_some]
      have h_ih := ih (j - 2) (by omega) (j - 2) (by omega) (by omega) rfl
      rw [← show j - 1 = (j - 2) + 1 by omega] at h_ih
      have hpos_j1 : flatChecksum (sumLens (disk.take (j - 1)))
          (List.replicate disk[j - 1].2.toNat none ++
            List.replicate disk[j].2.toNat (some (j / 2))) =
          rangeChecksum disk[j].1.toNat disk[j].2.toNat (j / 2) := by
        rw [flatChecksum_replicate_none]
        have h2 := sumLens_take_succ disk (j - 1) hj1_lt
        rw [show j - 1 + 1 = j by omega] at h2
        rw [← h2, ← hv.pos_toNat_eq_sumLens j hj]
        simpa [flatChecksum] using
          flatChecksum_replicate_some disk[j].1.toNat disk[j].2.toNat (j / 2) []
      rw [htake1, htake0, List.append_assoc, expandFrom_append,
        List.length_take_of_le (by omega), flatChecksum_append, expandFrom_length, Nat.zero_add]
      have hexp2 : expandFrom (0 + (j - 1)) ([disk[j - 1]] ++ [disk[j]]) =
          List.replicate disk[j - 1].2.toNat none ++
            List.replicate disk[j].2.toNat (some (j / 2)) := by
        simp only [List.singleton_append, expandFrom, Nat.zero_add,
          show ¬ ((j - 1) % 2 = 0) by omega, show j - 1 + 1 = j by omega,
          hjeven, ↓reduceIte, List.append_nil]
      rw [hexp2, hpos_j1, h_ih]
      conv => rhs; rw [unprocessedChecksum]
      have hget : disk.getD j defaultItem = disk[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simp only [show j > 0 by omega, ↓reduceIte, hget]; omega

theorem flatChecksum_expandDisk_eq_unprocessedChecksum (disk : List Item) (hv : ValidDisk disk) :
    flatChecksum 0 (expandDisk disk) = unprocessedChecksum disk (disk.length - 1) := by
  have hne := hv.length_pos
  have h := flatChecksum_expandFrom_eq disk hv (disk.length - 1) (by omega) hv.last_idx_even_nat
  rwa [show disk.length - 1 + 1 = disk.length by omega, List.take_length] at h

theorem maxFileId_expandDisk (disk : List Item) (hv : ValidDisk disk) :
    maxFileId (expandDisk disk) = (disk.length - 1) / 2 := by
  have hodd := hv.length_odd
  have hne := hv.length_pos
  have hle : maxFileId (expandDisk disk) ≤ (disk.length - 1) / 2 := by
    apply maxFileId_le_of_forall; intro id hid
    rcases List.mem_iff_getElem.mp hid with ⟨k, hk, hget⟩
    rcases expandDisk_getElem?_spec disk hv k (by rwa [← expandDisk_length])
      with ⟨t, ht, _, _, hspec⟩
    rw [List.getElem?_eq_getElem hk, hget, Option.some.injEq] at hspec
    by_cases hte : t % 2 = 0
    · simp only [hte, ↓reduceIte, Option.some.injEq] at hspec; subst hspec; omega
    · simp [hte] at hspec
  by_cases h1 : disk.length = 1
  · simp only [h1, Nat.sub_self, Nat.zero_div] at hle ⊢; omega
  · have h2m_lt : 2 * ((disk.length - 1) / 2) < disk.length := by omega
    have hpos_len_int := hv.file_len_pos ((disk.length - 1) / 2) h2m_lt (by omega)
    have hk_lt : disk[2 * ((disk.length - 1) / 2)].1.toNat < sumLens disk := by
      have htake := sumLens_take_le disk (2 * ((disk.length - 1) / 2) + 1)
      rw [sumLens_take_succ disk _ h2m_lt, ← hv.pos_toNat_eq_sumLens _ h2m_lt] at htake; omega
    rcases expandDisk_getElem?_spec disk hv
        disk[2 * ((disk.length - 1) / 2)].1.toNat hk_lt with ⟨t, ht, hta, htb, hspec⟩
    have hteq := validDisk_span_unique disk hv t (2 * ((disk.length - 1) / 2))
      disk[2 * ((disk.length - 1) / 2)].1.toNat ht h2m_lt hta htb (Nat.le_refl _) (by omega)
    subst hteq
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 2 > 0)] at hspec
    have hk_len : disk[2 * ((disk.length - 1) / 2)].1.toNat < (expandDisk disk).length := by
      rwa [expandDisk_length]
    rw [List.getElem?_eq_getElem hk_len, Option.some.injEq] at hspec
    exact Nat.le_antisymm hle (le_maxFileId_of_mem _ _ (hspec ▸ List.getElem_mem hk_len))

/-! ### `GapBuckets`, `SpaceIndexValid`, `insertAscNat`, and `buildSpaceIndex` -/

/-- Abstract representation of the 10 gap-position buckets (each sorted ascending). -/
abbrev GapBuckets : Type := List (List Nat)

/-- `buckets` faithfully indexes the initial positive-length free gaps of `disk`. -/
def SpaceIndexValid (disk : List Item) (buckets : GapBuckets) : Prop :=
  buckets.length = 10 ∧ buckets[0]?.getD [] = [] ∧
  (∀ b, b < 10 → List.Pairwise (· < ·) (buckets[b]?.getD [])) ∧
  (∀ b, 1 ≤ b → b < 10 → ∀ p : Nat,
    p ∈ buckets[b]?.getD [] ↔
      ∃ (m : Nat) (hm : 2 * m + 1 < disk.length),
        disk[2 * m + 1].1.toNat = p ∧ disk[2 * m + 1].2.toNat = b)

/-- Pure ascending insertion into `List Nat`. -/
def insertAscNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y < x then y :: insertAscNat x ys else x :: y :: ys

theorem insertAscNat_mem_iff (x p : Nat) (ys : List Nat) :
    p ∈ insertAscNat x ys ↔ p = x ∨ p ∈ ys := by
  induction ys with
  | nil => simp [insertAscNat]
  | cons y ys ih =>
    simp only [insertAscNat]
    by_cases hlt : y < x
    · simp only [hlt, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
        fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩
    · simp [hlt, List.mem_cons]

theorem insertAscNat_pairwise_le (x : Nat) (ys : List Nat)
    (hpw : List.Pairwise (· ≤ ·) ys) : List.Pairwise (· ≤ ·) (insertAscNat x ys) := by
  induction ys with
  | nil => simp [insertAscNat]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hpw; simp only [insertAscNat]
    by_cases hlt : y < x
    · simp only [hlt, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun z hz => ((insertAscNat_mem_iff x z ys).mp hz).elim (by omega) (hpw.1 z), ih hpw.2⟩
    · simp only [hlt, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun z hz => (List.mem_cons.mp hz).elim (by omega) (fun hm => by have := hpw.1 z hm; omega), hpw⟩

theorem insertAscNat_pairwise_lt (x : Nat) (ys : List Nat)
    (hpw : ys.Pairwise (· < ·)) (hfresh : x ∉ ys) : (insertAscNat x ys).Pairwise (· < ·) := by
  induction ys with
  | nil => simp [insertAscNat]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hpw
    have hxy_ne : x ≠ y := fun h => hfresh (by simp [h])
    simp only [insertAscNat]
    by_cases hlt : y < x
    · simp only [hlt, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun z hz => ((insertAscNat_mem_iff x z ys).mp hz).elim (fun h => h ▸ hlt) (hpw.1 z),
        ih hpw.2 (fun h => hfresh (List.mem_cons_of_mem y h))⟩
    · simp only [hlt, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun z hz => (List.mem_cons.mp hz).elim (by omega) (fun hm => by have := hpw.1 z hm; omega), hpw⟩

def buildSpaceIndexStep (disk : List Item) (idx : Nat) (buckets : GapBuckets) : GapBuckets :=
  let item := disk.getD idx defaultItem
  let b := item.2.toNat
  if idx % 2 = 1 ∧ 0 < b ∧ b < 10 then
    buckets.set b (insertAscNat item.1.toNat (buckets.getD b []))
  else buckets

def buildSpaceIndexPrefix (disk : List Item) : Nat → GapBuckets
  | 0 => List.replicate 10 []
  | n + 1 => buildSpaceIndexStep disk n (buildSpaceIndexPrefix disk n)

/-- Canonical initial `GapBuckets` built from `disk`. -/
def buildSpaceIndex (disk : List Item) : GapBuckets :=
  buildSpaceIndexPrefix disk disk.length

theorem buildSpaceIndexPrefix_inv (disk : List Item) (hv : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10) :
    ∀ (n : Nat) (hn : n ≤ disk.length),
      let buckets := buildSpaceIndexPrefix disk n
      buckets.length = 10 ∧ buckets[0]?.getD [] = [] ∧
      (∀ b, b < 10 → List.Pairwise (· < ·) (buckets[b]?.getD [])) ∧
      (∀ b, 1 ≤ b → b < 10 → ∀ p : Nat,
        p ∈ buckets[b]?.getD [] ↔
          ∃ (m : Nat) (hm : 2 * m + 1 < n),
            (disk[2 * m + 1]'(Nat.lt_of_lt_of_le hm hn)).1.toNat = p ∧
            (disk[2 * m + 1]'(Nat.lt_of_lt_of_le hm hn)).2.toNat = b) := by
  intro n; induction n with
  | zero =>
    intro _
    have hget : ∀ b (hb : b < 10), (List.replicate 10 ([] : List Nat))[b]?.getD [] = [] := by
      intro b hb; rw [List.getElem?_eq_getElem (by simp; exact hb), List.getElem_replicate]; rfl
    refine ⟨by simp [buildSpaceIndexPrefix], by simp [buildSpaceIndexPrefix],
      fun b hb => ?_, fun b _ hb p => ?_⟩
    · dsimp only [buildSpaceIndexPrefix]; rw [hget b hb]; exact List.Pairwise.nil
    · dsimp only [buildSpaceIndexPrefix]; rw [hget b hb]; simp
  | succ n ih =>
    intro hn
    have hn_lt : n < disk.length := by omega
    have ih_n := ih (Nat.le_of_lt hn_lt)
    dsimp only at ih_n ⊢
    rcases ih_n with ⟨hlen_bk, hbk0, hpw, hmem⟩
    let bk := buildSpaceIndexPrefix disk n
    change bk.length = 10 at hlen_bk
    change bk[0]?.getD [] = [] at hbk0
    change ∀ b, b < 10 → List.Pairwise (· < ·) (bk[b]?.getD []) at hpw
    change ∀ b, 1 ≤ b → b < 10 → ∀ p : Nat, p ∈ bk[b]?.getD [] ↔
      ∃ (m : Nat) (hm : 2 * m + 1 < n),
        (disk[2 * m + 1]'(Nat.lt_of_lt_of_le hm (Nat.le_of_lt hn_lt))).1.toNat = p ∧
        (disk[2 * m + 1]'(Nat.lt_of_lt_of_le hm (Nat.le_of_lt hn_lt))).2.toNat = b at hmem
    have hget_n : disk.getD n defaultItem = disk[n] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn_lt]
    have hnn_n := hv.len_nonneg n hn_lt
    have hlt10_n := hlen10 n hn_lt
    have hstep_n : buildSpaceIndexPrefix disk (n + 1) = buildSpaceIndexStep disk n bk := rfl
    rw [hstep_n]; dsimp only [buildSpaceIndexStep]; rw [hget_n]
    by_cases hcond : n % 2 = 1 ∧ 0 < disk[n].2.toNat ∧ disk[n].2.toNat < 10
    · simp only [hcond, and_self, ↓reduceIte]
      let b₀ := disk[n].2.toNat; let p₀ := disk[n].1.toNat
      have hb₀_lt : b₀ < bk.length := by rw [hlen_bk]; exact hcond.2.2
      have hbk_getD : bk.getD b₀ [] = bk[b₀]?.getD [] := List.getD_eq_getElem?_getD
      have hfresh : p₀ ∉ bk[b₀]?.getD [] := by
        intro hp
        rcases (hmem b₀ (by omega) hcond.2.2 p₀).mp hp with ⟨m, hm_lt, hm_pos, hm_len⟩
        have hm_disk : 2 * m + 1 < disk.length := by omega
        have hsum_m : p₀ + b₀ = sumLens (disk.take (2 * m + 2)) := by
          rw [← hm_pos, ← hm_len, sumLens_take_succ disk (2 * m + 1) hm_disk,
            hv.pos_toNat_eq_sumLens (2 * m + 1) hm_disk]
        have hpos_n : p₀ = sumLens (disk.take n) := hv.pos_toNat_eq_sumLens n hn_lt
        have hle_sum : sumLens (disk.take (2 * m + 2)) ≤ sumLens (disk.take n) := by
          rw [show disk.take (2 * m + 2) = (disk.take n).take (2 * m + 2) by
            rw [List.take_take, Nat.min_eq_left (by omega)]]
          exact sumLens_take_le _ _
        omega
      refine ⟨by simp [List.length_set, hlen_bk], ?_, ?_, ?_⟩
      · rw [List.getElem?_set_ne (by omega : b₀ ≠ 0)]; exact hbk0
      · intro b hb
        by_cases hbb : b = b₀
        · subst hbb
          rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hb₀_lt),
            List.getElem_set_self, Option.getD_some, hbk_getD]
          exact insertAscNat_pairwise_lt p₀ _ (hpw b₀ hcond.2.2) hfresh
        · rw [List.getElem?_set_ne (Ne.symm hbb)]; exact hpw b hb
      · intro b hb1 hb10 p
        by_cases hbb : b = b₀
        · subst hbb
          rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hb₀_lt),
            List.getElem_set_self, Option.getD_some, hbk_getD, insertAscNat_mem_iff,
            hmem b₀ hb1 hb10 p]
          refine ⟨?_, ?_⟩
          · rintro (rfl | ⟨m, hm_lt, hm_pos, hm_len⟩)
            · have heq : 2 * (n / 2) + 1 = n := by omega
              exact ⟨n / 2, by omega, by simp [heq], by simp [heq, b₀]⟩
            · exact ⟨m, by omega, hm_pos, hm_len⟩
          · rintro ⟨m, hm_lt, hm_pos, hm_len⟩
            by_cases hmn : 2 * m + 1 = n
            · subst hmn; exact Or.inl hm_pos.symm
            · exact Or.inr ⟨m, by omega, hm_pos, hm_len⟩
        · rw [List.getElem?_set_ne (Ne.symm hbb), hmem b hb1 hb10 p]
          refine ⟨fun ⟨m, hm_lt, hp, hl⟩ => ⟨m, by omega, hp, hl⟩,
            fun ⟨m, hm_lt, hp, hl⟩ => ⟨m, ?_, hp, hl⟩⟩
          have hmn : 2 * m + 1 ≠ n := fun heq => hbb (by rw [← hl]; simp [heq, b₀])
          omega
    · simp only [hcond, ↓reduceIte]
      refine ⟨hlen_bk, hbk0, hpw, fun b hb1 hb10 p => ?_⟩
      rw [hmem b hb1 hb10 p]
      refine ⟨fun ⟨m, hm_lt, hp, hl⟩ => ⟨m, by omega, hp, hl⟩,
        fun ⟨m, hm_lt, hp, hl⟩ => ⟨m, ?_, hp, hl⟩⟩
      have hmn : 2 * m + 1 ≠ n := fun heq => hcond
        ⟨by omega, by subst heq; omega, by omega⟩
      omega

/-- `buildSpaceIndex disk` satisfies `SpaceIndexValid` whenever `ValidDisk disk` and all
    item lengths are `< 10`. -/
theorem buildSpaceIndex_spaceIndexValid (disk : List Item)
    (hv : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10) :
    SpaceIndexValid disk (buildSpaceIndex disk) :=
  buildSpaceIndexPrefix_inv disk hv hlen10 disk.length (Nat.le_refl _)

/-! ## Section 3: Algorithmic `part2NatSpec` & Equivalence Proof (`part2NatSpec_eq_flatChecksum`) -/

/-- One bucket-inspection step of `findBestGap`: checks bucket `k` for a smaller head position. -/
def findBestGapStep (buckets : GapBuckets) (k : Nat) (acc : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  match buckets[k]? with
  | some (np :: _) =>
    match acc with
    | none => some (k, np)
    | some (_, bestPos) => if np < bestPos then some (k, np) else acc
  | _ => acc

/-- Tail-recursive scan over buckets `k ∈ [k, 10)` for the minimum gap start position. -/
def findBestGapGo (buckets : GapBuckets) (k : Nat) (acc : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  if k < 10 then findBestGapGo buckets (k + 1) (findBestGapStep buckets k acc) else acc
termination_by 10 - k

/-- Find `some (sii, bestPos)` for a file of length `len` (or `none` if all `k ∈ [len, 10)` empty). -/
def findBestGap (buckets : GapBuckets) (len : Nat) : Option (Nat × Nat) :=
  findBestGapGo buckets len none

theorem findBestGapGo_done (buckets : GapBuckets) (k : Nat) (acc : Option (Nat × Nat))
    (h : ¬ (k < 10)) : findBestGapGo buckets k acc = acc := by
  rw [findBestGapGo]; simp [h]

theorem findBestGapGo_step (buckets : GapBuckets) (k : Nat) (acc : Option (Nat × Nat))
    (h : k < 10) : findBestGapGo buckets k acc =
      findBestGapGo buckets (k + 1) (findBestGapStep buckets k acc) := by
  conv => lhs; rw [findBestGapGo]
  simp [h]

theorem findBestGapGo_spec (buckets : GapBuckets) (k : Nat) (acc : Option (Nat × Nat))
    (start : Nat) (hsk : start ≤ k) (hlen : buckets.length = 10)
    (hsorted : ∀ b, b < 10 → List.Pairwise (· ≤ ·) (buckets[b]?.getD []))
    (hacc : (acc = none ∧ ∀ b, start ≤ b → b < k → buckets[b]?.getD [] = []) ∨
      (∃ sii bestPos, acc = some (sii, bestPos) ∧ start ≤ sii ∧ sii < k ∧ sii < 10 ∧
        (∃ rest, buckets[sii]?.getD [] = bestPos :: rest) ∧
        (∀ b, start ≤ b → b < k → ∀ p ∈ buckets[b]?.getD [], bestPos ≤ p))) :
    let res := findBestGapGo buckets k acc
    (res = none ∧ ∀ b, start ≤ b → b < 10 → buckets[b]?.getD [] = []) ∨
    (∃ sii bestPos, res = some (sii, bestPos) ∧ start ≤ sii ∧ sii < 10 ∧
      (∃ rest, buckets[sii]?.getD [] = bestPos :: rest) ∧
      (∀ b, start ≤ b → b < 10 → ∀ p ∈ buckets[b]?.getD [], bestPos ≤ p)) := by
  induction hd : 10 - k generalizing k acc with
  | zero =>
    have hk : ¬ (k < 10) := by omega
    dsimp only; rw [findBestGapGo_done buckets k acc hk]
    rcases hacc with ⟨hnone, hempty⟩ | ⟨sii, bestPos, hsome, hs, _, hs10, hhead, hmin⟩
    · exact Or.inl ⟨hnone, fun b hsb _ => hempty b hsb (by omega)⟩
    · exact Or.inr ⟨sii, bestPos, hsome, hs, hs10, hhead, fun b hsb _ p hp => hmin b hsb (by omega) p hp⟩
  | succ d ih =>
    have hk : k < 10 := by omega
    have hk_get : buckets[k]? = some (buckets[k]?.getD []) := by
      rw [List.getElem?_eq_getElem (by omega)]; simp
    dsimp only; rw [findBestGapGo_step buckets k acc hk]
    apply ih (k + 1) (findBestGapStep buckets k acc) (by omega) ?_ (by omega)
    cases hbk : buckets[k]?.getD [] with
    | nil =>
      have hstep_eq : findBestGapStep buckets k acc = acc := by
        dsimp only [findBestGapStep]; rw [hk_get, hbk]
      rw [hstep_eq]
      rcases hacc with ⟨hnone, hempty⟩ | ⟨sii, bestPos, hsome, hs, _, hs10, hhead, hmin⟩
      · refine Or.inl ⟨hnone, fun b hsb hbk1 => ?_⟩
        by_cases hbk_eq : b = k
        · subst hbk_eq; exact hbk
        · exact hempty b hsb (by omega)
      · refine Or.inr ⟨sii, bestPos, hsome, hs, by omega, hs10, hhead, fun b hsb _ p hp => ?_⟩
        by_cases hbk_eq : b = k
        · subst hbk_eq; rw [hbk] at hp; simp at hp
        · exact hmin b hsb (by omega) p hp
    | cons np rest =>
      have hnp_min : ∀ p ∈ buckets[k]?.getD [], np ≤ p := by
        intro p hp; have hpw := hsorted k hk
        rw [hbk, List.pairwise_cons] at hpw; rw [hbk, List.mem_cons] at hp
        exact hp.elim (fun h => h ▸ Nat.le_refl _) (fun hmem => hpw.1 p hmem)
      rcases hacc with ⟨hnone, hempty⟩ | ⟨sii, bestPos, hsome, hs, _, hs10, hhead, hmin⟩
      · have hstep_eq : findBestGapStep buckets k acc = some (k, np) := by
          dsimp only [findBestGapStep]; rw [hk_get, hbk, hnone]
        rw [hstep_eq]
        refine Or.inr ⟨k, np, rfl, hsk, Nat.lt_succ_self k, hk, ⟨rest, hbk⟩, fun b hsb _ p hp => ?_⟩
        by_cases hbk_eq : b = k
        · subst hbk_eq; exact hnp_min p hp
        · rw [hempty b hsb (by omega)] at hp; simp at hp
      · by_cases hlt : np < bestPos
        · rw [show findBestGapStep buckets k acc = some (k, np) by
            dsimp only [findBestGapStep]; rw [hk_get, hbk, hsome]; simp [hlt]]
          exact Or.inr ⟨k, np, rfl, hsk, Nat.lt_succ_self k, hk, ⟨rest, hbk⟩, fun b hsb _ p hp =>
            if hbk_eq : b = k then hnp_min p (hbk_eq ▸ hp) else by have := hmin b hsb (by omega) p hp; omega⟩
        · rw [show findBestGapStep buckets k acc = some (sii, bestPos) by
            dsimp only [findBestGapStep]; rw [hk_get, hbk, hsome]; simp [hlt]]
          exact Or.inr ⟨sii, bestPos, rfl, hs, by omega, hs10, hhead, fun b hsb _ p hp =>
            if hbk_eq : b = k then by have := hnp_min p (hbk_eq ▸ hp); omega else hmin b hsb (by omega) p hp⟩

theorem findBestGap_spec (buckets : GapBuckets) (len : Nat) (hlen : buckets.length = 10)
    (hsorted : ∀ b, b < 10 → List.Pairwise (· ≤ ·) (buckets[b]?.getD [])) :
    let res := findBestGap buckets len
    (res = none ∧ ∀ b, len ≤ b → b < 10 → buckets[b]?.getD [] = []) ∨
    (∃ sii bestPos, res = some (sii, bestPos) ∧ len ≤ sii ∧ sii < 10 ∧
      (∃ rest, buckets[sii]?.getD [] = bestPos :: rest) ∧
      (∀ b, len ≤ b → b < 10 → ∀ p ∈ buckets[b]?.getD [], bestPos ≤ p)) :=
  findBestGapGo_spec buckets len none len (Nat.le_refl len) hlen hsorted
    (Or.inl ⟨rfl, fun _ h1 h2 => absurd h1 (Nat.not_le_of_gt h2)⟩)

theorem findBestGap_some_bounds (buckets : GapBuckets) (len sii bestPos : Nat)
    (hlen : buckets.length = 10)
    (hsorted : ∀ b, b < 10 → List.Pairwise (· ≤ ·) (buckets[b]?.getD []))
    (hsome : findBestGap buckets len = some (sii, bestPos)) :
    len ≤ sii ∧ sii < 10 ∧ ∃ rest, buckets[sii]?.getD [] = bestPos :: rest := by
  rcases findBestGap_spec buckets len hlen hsorted with ⟨hnone, _⟩ | ⟨s, p, heq, hlo, hhi, hhd, _⟩
  · rw [hsome] at hnone; cases hnone
  · rw [hsome, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩; exact ⟨hlo, hhi, hhd⟩

/-- One step of `part2` whole-file compaction for file index `j`. -/
def part2Step (disk : List Item) (buckets : GapBuckets) (j : Nat) : GapBuckets × Nat :=
  let f := disk.getD j defaultItem
  let fPos := f.1.toNat
  let fLen := f.2.toNat
  let (buckets', pos) :=
    match findBestGap buckets fLen with
    | some (sii, bestPos) =>
      if bestPos < fPos then
        let b0 := buckets.set sii (buckets.getD sii []).tail
        let newLen := sii - fLen
        let b1 := if newLen > 0 then
          b0.set newLen (insertAscNat (bestPos + fLen) (b0.getD newLen [])) else b0
        (b1, bestPos)
      else (buckets, fPos)
    | none => (buckets, fPos)
  (buckets', rangeChecksum pos fLen (j / 2))

/-- Functional specification of `part2`'s loop from `j` down to `2` (step `-2`). -/
def part2LoopSpec (disk : List Item) (buckets : GapBuckets) (j : Nat) : Nat :=
  if j > 0 then
    let (buckets', add) := part2Step disk buckets j
    add + part2LoopSpec disk buckets' (j - 2)
  else 0
termination_by j

@[simp]
theorem part2LoopSpec_zero (disk : List Item) (buckets : GapBuckets) :
    part2LoopSpec disk buckets 0 = 0 := by rw [part2LoopSpec]; simp

theorem part2LoopSpec_step (disk : List Item) (buckets : GapBuckets) (j : Nat) (hj : j > 0) :
    part2LoopSpec disk buckets j =
      (part2Step disk buckets j).2 + part2LoopSpec disk (part2Step disk buckets j).1 (j - 2) := by
  conv => lhs; rw [part2LoopSpec]
  simp [hj]

/-- Pure high-level `Nat` specification of `part2` whole-file leftmost-fit compaction. -/
def part2NatSpec (disk : List Item) (buckets : GapBuckets) : Nat :=
  part2LoopSpec disk buckets (disk.length - 1)

/-! ### `Part2FlatInv` & Whole-File Compaction Equivalence -/

def Part2FlatInv (disk : List Item) (j : Nat)
    (buckets : GapBuckets) (blocks : List (Option Nat)) : Prop :=
  let bound := (disk[j]?.getD defaultItem).1.toNat
  blocks.length = sumLens disk ∧
  (∀ m k, m ≤ j / 2 →
    (blocks[k]? = some (some m) ↔
      (disk.getD (2 * m) defaultItem).1.toNat ≤ k ∧
        k < (disk.getD (2 * m) defaultItem).1.toNat + (disk.getD (2 * m) defaultItem).2.toNat)) ∧
  buckets.length = 10 ∧ buckets[0]?.getD [] = [] ∧
  (∀ b, b < 10 → (buckets[b]?.getD []).Pairwise (· < ·)) ∧
  (∀ b₁ b₂ p₁ p₂, 1 ≤ b₁ → b₁ < 10 → 1 ≤ b₂ → b₂ < 10 →
    p₁ ∈ buckets[b₁]?.getD [] → p₂ ∈ buckets[b₂]?.getD [] →
    (p₁, b₁) ≠ (p₂, b₂) → p₁ + b₁ ≤ p₂ ∨ p₂ + b₂ ≤ p₁) ∧
  (∀ b p, 1 ≤ b → b < 10 → p ∈ buckets[b]?.getD [] → p < bound →
    p + b ≤ bound ∧ (∀ k, p ≤ k → k < p + b → blocks[k]? = some none) ∧
    (p + b < bound → blocks[p + b]? ≠ some none)) ∧
  (∀ k, k < bound → blocks[k]? = some none →
    ∃ b p, 1 ≤ b ∧ b < 10 ∧ p ∈ buckets[b]?.getD [] ∧ p ≤ k ∧ k < p + b) ∧
  (∀ b p, 1 ≤ b → b < 10 → p ∈ buckets[b]?.getD [] → p + b ≤ sumLens disk)

theorem part2FlatInv_init (disk : List Item) (buckets : GapBuckets) (hv : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10) (hsi : SpaceIndexValid disk buckets) :
    Part2FlatInv disk (disk.length - 1) buckets (expandDisk disk) := by
  have hodd := hv.length_odd
  have hne := hv.length_pos
  have hlast_lt : disk.length - 1 < disk.length := by omega
  have hbound_eq :
      (disk[disk.length - 1]?.getD defaultItem).1.toNat = disk[disk.length - 1].1.toNat := by
    simp [List.getElem?_eq_getElem hlast_lt]
  have hbound_le : disk[disk.length - 1].1.toNat ≤ sumLens disk := by
    have := validDisk_sumLens_eq_last disk hv; omega
  rcases hsi with ⟨hlen_bk, hbk0, hpw, hmem⟩
  refine ⟨expandDisk_length disk, ?_, hlen_bk, hbk0, hpw, ?_, ?_, ?_, ?_⟩
  · intro m k hm
    have h2m : 2 * m < disk.length := by omega
    have hget : disk.getD (2 * m) defaultItem = disk[2 * m] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2m]
    rw [hget]; refine ⟨fun hblk => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
    · have hk : k < sumLens disk := by
        by_cases hlt : k < sumLens disk
        · exact hlt
        · rw [List.getElem?_eq_none (by rw [expandDisk_length]; omega)] at hblk; simp at hblk
      rcases expandDisk_getElem?_spec disk hv k hk with ⟨t, ht, hta, htb, hspec⟩
      rw [hblk, Option.some.injEq] at hspec
      by_cases hte : t % 2 = 0
      · simp only [hte, ↓reduceIte, Option.some.injEq] at hspec
        have htm : t = 2 * m := by omega
        subst htm; exact ⟨hta, htb⟩
      · simp [hte] at hspec
    · have hk : k < sumLens disk := by
        have htake := sumLens_take_le disk (2 * m + 1)
        rw [sumLens_take_succ disk (2 * m) h2m, ← hv.pos_toNat_eq_sumLens (2 * m) h2m] at htake
        omega
      rcases expandDisk_getElem?_spec disk hv k hk with ⟨t, ht, hta, htb, hspec⟩
      have hteq := validDisk_span_unique disk hv t (2 * m) k ht h2m hta htb hlo hhi
      subst hteq; rw [hspec]; simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 2 > 0)]
  · intro b₁ b₂ p₁ p₂ hb1 hb10 hb2 hb20 hp1 hp2 hne_pair
    rcases (hmem b₁ hb1 hb10 p₁).mp hp1 with ⟨m₁, hm1_lt, hm1_pos, hm1_len⟩
    rcases (hmem b₂ hb2 hb20 p₂).mp hp2 with ⟨m₂, hm2_lt, hm2_pos, hm2_len⟩
    have hm_ne : m₁ ≠ m₂ := fun h => by
      subst h; exact hne_pair (Prod.ext (hm1_pos.symm.trans hm2_pos) (hm1_len.symm.trans hm2_len))
    rcases Nat.lt_or_gt_of_ne hm_ne with hlt | hgt
    · left
      rw [show p₁ + b₁ = sumLens (disk.take (2 * m₁ + 2)) by
          rw [← hm1_pos, ← hm1_len, sumLens_take_succ disk (2 * m₁ + 1) hm1_lt,
            hv.pos_toNat_eq_sumLens (2 * m₁ + 1) hm1_lt],
        show p₂ = sumLens (disk.take (2 * m₂ + 1)) by
          rw [← hm2_pos]; exact hv.pos_toNat_eq_sumLens (2 * m₂ + 1) hm2_lt,
        show disk.take (2 * m₁ + 2) = (disk.take (2 * m₂ + 1)).take (2 * m₁ + 2) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
      exact sumLens_take_le _ _
    · right
      rw [show p₂ + b₂ = sumLens (disk.take (2 * m₂ + 2)) by
          rw [← hm2_pos, ← hm2_len, sumLens_take_succ disk (2 * m₂ + 1) hm2_lt,
            hv.pos_toNat_eq_sumLens (2 * m₂ + 1) hm2_lt],
        show p₁ = sumLens (disk.take (2 * m₁ + 1)) by
          rw [← hm1_pos]; exact hv.pos_toNat_eq_sumLens (2 * m₁ + 1) hm1_lt,
        show disk.take (2 * m₂ + 2) = (disk.take (2 * m₁ + 1)).take (2 * m₂ + 2) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
      exact sumLens_take_le _ _
  · intro b p hb hb10 hp _
    rcases (hmem b hb hb10 p).mp hp with ⟨m, hm_lt, hm_pos, hm_len⟩
    have hm_le : 2 * m + 2 ≤ disk.length - 1 := by omega
    have hpb_eq : p + b = sumLens (disk.take (2 * m + 2)) := by
      rw [← hm_pos, ← hm_len, sumLens_take_succ disk (2 * m + 1) hm_lt,
        hv.pos_toNat_eq_sumLens (2 * m + 1) hm_lt]
    have hbd_eq := (hv.pos_toNat_eq_sumLens (disk.length - 1) hlast_lt).symm
    have hpb_le_bound : p + b ≤ disk[disk.length - 1].1.toNat := by
      rw [hpb_eq, ← hbd_eq, show disk.take (2 * m + 2) =
        (disk.take (disk.length - 1)).take (2 * m + 2) by rw [List.take_take, Nat.min_eq_left hm_le]]
      exact sumLens_take_le _ _
    rw [hbound_eq]; refine ⟨hpb_le_bound, fun k hk1 hk2 => ?_, fun hpb_lt => ?_⟩
    · rcases expandDisk_getElem?_spec disk hv k (by omega) with ⟨t, ht, hta, htb, hspec⟩
      have hteq := validDisk_span_unique disk hv t (2 * m + 1) k ht hm_lt hta htb
        (by rw [hm_pos]; exact hk1) (by rw [hm_pos, hm_len]; exact hk2)
      subst hteq; rw [hspec]; simp
    · have hm2_lt : 2 * m + 2 < disk.length - 1 := by
        by_cases hlt : 2 * m + 2 < disk.length - 1
        · exact hlt
        · rw [hpb_eq, show 2 * m + 2 = disk.length - 1 by omega, ← hbd_eq] at hpb_lt
          exact absurd hpb_lt (Nat.lt_irrefl _)
      have h2m2_lt : 2 * (m + 1) < disk.length := by omega
      have hlen_pos_int := hv.file_len_pos (m + 1) h2m2_lt (Nat.zero_lt_succ m)
      have hpos2 : disk[2 * (m + 1)].1.toNat = p + b := by
        rw [hv.pos_toNat_eq_sumLens (2 * (m + 1)) h2m2_lt, show 2 * (m + 1) = 2 * m + 2 by omega, hpb_eq]
      rcases expandDisk_getElem?_spec disk hv (p + b) (by omega) with ⟨t, ht, hta, htb, hspec⟩
      have hteq := validDisk_span_unique disk hv t (2 * (m + 1)) (p + b) ht h2m2_lt hta htb
        (by rw [hpos2]; exact Nat.le_refl _) (by rw [hpos2]; omega)
      subst hteq; rw [hspec]; simp [Nat.mul_mod_right]
  · intro k hk hblk
    rw [hbound_eq] at hk
    rcases expandDisk_getElem?_spec disk hv k (by omega) with ⟨t, ht, hta, htb, hspec⟩
    rw [hblk, Option.some.injEq] at hspec
    by_cases hte : t % 2 = 0
    · simp [hte] at hspec
    · have hte_odd : t = 2 * (t / 2) + 1 := by omega
      have hb_nn := hv.len_nonneg t ht; have hb_lt10_int := hlen10 t ht
      refine ⟨disk[t].2.toNat, disk[t].1.toNat, by omega, by omega, ?_, hta, htb⟩
      rw [hmem _ (by omega) (by omega)]
      exact ⟨t / 2, by omega, by simp only [← hte_odd], by simp only [← hte_odd]⟩
  · intro b p hb hb10 hp
    rcases (hmem b hb hb10 p).mp hp with ⟨m, hm_lt, hm_pos, hm_len⟩
    rw [show p + b = sumLens (disk.take (2 * m + 2)) by
      rw [← hm_pos, ← hm_len, sumLens_take_succ disk (2 * m + 1) hm_lt,
        hv.pos_toNat_eq_sumLens (2 * m + 1) hm_lt]]
    exact sumLens_take_le disk (2 * m + 2)

theorem findBestGap_eq_findLeftmostGap (disk : List Item) (j : Nat)
    (buckets : GapBuckets) (blocks : List (Option Nat))
    (hinv : Part2FlatInv disk j buckets blocks) (L : Nat) (hL_pos : 0 < L)
    (hb_occ : blocks[(disk[j]?.getD defaultItem).1.toNat]? ≠ some none) :
    let bound := (disk[j]?.getD defaultItem).1.toNat
    (∀ sii i, findBestGap buckets L = some (sii, i) → i < bound →
      findLeftmostGap blocks L bound = some i) ∧
    ((findBestGap buckets L = none ∨
        ∃ sii i, findBestGap buckets L = some (sii, i) ∧ ¬ (i < bound)) →
      findLeftmostGap blocks L bound = none) := by
  rcases hinv with ⟨hlen_blks, _, hlen_bk, _, hpw, _, hsound, hcompl, hbd⟩
  have hsorted : ∀ b, b < 10 → List.Pairwise (· ≤ ·) (buckets[b]?.getD []) :=
    fun b hb => (hpw b hb).imp fun h => Nat.le_of_lt h
  have hgap := findBestGap_spec buckets L hlen_bk hsorted
  dsimp only at hgap ⊢
  let bound := (disk[j]?.getD defaultItem).1.toNat
  have hmin_le : ∀ g, g < bound → isFreeSpan blocks g L = true →
      ∃ sii i, findBestGap buckets L = some (sii, i) ∧ i ≤ g := by
    intro g hg hspan; rw [isFreeSpan_iff] at hspan
    have hgL_le_bd : g + L ≤ bound := by
      by_cases hle : g + L ≤ bound
      · exact hle
      · exact False.elim (hb_occ (hspan.2 bound (Nat.le_of_lt hg) (by omega)))
    rcases hcompl g hg (hspan.2 g (Nat.le_refl _) (Nat.lt_add_of_pos_right hL_pos))
      with ⟨b, p, hb1, hb10, hp, hpg, hgp⟩
    have hpb := hsound b p hb1 hb10 hp (Nat.lt_of_le_of_lt hpg hg)
    have hgL_le : g + L ≤ p + b := by
      by_cases hle : g + L ≤ p + b
      · exact hle
      · exact False.elim (hpb.2.2 (by omega) (hspan.2 (p + b) (Nat.le_of_lt hgp) (by omega)))
    rcases hgap with ⟨_, hempty⟩ | ⟨sii, i, hsome, _, _, _, hmin⟩
    · rw [hempty b (by omega) hb10] at hp; simp at hp
    · exact ⟨sii, i, hsome, Nat.le_trans (hmin b (by omega) hb10 p hp) hpg⟩
  refine ⟨fun sii i hsome hilt => ?_, fun hno_move => ?_⟩
  · rcases hgap with ⟨hnone, _⟩ | ⟨sii', i', hsome', hsii_lo, hsii_hi, ⟨rest, hhead⟩, _⟩
    · rw [hsome] at hnone; cases hnone
    · rw [hsome, Option.some.injEq, Prod.mk.injEq] at hsome'
      rcases hsome' with ⟨rfl, rfl⟩
      have hmem_i : i ∈ buckets[sii]?.getD [] := by rw [hhead]; simp
      have hsii_pos : 1 ≤ sii := Nat.le_trans hL_pos hsii_lo
      have his := hsound sii i hsii_pos hsii_hi hmem_i hilt
      rw [findLeftmostGap_some_iff]
      refine ⟨hilt, (isFreeSpan_iff _ _ _).mpr ⟨?_, fun k hk1 hk2 =>
        his.2.1 k hk1 (Nat.lt_of_lt_of_le hk2 (Nat.add_le_add_left hsii_lo i))⟩, fun g' hg' => ?_⟩
      · rw [hlen_blks]
        exact Nat.le_trans (Nat.add_le_add_left hsii_lo i) (hbd sii i hsii_pos hsii_hi hmem_i)
      · cases hfg : isFreeSpan blocks g' L with
        | false => rfl
        | true =>
          rcases hmin_le g' (Nat.lt_trans hg' hilt) hfg with ⟨_, i'', hsome'', hle⟩
          rw [hsome, Option.some.injEq, Prod.mk.injEq] at hsome''
          rcases hsome'' with ⟨_, rfl⟩; exact absurd hle (Nat.not_le_of_gt hg')
  · rw [findLeftmostGap_none_iff]; intro g hg
    cases hfg : isFreeSpan blocks g L with
    | false => rfl
    | true =>
      rcases hmin_le g hg hfg with ⟨sii, i, hsome, hle⟩
      rcases hno_move with hnone | ⟨sii', i', hsome', hnlt⟩
      · rw [hsome] at hnone; cases hnone
      · rw [hsome, Option.some.injEq, Prod.mk.injEq] at hsome'
        rcases hsome' with ⟨_, rfl⟩; exact absurd (Nat.lt_of_le_of_lt hle hg) hnlt

private theorem part2FlatInv_step_move (disk : List Item) (j : Nat)
    (buckets : GapBuckets) (blocks : List (Option Nat))
    (hv : ValidDisk disk) (hj : j < disk.length) (hinv : Part2FlatInv disk j buckets blocks)
    (hj2 : 2 ≤ j) (_hj2_lt : j - 2 < disk.length)
    (hf_getD : disk.getD j defaultItem = disk[j]) (hf_getD_opt : disk[j]?.getD defaultItem = disk[j])
    (hspan_j : ∀ k, blocks[k]? = some (some (j / 2)) ↔
      disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat)
    (hj_blks_le : disk[j].1.toNat + disk[j].2.toNat ≤ blocks.length)
    (hidx : blocks.idxOf? (some (j / 2)) = some disk[j].1.toNat)
    (hcnt : blocks.count (some (j / 2)) = disk[j].2.toNat)
    (hbound'_le : disk[j - 2].1.toNat ≤ disk[j].1.toNat)
    (hbound'_getD : (disk[j - 2]?.getD defaultItem).1.toNat = disk[j - 2].1.toNat)
    (hbound'_occupied : ∀ k, k = disk[j - 2].1.toNat → disk[j - 2].1.toNat > 0 →
      blocks[k]? ≠ some none)
    (sii bestPos : Nat) (hgap_some : findBestGap buckets disk[j].2.toNat = some (sii, bestPos))
    (hleft_some : findLeftmostGap blocks disk[j].2.toNat disk[j].1.toNat = some bestPos)
    (hsii_lo : disk[j].2.toNat ≤ sii) (hsii_hi : sii < 10) (hf_len_pos : 0 < disk[j].2.toNat)
    (rest : List Nat) (hhead : buckets[sii]?.getD [] = bestPos :: rest)
    (hmove_lt : bestPos < disk[j].1.toNat) :
    let buckets' := (part2Step disk buckets j).1
    let blocks' := moveFileWhole blocks (j / 2)
    Part2FlatInv disk (j - 2) buckets' blocks' ∧
    flatChecksum 0 blocks' +
      rangeChecksum (disk.getD j defaultItem).1.toNat (disk.getD j defaultItem).2.toNat (j / 2) =
      flatChecksum 0 blocks + (part2Step disk buckets j).2 := by
  rcases hinv with ⟨hlen_blks, hfiles, hlen_bk, hbk0, hpw, hdisj, hsound, hcompl, hbd⟩
  have hblocks'_eq : moveFileWhole blocks (j / 2) =
      writeRun (writeRun blocks disk[j].1.toNat disk[j].2.toNat none)
        bestPos disk[j].2.toNat (some (j / 2)) := by
    rw [moveFileWhole, hidx, hcnt]; dsimp only; rw [hleft_some]
  have hsii_ne0 : 1 ≤ sii := by omega
  have hres_mem : bestPos ∈ buckets[sii]?.getD [] := by rw [hhead]; exact List.mem_cons_self
  have his_sound := hsound sii bestPos hsii_ne0 hsii_hi hres_mem (by rw [hf_getD_opt]; exact hmove_lt)
  have his_bd := hbd sii bestPos hsii_ne0 hsii_hi hres_mem
  have hi_le_bound : bestPos + sii ≤ disk[j].1.toNat := by rw [← hf_getD_opt]; exact his_sound.1
  have hi_len_le : bestPos + disk[j].2.toNat ≤ bestPos + sii := by omega
  let b0 := buckets.set sii (buckets.getD sii []).tail
  have hb0_get : ∀ b, b < 10 → b0[b]?.getD [] = if b = sii then rest else buckets[b]?.getD [] := by
    intro b _; simp only [b0, List.getD_eq_getElem?_getD]
    by_cases hbeq : b = sii
    · subst hbeq
      rw [List.getElem?_eq_getElem (by rw [List.length_set, hlen_bk]; exact hsii_hi),
        List.getElem_set_self, hhead]; simp
    · rw [List.getElem?_set_ne (Ne.symm hbeq)]; simp [hbeq]
  have hpw_b0 : ∀ b, b < 10 → (b0[b]?.getD []).Pairwise (· < ·) := by
    intro b hb; rw [hb0_get b hb]
    by_cases heq : b = sii
    · subst heq; simp only [↓reduceIte]; have := hpw b hb; rw [hhead, List.pairwise_cons] at this; exact this.2
    · simp [heq, hpw b hb]
  let newLen := sii - disk[j].2.toNat
  let b1 := if newLen > 0 then
    b0.set newLen (insertAscNat (bestPos + disk[j].2.toNat) (b0.getD newLen [])) else b0
  have hb1_len : b1.length = 10 := by dsimp only [b1]; split <;> simp [b0, List.length_set, hlen_bk]
  have hb1_get : ∀ b p, b < 10 →
      (p ∈ b1[b]?.getD [] ↔
        (p ∈ buckets[b]?.getD [] ∧ (p, b) ≠ (bestPos, sii)) ∨
        (newLen > 0 ∧ b = newLen ∧ p = bestPos + disk[j].2.toNat)) := by
    intro b p hb
    have hb0_mem : p ∈ b0[b]?.getD [] ↔ p ∈ buckets[b]?.getD [] ∧ (p, b) ≠ (bestPos, sii) := by
      rw [hb0_get b hb]
      by_cases hbeq : b = sii
      · subst b; simp only [↓reduceIte, ne_eq, Prod.mk.injEq, and_true]; rw [hhead, List.mem_cons]
        have hfresh : bestPos ∉ rest := fun hm => by
          have hpw_r := hpw sii hsii_hi; rw [hhead, List.pairwise_cons] at hpw_r
          exact Nat.lt_irrefl _ (hpw_r.1 bestPos hm)
        exact ⟨fun hm => ⟨Or.inr hm, fun heq => by subst heq; exact hfresh hm⟩,
          fun | ⟨.inl rfl, hne⟩ => absurd rfl hne | ⟨.inr hm, _⟩ => hm⟩
      · simp [hbeq]
    dsimp only [b1]; split
    · next hnl =>
      by_cases hbnl : b = newLen
      · subst b
        have hnl_lt : newLen < b0.length := by simp [b0, hlen_bk]; omega
        rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hnl_lt),
          List.getElem_set_self, Option.getD_some, insertAscNat_mem_iff,
          List.getD_eq_getElem?_getD, hb0_mem]
        exact ⟨fun | .inl rfl => Or.inr ⟨hnl, rfl, rfl⟩ | .inr h => Or.inl h,
          fun | .inl h => Or.inr h | .inr ⟨_, _, rfl⟩ => Or.inl rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm hbnl), hb0_mem]
        exact ⟨Or.inl, fun | .inl h => h | .inr ⟨_, heq, _⟩ => absurd heq hbnl⟩
    · next hnl =>
      rw [hb0_mem]
      exact ⟨Or.inl, fun | .inl h => h | .inr ⟨hp, _, _⟩ => absurd hp hnl⟩
  have hstep_eq_p : part2Step disk buckets j = (b1, rangeChecksum bestPos disk[j].2.toNat (j / 2)) := by
    rw [part2Step, hf_getD]; dsimp only; rw [hgap_some]; simp only [hmove_lt, ↓reduceIte]; rfl
  have hdisj_b1 : ∀ b₁ b₂ p₁ p₂, 1 ≤ b₁ → b₁ < 10 → 1 ≤ b₂ → b₂ < 10 →
      p₁ ∈ b1[b₁]?.getD [] → p₂ ∈ b1[b₂]?.getD [] →
      (p₁, b₁) ≠ (p₂, b₂) → p₁ + b₁ ≤ p₂ ∨ p₂ + b₂ ≤ p₁ := by
    intro b₁ b₂ p₁ p₂ hb1 hb10 hb2 hb20 hp1 hp2 hne_pair
    rw [hb1_get b₁ p₁ hb10] at hp1; rw [hb1_get b₂ p₂ hb20] at hp2
    rcases hp1 with ⟨hp1, hne1⟩ | ⟨_, rfl, rfl⟩
    · rcases hp2 with ⟨hp2, hne2⟩ | ⟨_, rfl, rfl⟩
      · exact hdisj b₁ b₂ p₁ p₂ hb1 hb10 hb2 hb20 hp1 hp2 hne_pair
      · have := hdisj b₁ sii p₁ bestPos hb1 hb10 hsii_ne0 hsii_hi hp1 hres_mem hne1; omega
    · rcases hp2 with ⟨hp2, hne2⟩ | ⟨_, hb2_eq, hp2_eq⟩
      · have := hdisj sii b₂ bestPos p₂ hsii_ne0 hsii_hi hb2 hb20 hres_mem hp2 (Ne.symm hne2); omega
      · exact False.elim (hne_pair (Prod.ext hp2_eq.symm hb2_eq.symm))
  have hblocks'_len : (moveFileWhole blocks (j / 2)).length = sumLens disk := by
    rw [hblocks'_eq, writeRun_length, writeRun_length, hlen_blks]
  have hblocks'_get : ∀ k, (moveFileWhole blocks (j / 2))[k]? =
      if bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat then
        if k < blocks.length then some (some (j / 2)) else none
      else if disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat then
        if k < blocks.length then some none else none
      else blocks[k]? := by
    intro k; rw [hblocks'_eq]
    by_cases hk : k < blocks.length
    · by_cases hin1 : bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat
      · rw [writeRun_getElem?_in _ _ _ _ k (by simpa using hk) hin1.1 hin1.2]; simp [hin1, hk]
      · rw [writeRun_getElem?_out _ _ _ _ k hin1]
        by_cases hin2 : disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat
        · rw [writeRun_getElem?_in _ _ _ _ k hk hin2.1 hin2.2]; simp [hin1, hin2, hk]
        · rw [writeRun_getElem?_out _ _ _ _ k hin2]; simp only [hin1, hin2, ↓reduceIte]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      by_cases h1 : bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat
      · exact absurd (by rw [hlen_blks]; omega : k < blocks.length) hk
      · by_cases h2 : disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat
        · exact absurd (by rw [hlen_blks]; omega : k < blocks.length) hk
        · simp only [h1, h2, ↓reduceIte]
  dsimp only; rw [hstep_eq_p]
  refine ⟨⟨hblocks'_len, ?_, hb1_len, ?_, ?_, hdisj_b1, ?_, ?_, ?_⟩, ?_⟩
  · intro m k hm
    have h2m_lt : 2 * m < disk.length := by omega
    have hf_m := hfiles m k (by omega)
    have hdisj_mj :
        (disk.getD (2 * m) defaultItem).1.toNat + (disk.getD (2 * m) defaultItem).2.toNat ≤
          disk[j].1.toNat := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2m_lt, Option.getD_some,
        hv.pos_toNat_eq_sumLens (2 * m) h2m_lt, ← sumLens_take_succ disk (2 * m) h2m_lt,
        hv.pos_toNat_eq_sumLens j hj,
        show disk.take (2 * m + 1) = (disk.take j).take (2 * m + 1) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
      exact sumLens_take_le _ _
    rw [hblocks'_get k]
    by_cases hk : k < blocks.length
    · simp only [hk, ↓reduceIte]
      by_cases hin1 : bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat
      · simp only [hin1, and_self, ↓reduceIte]
        refine ⟨fun h => by simp only [Option.some.injEq] at h; omega, fun ⟨hlo, hhi⟩ => ?_⟩
        have hblk_none := his_sound.2.1 k hin1.1 (by omega)
        rw [hf_m.mpr ⟨hlo, hhi⟩] at hblk_none; simp at hblk_none
      · simp only [hin1, ↓reduceIte]
        by_cases hin2 : disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat
        · simp only [hin2, and_self, ↓reduceIte]; exact ⟨fun h => by simp at h, fun _ => by omega⟩
        · simp only [hin2, ↓reduceIte]; exact hf_m
    · simp only [hk, ↓reduceIte]
      by_cases hin1 : bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat
      · exact absurd (by rw [hlen_blks]; omega : k < blocks.length) hk
      · by_cases hin2 : disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat
        · exact absurd (by rw [hlen_blks]; omega : k < blocks.length) hk
        · simp only [hin1, hin2, ↓reduceIte]; exact hf_m
  · cases hb10_0 : b1[0]?.getD [] with
    | nil => rfl
    | cons p _ =>
      have hp : p ∈ b1[0]?.getD [] := by rw [hb10_0]; exact List.mem_cons_self
      rcases (hb1_get 0 p (by decide)).mp hp with ⟨hp, _⟩ | ⟨_, _, _⟩
      · rw [hbk0] at hp; simp at hp
      · omega
  · intro b hb
    by_cases hnl : newLen > 0
    · by_cases hbnl : b = newLen
      · subst hbnl
        have hnl_lt' : newLen < (b0.set newLen
            (insertAscNat (bestPos + disk[j].2.toNat) (b0.getD newLen []))).length := by
          simp [b0, hlen_bk]; omega
        have hget_b1 : b1[newLen]?.getD [] =
            insertAscNat (bestPos + disk[j].2.toNat) (b0.getD newLen []) := by
          dsimp only [b1]; simp only [hnl, ↓reduceIte]
          rw [List.getElem?_eq_getElem hnl_lt', List.getElem_set_self, Option.getD_some]
        rw [hget_b1, List.getD_eq_getElem?_getD]
        refine insertAscNat_pairwise_lt _ _ (hpw_b0 newLen hb) (fun hmem => ?_)
        rw [hb0_get newLen hb] at hmem
        have hmem_bk : bestPos + disk[j].2.toNat ∈ buckets[newLen]?.getD [] ∧
            (bestPos + disk[j].2.toNat, newLen) ≠ (bestPos, sii) := by
          by_cases heq : newLen = sii
          · simp only [heq, ↓reduceIte] at hmem
            exact ⟨by rw [heq, hhead]; exact List.mem_cons_of_mem _ hmem,
              fun h => absurd (congrArg Prod.fst h) (by omega)⟩
          · simp only [heq, ↓reduceIte] at hmem
            exact ⟨hmem, fun h => heq (congrArg Prod.snd h)⟩
        have := hdisj newLen sii (bestPos + disk[j].2.toNat) bestPos
          (by omega) hb hsii_ne0 hsii_hi hmem_bk.1 hres_mem hmem_bk.2
        omega
      · have hget_b1 : b1[b]?.getD [] = b0[b]?.getD [] := by
          dsimp only [b1]; simp only [hnl, ↓reduceIte, List.getElem?_set_ne (Ne.symm hbnl)]
        rw [hget_b1]; exact hpw_b0 b hb
    · have hget_b1 : b1[b]?.getD [] = b0[b]?.getD [] := by dsimp only [b1]; simp [hnl]
      rw [hget_b1]; exact hpw_b0 b hb
  · intro b p hb hb10 hp; rw [hbound'_getD]; intro hlt_bd
    have hle_j : disk[j - 2].1.toNat ≤ (disk[j]?.getD defaultItem).1.toNat := by
      rw [hf_getD_opt]; exact hbound'_le
    rcases (hb1_get b p hb10).mp hp with ⟨hp_old, hne_old⟩ | ⟨hnl, rfl, rfl⟩
    · have hdisj_i := hdisj b sii p bestPos hb hb10 hsii_ne0 hsii_hi hp_old hres_mem hne_old
      have hold := hsound b p hb hb10 hp_old (Nat.lt_of_lt_of_le hlt_bd hle_j)
      have hpb_le_bd' : p + b ≤ disk[j - 2].1.toNat := by
        by_cases hle' : p + b ≤ disk[j - 2].1.toNat
        · exact hle'
        · exact False.elim (hbound'_occupied disk[j - 2].1.toNat rfl (by omega)
            (hold.2.1 disk[j - 2].1.toNat (Nat.le_of_lt hlt_bd) (by omega)))
      refine ⟨hpb_le_bd', fun k hk1 hk2 => ?_, fun hpb_lt => ?_⟩
      · rw [hblocks'_get k]
        simp only [show ¬ (bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat) by omega, ↓reduceIte,
          show ¬ (disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat) by omega]
        exact hold.2.1 k hk1 hk2
      · rw [hblocks'_get (p + b)]
        by_cases hin1 : bestPos ≤ p + b ∧ p + b < bestPos + disk[j].2.toNat
        · simp only [hin1, and_self, ↓reduceIte]; split <;> simp
        · simp only [hin1, ↓reduceIte, show ¬ (disk[j].1.toNat ≤ p + b ∧
            p + b < disk[j].1.toNat + disk[j].2.toNat) by omega]
          exact hold.2.2 (Nat.lt_of_lt_of_le hpb_lt hle_j)
    · have heq_sum : (bestPos + disk[j].2.toNat) + newLen = bestPos + sii := by omega
      have hpb_le_bd' : (bestPos + disk[j].2.toNat) + newLen ≤ disk[j - 2].1.toNat := by
        rw [heq_sum]
        by_cases hle' : bestPos + sii ≤ disk[j - 2].1.toNat
        · exact hle'
        · exact False.elim (hbound'_occupied disk[j - 2].1.toNat rfl (by omega)
            (his_sound.2.1 disk[j - 2].1.toNat (by omega) (by omega)))
      refine ⟨hpb_le_bd', fun k hk1 hk2 => ?_, fun hpb_lt => ?_⟩
      · rw [hblocks'_get k]
        simp only [show ¬ (bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat) by omega, ↓reduceIte,
          show ¬ (disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat) by omega]
        exact his_sound.2.1 k (by omega) (by omega)
      · rw [heq_sum] at hpb_lt ⊢; rw [hblocks'_get (bestPos + sii)]
        simp only [show ¬ (bestPos ≤ bestPos + sii ∧ bestPos + sii < bestPos + disk[j].2.toNat) by omega,
          ↓reduceIte, show ¬ (disk[j].1.toNat ≤ bestPos + sii ∧
            bestPos + sii < disk[j].1.toNat + disk[j].2.toNat) by omega]
        exact his_sound.2.2 (Nat.lt_of_lt_of_le hpb_lt hle_j)
  · intro k hk hblk
    rw [hbound'_getD] at hk; rw [hblocks'_get k] at hblk
    have hnot1 : ¬ (bestPos ≤ k ∧ k < bestPos + disk[j].2.toNat) := fun hin1 => by
      simp only [hin1, and_self, ↓reduceIte] at hblk
      by_cases hkbl : k < blocks.length <;> simp [hkbl] at hblk
    simp only [hnot1, ↓reduceIte,
      show ¬ (disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat) by omega] at hblk
    have hle_j : disk[j - 2].1.toNat ≤ (disk[j]?.getD defaultItem).1.toNat := by
      rw [hf_getD_opt]; exact hbound'_le
    rcases hcompl k (Nat.lt_of_lt_of_le hk hle_j) hblk with ⟨b, p, hb1, hb10, hp, hpk, hkp⟩
    by_cases hpair_eq : (p, b) = (bestPos, sii)
    · rcases Prod.mk.inj hpair_eq with ⟨hp_eq, hb_eq⟩
      rw [hp_eq] at hpk hkp; rw [hb_eq] at hkp
      refine ⟨newLen, bestPos + disk[j].2.toNat, by omega, by omega, ?_, by omega, by omega⟩
      rw [hb1_get newLen (bestPos + disk[j].2.toNat) (by omega)]
      exact Or.inr ⟨by omega, rfl, rfl⟩
    · refine ⟨b, p, hb1, hb10, ?_, hpk, hkp⟩
      rw [hb1_get b p hb10]; exact Or.inl ⟨hp, hpair_eq⟩
  · intro b p hb hb10 hp
    rcases (hb1_get b p hb10).mp hp with ⟨hp, _⟩ | ⟨_, rfl, rfl⟩
    · exact hbd b p hb hb10 hp
    · rw [show (bestPos + disk[j].2.toNat) + newLen = bestPos + sii by omega]; exact his_bd
  · rw [hblocks'_eq, hf_getD]
    have hnone_on_res : ∀ k, bestPos ≤ k → k < bestPos + disk[j].2.toNat →
        (writeRun blocks disk[j].1.toNat disk[j].2.toNat none)[k]? = some none := fun k hk1 hk2 => by
      rw [writeRun_getElem?_out _ _ _ _ k (by omega)]
      exact his_sound.2.1 k hk1 (Nat.lt_of_lt_of_le hk2 hi_len_le)
    have hlen_res : bestPos + disk[j].2.toNat ≤
        (writeRun blocks disk[j].1.toNat disk[j].2.toNat none).length := by
      rw [writeRun_length, hlen_blks]; exact Nat.le_trans hi_len_le his_bd
    rw [flatChecksum_writeRun_fill _ 0 bestPos disk[j].2.toNat (j / 2) hlen_res hnone_on_res]
    have h_erase := flatChecksum_writeRun_erase blocks 0 disk[j].1.toNat disk[j].2.toNat (j / 2)
      hj_blks_le (fun k hk1 hk2 => (hspan_j k).mpr ⟨hk1, hk2⟩)
    simp only [Nat.zero_add] at h_erase ⊢; omega

theorem part2FlatInv_step (disk : List Item) (j : Nat)
    (buckets : GapBuckets) (blocks : List (Option Nat))
    (hv : ValidDisk disk) (hj : j < disk.length) (hjeven : j % 2 = 0) (hj_pos : j > 0)
    (hinv : Part2FlatInv disk j buckets blocks) :
    let buckets' := (part2Step disk buckets j).1
    let blocks' := moveFileWhole blocks (j / 2)
    Part2FlatInv disk (j - 2) buckets' blocks' ∧
    flatChecksum 0 blocks' +
      rangeChecksum (disk.getD j defaultItem).1.toNat (disk.getD j defaultItem).2.toNat (j / 2) =
      flatChecksum 0 blocks + (part2Step disk buckets j).2 := by
  have hinv_copy := hinv
  rcases hinv with ⟨hlen_blks, hfiles, hlen_bk, hbk0, hpw, hdisj, hsound, hcompl, hbd⟩
  have hj2 : 2 ≤ j := by omega
  have hj2_lt : j - 2 < disk.length := by omega
  have hm_eq : 2 * (j / 2) = j := by omega
  have hf_getD : disk.getD j defaultItem = disk[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hf_getD_opt : disk[j]?.getD defaultItem = disk[j] := by simp [List.getElem?_eq_getElem hj]
  have hf_len_pos_int : 0 < disk[j].2 := by
    simpa [hm_eq] using hv.file_len_pos (j / 2) (by omega) (by omega)
  have hf_len_pos : 0 < disk[j].2.toNat := by omega
  have hspan_j : ∀ k, blocks[k]? = some (some (j / 2)) ↔
      disk[j].1.toNat ≤ k ∧ k < disk[j].1.toNat + disk[j].2.toNat := fun k => by
    have h := hfiles (j / 2) k (Nat.le_refl _); rwa [hm_eq, hf_getD] at h
  have hj_blks_le : disk[j].1.toNat + disk[j].2.toNat ≤ blocks.length := by
    rw [hlen_blks]
    have := sumLens_take_le disk (j + 1)
    rwa [sumLens_take_succ disk j hj, ← hv.pos_toNat_eq_sumLens j hj] at this
  have hidx := idxOf?_eq_some_of_span blocks (some (j / 2)) disk[j].1.toNat disk[j].2.toNat
    hf_len_pos hj_blks_le hspan_j
  have hcnt := count_eq_of_span blocks (some (j / 2)) disk[j].1.toNat disk[j].2.toNat
    hj_blks_le hspan_j
  have hb_occ : blocks[(disk[j]?.getD defaultItem).1.toNat]? ≠ some none := by
    rw [hf_getD_opt, (hspan_j disk[j].1.toNat).mpr ⟨Nat.le_refl _, Nat.lt_add_of_pos_right hf_len_pos⟩]
    simp
  have hgap_equiv :=
    findBestGap_eq_findLeftmostGap disk j buckets blocks hinv_copy disk[j].2.toNat hf_len_pos hb_occ
  dsimp only at hgap_equiv; rw [hf_getD_opt] at hgap_equiv
  have hbound'_le : disk[j - 2].1.toNat ≤ disk[j].1.toNat := by
    rw [hv.pos_toNat_eq_sumLens (j - 2) hj2_lt, hv.pos_toNat_eq_sumLens j hj,
      show disk.take (j - 2) = (disk.take j).take (j - 2) by
        rw [List.take_take, Nat.min_eq_left (by omega)]]
    exact sumLens_take_le _ _
  have hbound'_getD : (disk[j - 2]?.getD defaultItem).1.toNat = disk[j - 2].1.toNat := by
    simp [List.getElem?_eq_getElem hj2_lt]
  have hbound'_occupied : ∀ k, k = disk[j - 2].1.toNat → disk[j - 2].1.toNat > 0 →
      blocks[k]? ≠ some none := by
    intro k hkeq hkpos; subst hkeq
    have hm' : (j - 2) / 2 > 0 := by
      by_cases hgt : (j - 2) / 2 > 0
      · exact hgt
      · have hj2_0 : j - 2 = 0 := by omega
        have h0p := hv.2.2.2.1 (by omega)
        have : disk[j - 2].1.toNat = 0 := by simp [hj2_0, h0p]
        omega
    have h2m' : 2 * ((j - 2) / 2) = j - 2 := by omega
    have hlen'_int : 0 < disk[j - 2].2 := by
      simpa [h2m'] using hv.file_len_pos ((j - 2) / 2) (by omega) hm'
    have hblk := (hfiles ((j - 2) / 2) disk[j - 2].1.toNat (by omega)).mpr (by
      simp only [h2m', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2_lt, Option.getD_some]
      exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by omega)⟩)
    rw [hblk]; simp
  have hsorted_bk : ∀ b, b < 10 → List.Pairwise (· ≤ ·) (buckets[b]?.getD []) :=
    fun b hb => (hpw b hb).imp fun h => Nat.le_of_lt h
  by_cases hmove : ∃ sii bestPos,
      findBestGap buckets disk[j].2.toNat = some (sii, bestPos) ∧ bestPos < disk[j].1.toNat
  · rcases hmove with ⟨sii, bestPos, hfg, hmove_lt⟩
    rcases findBestGap_some_bounds buckets disk[j].2.toNat sii bestPos hlen_bk hsorted_bk hfg
      with ⟨hsii_lo, hsii_hi, rest, hhead⟩
    exact part2FlatInv_step_move disk j buckets blocks hv hj hinv_copy
      hj2 hj2_lt hf_getD hf_getD_opt hspan_j hj_blks_le hidx hcnt
      hbound'_le hbound'_getD hbound'_occupied sii bestPos hfg
      (hgap_equiv.1 sii bestPos hfg hmove_lt) hsii_lo hsii_hi hf_len_pos rest hhead hmove_lt
  · have hno_move : findBestGap buckets disk[j].2.toNat = none ∨
        ∃ sii bestPos, findBestGap buckets disk[j].2.toNat = some (sii, bestPos) ∧
          ¬ (bestPos < disk[j].1.toNat) := by
      cases hfg : findBestGap buckets disk[j].2.toNat with
      | none => exact Or.inl rfl
      | some pair => exact Or.inr ⟨pair.1, pair.2, rfl, fun hlt => hmove ⟨pair.1, pair.2, hfg, hlt⟩⟩
    have hblocks'_eq : moveFileWhole blocks (j / 2) = blocks := by
      rw [moveFileWhole, hidx, hcnt]; dsimp only; rw [hgap_equiv.2 hno_move]
    have hstep_eq_p : part2Step disk buckets j =
        (buckets, rangeChecksum disk[j].1.toNat disk[j].2.toNat (j / 2)) := by
      rw [part2Step, hf_getD]; dsimp only
      rcases hno_move with hnone | ⟨sii, bestPos, hfg, hnlt⟩
      · rw [hnone]
      · rw [hfg]; simp [hnlt]
    dsimp only; rw [hstep_eq_p, hblocks'_eq, hf_getD]
    have hle_j : disk[j - 2].1.toNat ≤ (disk[j]?.getD defaultItem).1.toNat := by
      rw [hf_getD_opt]; exact hbound'_le
    refine ⟨⟨hlen_blks, fun m k hm => hfiles m k (by omega), hlen_bk, hbk0, hpw, hdisj, ?_, ?_, hbd⟩,
      rfl⟩
    · intro b p hb hb10 hp; rw [hbound'_getD]; intro hlt_bd
      have hold := hsound b p hb hb10 hp (Nat.lt_of_lt_of_le hlt_bd hle_j)
      have hpb_le_bd' : p + b ≤ disk[j - 2].1.toNat := by
        by_cases hle' : p + b ≤ disk[j - 2].1.toNat
        · exact hle'
        · exact False.elim (hbound'_occupied disk[j - 2].1.toNat rfl (by omega)
            (hold.2.1 disk[j - 2].1.toNat (Nat.le_of_lt hlt_bd) (by omega)))
      exact ⟨hpb_le_bd', hold.2.1, fun hpb_lt => hold.2.2 (Nat.lt_of_lt_of_le hpb_lt hle_j)⟩
    · intro k hk hblk; rw [hbound'_getD] at hk; exact hcompl k (Nat.lt_of_lt_of_le hk hle_j) hblk

theorem compactWholeFilesFrom_eq_part2LoopSpec (disk : List Item) (j : Nat)
    (buckets : GapBuckets) (blocks : List (Option Nat))
    (hv : ValidDisk disk) (hj : j < disk.length) (hjeven : j % 2 = 0)
    (hinv : Part2FlatInv disk j buckets blocks) :
    flatChecksum 0 (compactWholeFilesFrom blocks (j / 2)) + unprocessedChecksum disk j =
      flatChecksum 0 blocks + part2LoopSpec disk buckets j := by
  induction hn : j using Nat.strongRecOn generalizing j buckets blocks with
  | _ n ih =>
    subst hn
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.zero_div, compactWholeFilesFrom, unprocessedChecksum_zero,
        part2LoopSpec_zero, Nat.add_zero]
      have hmove0 : moveFileWhole blocks 0 = blocks := by
        by_cases hlen0 : (disk.getD 0 defaultItem).2.toNat = 0
        · have hnone : blocks.idxOf? (some 0) = none :=
            idxOf?_eq_none_of_empty blocks (some 0) fun k hk => by
              have h0 := (hinv.2.1 0 k (Nat.zero_le _)).mp hk; simp only [Nat.mul_zero] at h0; omega
          rw [moveFileWhole, hnone]
        · have hpos_le :
              (disk.getD 0 defaultItem).1.toNat + (disk.getD 0 defaultItem).2.toNat ≤ blocks.length := by
            rw [hinv.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            have h1 := sumLens_take_le disk 1
            rw [sumLens_take_succ disk 0 hj, ← hv.pos_toNat_eq_sumLens 0 hj] at h1; simpa using h1
          have hidx0 := idxOf?_eq_some_of_span blocks (some 0)
            (disk.getD 0 defaultItem).1.toNat (disk.getD 0 defaultItem).2.toNat
            (by omega) hpos_le (fun k => hinv.2.1 0 k (Nat.zero_le _))
          rw [show (disk.getD 0 defaultItem).1.toNat = 0 by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hv.2.2.2.1 hj]] at hidx0
          have hgap0 : findLeftmostGap blocks (blocks.count (some 0)) 0 = none := by
            rw [findLeftmostGap_none_iff]; intro _ hg; omega
          rw [moveFileWhole, hidx0]; dsimp only; rw [hgap0]
      rw [hmove0]
    · have hj_pos : j > 0 := by omega
      have hdiv_succ : j / 2 = (j - 2) / 2 + 1 := by omega
      have hstep := part2FlatInv_step disk j buckets blocks hv hj hjeven hj_pos hinv
      have h_ih := ih (j - 2) (by omega) (j - 2) (part2Step disk buckets j).1
        (moveFileWhole blocks (j / 2)) (by omega) (by omega) hstep.1 rfl
      rw [hdiv_succ, compactWholeFilesFrom, ← hdiv_succ, part2LoopSpec_step disk buckets j hj_pos]
      have h_unp : unprocessedChecksum disk j =
          rangeChecksum (disk.getD j defaultItem).1.toNat
            (disk.getD j defaultItem).2.toNat (j / 2) + unprocessedChecksum disk (j - 2) := by
        conv => lhs; rw [unprocessedChecksum]
        simp [hj_pos]
      rw [h_unp]; have hdelta := hstep.2; omega

/-- Under `ValidDisk`, bounded item lengths `< 10`, and `SpaceIndexValid`,
    the algorithmic `part2NatSpec` equals the declarative flat-block whole-file compaction checksum
    `flatChecksum 0 (compactWholeFiles (expandDisk disk))` (with NO `Usize.max` bound required). -/
theorem part2NatSpec_eq_flatChecksum
    (disk : List Item) (buckets : GapBuckets)
    (hvalid : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10)
    (hsi : SpaceIndexValid disk buckets) :
    part2NatSpec disk buckets =
      flatChecksum 0 (compactWholeFiles (expandDisk disk)) := by
  have hne : 0 < disk.length := hvalid.length_pos
  have hlast_lt : disk.length - 1 < disk.length := by omega
  have heven : (disk.length - 1) % 2 = 0 := hvalid.last_idx_even_nat
  have hinv0 := part2FlatInv_init disk buckets hvalid hlen10 hsi
  have hloop := compactWholeFilesFrom_eq_part2LoopSpec disk (disk.length - 1)
    buckets (expandDisk disk) hvalid hlast_lt heven hinv0
  have hmax := maxFileId_expandDisk disk hvalid
  have hfc := flatChecksum_expandDisk_eq_unprocessedChecksum disk hvalid
  rw [compactWholeFiles, hmax, part2NatSpec] at *
  omega

/-! ## Section 4: Descending-`Vec<Int>` Min-Priority-Queue Bridge & Turnkey `LLBC` Loop Invariants -/

/-- Abstraction relation between a descending `Vec<Int>` (`List Int`) and an ascending `List Nat` min-PQ. -/
def DescHeapRel (h : List Int) (asc : List Nat) : Prop :=
  h = (asc.reverse.map Int.ofNat) ∧ List.Pairwise (· ≤ ·) asc

/-- Abstraction relation between safe-`LLBC`'s `Vec<Vec<Int>>` (`List (List Int)`) and `GapBuckets`. -/
def DescSpaceIndexRel (llbcBuckets : List (List Int)) (buckets : GapBuckets) : Prop :=
  llbcBuckets.length = 10 ∧ buckets.length = 10 ∧
  ∀ k, k < 10 → DescHeapRel (llbcBuckets[k]?.getD []) (buckets[k]?.getD [])

theorem DescSpaceIndexRel.bucket {llbcBuckets : List (List Int)} {buckets : GapBuckets}
    (hrel : DescSpaceIndexRel llbcBuckets buckets) (k : Nat) (hk : k < 10) :
    DescHeapRel (llbcBuckets[k]'(by have := hrel.1; omega)) (buckets[k]'(by have := hrel.2.1; omega)) := by
  have h := hrel.2.2 k hk
  have hl : k < llbcBuckets.length := by have := hrel.1; omega
  have hb : k < buckets.length := by have := hrel.2.1; omega
  rwa [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hb, Option.getD_some, Option.getD_some] at h

theorem DescSpaceIndexRel.of_getElem {llbcBuckets : List (List Int)} {buckets : GapBuckets}
    (hl : llbcBuckets.length = 10) (hb : buckets.length = 10)
    (h : ∀ k (hk : k < 10), DescHeapRel (llbcBuckets[k]'(by omega)) (buckets[k]'(by omega))) :
    DescSpaceIndexRel llbcBuckets buckets := by
  refine ⟨hl, hb, fun k hk => ?_⟩
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some]
  exact h k hk

theorem descHeapRel_nil : DescHeapRel [] [] := ⟨rfl, List.Pairwise.nil⟩
theorem DescHeapRel.length_eq {h : List Int} {asc : List Nat} (hr : DescHeapRel h asc) :
    h.length = asc.length := by rw [hr.1, List.length_map, List.length_reverse]
theorem DescHeapRel.isEmpty_iff {h : List Int} {asc : List Nat} (hr : DescHeapRel h asc) :
    h.length = 0 ↔ asc = [] := by rw [hr.length_eq, List.length_eq_zero_iff]
theorem DescHeapRel.isEmpty_int_iff {h : List Int} {asc : List Nat} (hr : DescHeapRel h asc) :
    (h.length : Int) = 0 ↔ asc = [] := by
  have hlen := hr.length_eq
  cases asc with
  | nil => simp [hlen]
  | cons _ _ => simp [hlen]; omega
theorem DescHeapRel.nonempty_iff {h : List Int} {asc : List Nat} (hr : DescHeapRel h asc) :
    0 < h.length ↔ ∃ x rest, asc = x :: rest := by
  rw [hr.length_eq]; cases asc <;> simp
theorem DescHeapRel.nonempty_int_iff {h : List Int} {asc : List Nat} (hr : DescHeapRel h asc) :
    0 < (h.length : Int) ↔ ∃ x rest, asc = x :: rest := by
  have hlen := hr.length_eq; cases asc <;> simp [hlen]

/-- Peek lemma for a non-empty descending `Vec<Int>` min-heap: `h[h.length - 1] = (x : Int)` is the minimum. -/
theorem descHeapRel_peek_cons {h : List Int} {x : Nat} {rest : List Nat}
    (hr : DescHeapRel h (x :: rest)) :
    0 < h.length ∧ h[h.length - 1]'(by have := hr.length_eq; simp at this; omega) = (x : Int) ∧
    h[((h.length : Int) - 1).toNat]? = some (x : Int) ∧ (∀ y ∈ x :: rest, x ≤ y) := by
  have hdecomp : h = (rest.reverse.map Int.ofNat) ++ [Int.ofNat x] := by
    rw [hr.1, List.reverse_cons, List.map_append]; rfl
  have hlen_pos : 0 < h.length := by simp [hdecomp]
  have hsub_lt : h.length - 1 < h.length := by omega
  have hget?0 : h[h.length - 1]? = some (x : Int) := by
    rw [hdecomp, List.getElem?_append_right (by simp)]
    rw [show (rest.reverse.map Int.ofNat ++ [Int.ofNat x]).length - 1 -
      (rest.reverse.map Int.ofNat).length = 0 by simp]; rfl
  have hget : h[h.length - 1]'hsub_lt = (x : Int) := by
    rw [List.getElem?_eq_getElem hsub_lt] at hget?0; exact Option.some.inj hget?0
  have hget? : h[((h.length : Int) - 1).toNat]? = some (x : Int) := by
    rw [show ((h.length : Int) - 1).toNat = h.length - 1 by omega]; exact hget?0
  have hpw := List.pairwise_cons.mp hr.2
  exact ⟨hlen_pos, hget, hget?, fun y hy =>
    (List.mem_cons.mp hy).elim (fun h => h ▸ Nat.le_refl _) (hpw.1 y)⟩

/-- Pop (`vec_pop` / `List.dropLast`) lemma for a non-empty descending `Vec<Int>` min-heap. -/
theorem descHeapRel_pop_cons {h : List Int} {x : Nat} {rest : List Nat}
    (hr : DescHeapRel h (x :: rest)) :
    ∃ (hne : h ≠ []), h.getLast hne = (x : Int) ∧ DescHeapRel h.dropLast rest := by
  have hdecomp : h = (rest.reverse.map Int.ofNat) ++ [Int.ofNat x] := by
    rw [hr.1, List.reverse_cons, List.map_append]; rfl
  refine ⟨by simp [hdecomp], by subst hdecomp; simp, ?_, (List.pairwise_cons.mp hr.2).2⟩
  rw [hdecomp, List.dropLast_concat]

/-- Pop on bucket `sii` (`0 ≤ sii < 10`) preserves `DescSpaceIndexRel`. -/
theorem descSpaceIndexRel_pop_at {llbcBuckets : List (List Int)} {buckets : GapBuckets} {sii : Int}
    (hrel : DescSpaceIndexRel llbcBuckets buckets) (hs0 : 0 ≤ sii) (hs10 : sii < 10)
    (hne : 0 < (llbcBuckets[sii.toNat]'(by have := hrel.1; omega)).length) :
    DescSpaceIndexRel
      (llbcBuckets.set sii.toNat (llbcBuckets[sii.toNat]'(by have := hrel.1; omega)).dropLast)
      (buckets.set sii.toNat (buckets.getD sii.toNat []).tail) := by
  have hs_nat : sii.toNat < 10 := by omega
  have hr_s := hrel.bucket sii.toNat hs_nat
  rcases hrel with ⟨hlen_l, hlen_b, hbk⟩
  rcases (hr_s.nonempty_iff).mp hne with ⟨x, rest, hasc⟩
  have hr_s' : DescHeapRel (llbcBuckets[sii.toNat]'(by omega)) (x :: rest) := by rwa [← hasc]
  rcases descHeapRel_pop_cons hr_s' with ⟨_, _, hdrop⟩
  have hgetD : (buckets.getD sii.toNat []).tail = rest := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hasc]; rfl
  apply DescSpaceIndexRel.of_getElem (by simp [hlen_l]) (by simp [hlen_b])
  intro k hk
  by_cases hks : k = sii.toNat
  · subst k; simp only [List.getElem_set_self, hgetD]; exact hdrop
  · simp only [List.getElem_set_ne (Ne.symm hks)]
    exact DescSpaceIndexRel.bucket ⟨hlen_l, hlen_b, hbk⟩ k hk

/-! ### Push + Bubble-Left Swap Loop (`swapAt`, `PqPushLoopInv`) -/

/-- Sequential `vec_index_mut` write pair swapping adjacent slots `i` and `i + 1`. -/
def swapAt (h : List Int) (i : Nat) (v1 v2 : Int) : List Int := (h.set i v1).set (i + 1) v2

theorem swapAt_comm (h : List Int) (i : Nat) (v1 v2 : Int) :
    (h.set (i + 1) v2).set i v1 = swapAt h i v1 v2 := List.set_comm v2 v1 (by omega)

@[simp] theorem swapAt_length (h : List Int) (i : Nat) (v1 v2 : Int) :
    (swapAt h i v1 v2).length = h.length := by simp [swapAt]

/-- Turnkey loop invariant for `pq_push(h, x)`'s bubble-left swap loop. -/
def PqPushLoopInv (asc : List Nat) (x : Nat) (h : List Int) (idx : Int) : Prop :=
  List.Pairwise (· ≤ ·) asc ∧ 0 ≤ idx ∧ idx ≤ (asc.length : Int) ∧
  h = (asc.reverse.map Int.ofNat).take idx.toNat ++ [Int.ofNat x] ++
    (asc.reverse.map Int.ofNat).drop idx.toNat ∧
  (∀ y ∈ (asc.reverse.map Int.ofNat).drop idx.toNat, y < Int.ofNat x)

/-- Entry lemma for `PqPushLoopInv` right after `vec_push(h, x)`. -/
theorem pqPushLoopInv_init {h₀ : List Int} {asc : List Nat} (hr : DescHeapRel h₀ asc) (x : Nat) :
    PqPushLoopInv asc x (h₀ ++ [(x : Int)]) (((h₀ ++ [(x : Int)]).length : Int) - 1) := by
  have happ_len : (h₀ ++ [(x : Int)]).length = asc.length + 1 := by simp [hr.length_eq]
  have htoNat : (((h₀ ++ [(x : Int)]).length : Int) - 1).toNat = asc.length := by rw [happ_len]; omega
  have hdesc_len : (asc.reverse.map Int.ofNat).length = asc.length := by simp
  refine ⟨hr.2, by rw [happ_len]; omega, by rw [happ_len]; omega, ?_, ?_⟩
  · rw [htoNat, ← hdesc_len, List.take_length, List.drop_length, List.append_nil, ← hr.1]; rfl
  · rw [htoNat, ← hdesc_len, List.drop_length]; intro _ hm; cases hm

/-- Variant of `pqPushLoopInv_init` when `idx` is simplified to `(h₀.length : Int)`. -/
theorem pqPushLoopInv_init_len {h₀ : List Int} {asc : List Nat} (hr : DescHeapRel h₀ asc) (x : Nat) :
    PqPushLoopInv asc x (h₀ ++ [(x : Int)]) (h₀.length : Int) := by
  have h := pqPushLoopInv_init hr x
  rwa [show ((h₀ ++ [(x : Int)]).length : Int) - 1 = (h₀.length : Int) by simp] at h

/-- Bounds at `idx - 1` and `idx` whenever `0 < idx`. -/
theorem pqPushLoopInv_bounds {asc : List Nat} {x : Nat} {h : List Int} {idx : Int}
    (hinv : PqPushLoopInv asc x h idx) (hpos : 0 < idx) :
    0 ≤ idx - 1 ∧ (idx - 1).toNat < h.length ∧ idx - 1 < (h.length : Int) ∧
    0 ≤ idx ∧ idx.toNat < h.length ∧ idx < (h.length : Int) := by
  rcases hinv with ⟨_, h0, hle, hdecomp, _⟩
  have hlen : h.length = asc.length + 1 := by
    rw [hdecomp, List.length_append, List.length_append, List.length_take, List.length_drop]
    simp; omega
  exact ⟨by omega, by omega, by omega, h0, by omega, by omega⟩

private theorem pqPushLoopInv_cur_eq {asc : List Nat} {x : Nat} {h : List Int} {idx : Int}
    (hinv : PqPushLoopInv asc x h idx) {hcur_lt : idx.toNat < h.length} :
    h[idx.toNat]'hcur_lt = Int.ofNat x := by
  rcases hinv with ⟨_, h0, hle, hdecomp, _⟩
  have htl : ((asc.reverse.map Int.ofNat).take idx.toNat).length = idx.toNat :=
    List.length_take_of_le (by simp; omega)
  have hget? : h[idx.toNat]? = some (Int.ofNat x) := by
    rw [hdecomp, List.append_assoc, List.getElem?_append_right (by rw [htl]; exact Nat.le_refl _),
      htl, Nat.sub_self]; rfl
  rw [List.getElem?_eq_getElem hcur_lt] at hget?; exact Option.some.inj hget?

private theorem pqPushLoopInv_prev_eq {asc : List Nat} {x : Nat} {h : List Int} {idx : Int}
    (hinv : PqPushLoopInv asc x h idx) (hpos : 0 < idx) {hprev_lt : (idx - 1).toNat < h.length}
    (hi_lt : (idx - 1).toNat < (asc.reverse.map Int.ofNat).length) :
    h[(idx - 1).toNat]'hprev_lt = (asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt := by
  rcases hinv with ⟨_, h0, hle, hdecomp, _⟩
  have htl : ((asc.reverse.map Int.ofNat).take idx.toNat).length = idx.toNat :=
    List.length_take_of_le (by simp; omega)
  have hget? : h[(idx - 1).toNat]? = some ((asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt) := by
    rw [hdecomp, List.append_assoc, List.getElem?_append_left (by rw [htl]; omega),
      List.getElem?_eq_getElem (by rw [htl]; omega), List.getElem_take]
  rw [List.getElem?_eq_getElem hprev_lt] at hget?; exact Option.some.inj hget?

private theorem set_middle_two (pre suf : List Int) (a b v1 v2 : Int) :
    swapAt (pre ++ [a, b] ++ suf) pre.length v1 v2 = pre ++ [v1, v2] ++ suf := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    simp only [swapAt, List.cons_append, List.length_cons, List.set_cons_succ] at ih ⊢
    exact congrArg (p :: ·) ih

/-- Bubble-left swap step preserving `PqPushLoopInv`. -/
theorem pqPushLoopInv_step {asc : List Nat} {x : Nat} {h : List Int} {idx : Int}
    (hinv : PqPushLoopInv asc x h idx) (hpos : 0 < idx)
    {hprev_lt : (idx - 1).toNat < h.length} {hcur_lt : idx.toNat < h.length}
    (hlt : h[(idx - 1).toNat]'hprev_lt < h[idx.toNat]'hcur_lt) :
    PqPushLoopInv asc x
      (swapAt h (idx - 1).toNat (h[idx.toNat]'hcur_lt) (h[(idx - 1).toNat]'hprev_lt)) (idx - 1) := by
  have hi_lt : (idx - 1).toNat < (asc.reverse.map Int.ofNat).length := by
    have := hinv.2.2.1; simp; omega
  have hcur := pqPushLoopInv_cur_eq hinv (hcur_lt := hcur_lt)
  have hprev := pqPushLoopInv_prev_eq hinv hpos (hprev_lt := hprev_lt) hi_lt
  rcases hinv with ⟨hpw, h0, hle, hdecomp, hdrop_lt⟩
  have hi_succ : idx.toNat = (idx - 1).toNat + 1 := by omega
  have hprev_val : (asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt < Int.ofNat x := by
    rw [← hprev, ← hcur]; exact hlt
  have htake_split : (asc.reverse.map Int.ofNat).take ((idx - 1).toNat + 1) =
      (asc.reverse.map Int.ofNat).take (idx - 1).toNat ++
        [(asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
  have hdrop_split := List.drop_eq_getElem_cons hi_lt
  have hh_shape : h = (asc.reverse.map Int.ofNat).take (idx - 1).toNat ++
      [(asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt, Int.ofNat x] ++
      (asc.reverse.map Int.ofNat).drop ((idx - 1).toNat + 1) := by
    rw [hdecomp, hi_succ, htake_split]; simp [List.append_assoc]
  have hswap := set_middle_two ((asc.reverse.map Int.ofNat).take (idx - 1).toNat)
    ((asc.reverse.map Int.ofNat).drop ((idx - 1).toNat + 1))
    ((asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt) (Int.ofNat x) (Int.ofNat x)
    ((asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt)
  rw [List.length_take_of_le (by simp; omega)] at hswap
  refine ⟨hpw, by omega, by omega, ?_, ?_⟩
  · rw [hcur, hprev, hh_shape, hswap, hdrop_split]; simp [List.append_assoc]
  · rw [hdrop_split]; intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hprev_val
    · rw [hi_succ] at hdrop_lt; exact hdrop_lt y hmem

private theorem split_ge_lt_unique {X : Int} :
    ∀ (u₁ v₁ u₂ v₂ : List Int), u₁ ++ v₁ = u₂ ++ v₂ →
      (∀ z ∈ u₁, X ≤ z) → (∀ z ∈ v₁, z < X) → (∀ z ∈ u₂, X ≤ z) → (∀ z ∈ v₂, z < X) →
      u₁ = u₂ ∧ v₁ = v₂
  | [], v₁, [], v₂, heq, _, _, _, _ => ⟨rfl, heq⟩
  | [], v₁, b :: u₂, v₂, heq, _, hv1, hu2, _ => by
    simp only [List.nil_append, List.cons_append] at heq; subst heq
    exact absurd (hv1 b List.mem_cons_self) (Int.not_lt.mpr (hu2 b List.mem_cons_self))
  | a :: u₁, v₁, [], v₂, heq, hu1, _, _, hv2 => by
    simp only [List.cons_append, List.nil_append] at heq; subst heq
    exact absurd (hv2 a List.mem_cons_self) (Int.not_lt.mpr (hu1 a List.mem_cons_self))
  | a :: u₁, v₁, b :: u₂, v₂, heq, hu1, hv1, hu2, hv2 => by
    simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htl⟩
    have ih := split_ge_lt_unique u₁ v₁ u₂ v₂ htl
      (fun z hz => hu1 z (List.mem_cons_of_mem a hz)) hv1
      (fun z hz => hu2 z (List.mem_cons_of_mem a hz)) hv2
    exact ⟨congrArg (a :: ·) ih.1, ih.2⟩

private theorem insertAscNat_rev_map_split (x : Nat) (asc : List Nat)
    (hpw : List.Pairwise (· ≤ ·) asc) :
    ∃ u v : List Int, (insertAscNat x asc).reverse.map Int.ofNat = u ++ [Int.ofNat x] ++ v ∧
      u ++ v = asc.reverse.map Int.ofNat ∧ (∀ z ∈ u, Int.ofNat x ≤ z) ∧ (∀ z ∈ v, z < Int.ofNat x) := by
  induction asc with
  | nil => exact ⟨[], [], rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons y ys ih =>
    have hpw_cons := List.pairwise_cons.mp hpw
    simp only [insertAscNat]
    by_cases hlt : y < x
    · simp only [hlt, ↓reduceIte, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rcases ih hpw_cons.2 with ⟨u, v, hins, huv, hu_ge, hv_lt⟩
      refine ⟨u, v ++ [Int.ofNat y], by rw [hins]; simp [List.append_assoc],
        by rw [← List.append_assoc, huv], hu_ge, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hzv | hzy
      · exact hv_lt z hzv
      · simp only [List.mem_singleton] at hzy; subst z; simp only [Int.ofNat_eq_natCast]; omega
    · simp only [hlt, ↓reduceIte]
      refine ⟨(y :: ys).reverse.map Int.ofNat, [],
        by rw [List.reverse_cons, List.map_append]; simp, List.append_nil _, ?_,
        fun _ h => by simp at h⟩
      intro z hz; rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
      rw [List.mem_reverse] at hw
      rcases List.mem_cons.mp hw with rfl | hw_ys
      · simp only [Int.ofNat_eq_natCast]; omega
      · have := hpw_cons.1 w hw_ys; simp only [Int.ofNat_eq_natCast]; omega

private theorem desc_pairwise_ge_of_asc {asc : List Nat} (hpw : List.Pairwise (· ≤ ·) asc) :
    List.Pairwise (fun a b : Int => b ≤ a) (asc.reverse.map Int.ofNat) := by
  induction asc with
  | nil => simp
  | cons y ys ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    rw [List.reverse_cons, List.map_append, List.pairwise_append]
    refine ⟨ih hpw_c.2, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst b
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩; rw [List.mem_reverse] at hw
    have := hpw_c.1 w hw; simp only [Int.ofNat_eq_natCast]; omega
private theorem pairwise_ge_getElem_le (xs : List Int)
    (hpw : List.Pairwise (fun a b : Int => b ≤ a) xs) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[j]'hj ≤ xs[i]'hi := by
  induction xs with
  | nil => intro _ _ hi; cases hi
  | cons x rest ih =>
    have hpw_c := List.pairwise_cons.mp hpw; intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact Int.le_refl _
      | succ j' => exact hpw_c.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => exact ih hpw_c.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem pqPushLoopInv_exit_zero {asc : List Nat} {x : Nat} {h : List Int} {idx : Int}
    (hinv : PqPushLoopInv asc x h idx) (hzero : ¬ (0 < idx)) :
    DescHeapRel h (insertAscNat x asc) := by
  rcases hinv with ⟨hpw, h0, _, hdecomp, hdrop_lt⟩
  have hidx0 : idx.toNat = 0 := by omega
  rw [hidx0, List.take_zero, List.drop_zero] at hdecomp; rw [hidx0, List.drop_zero] at hdrop_lt
  rcases insertAscNat_rev_map_split x asc hpw with ⟨u, v, hins, huv, hu_ge, hv_lt⟩
  have huniq := split_ge_lt_unique [] (asc.reverse.map Int.ofNat) u v
    (by simpa using huv.symm) (fun _ hm => by simp at hm) hdrop_lt hu_ge hv_lt
  exact ⟨by rw [hdecomp, hins, ← huniq.1, ← huniq.2], insertAscNat_pairwise_le x asc hpw⟩
theorem pqPushLoopInv_exit_ge {asc : List Nat} {x : Nat} {h : List Int} {idx : Int}
    (hinv : PqPushLoopInv asc x h idx) (hpos : 0 < idx)
    {hprev_lt : (idx - 1).toNat < h.length} {hcur_lt : idx.toNat < h.length}
    (hge : ¬ (h[(idx - 1).toNat]'hprev_lt < h[idx.toNat]'hcur_lt)) :
    DescHeapRel h (insertAscNat x asc) := by
  have hi_lt : (idx - 1).toNat < (asc.reverse.map Int.ofNat).length := by have := hinv.2.2.1; simp; omega
  have hcur := pqPushLoopInv_cur_eq hinv (hcur_lt := hcur_lt)
  have hprev := pqPushLoopInv_prev_eq hinv hpos (hprev_lt := hprev_lt) hi_lt
  rcases hinv with ⟨hpw, h0, hle, hdecomp, hdrop_lt⟩
  have hlast_ge : Int.ofNat x ≤ (asc.reverse.map Int.ofNat)[(idx - 1).toNat]'hi_lt := by
    rw [← hcur, ← hprev]; omega
  have htake_ge : ∀ z ∈ (asc.reverse.map Int.ofNat).take idx.toNat, Int.ofNat x ≤ z := by
    intro z hz; rcases List.mem_iff_getElem.mp hz with ⟨t, ht, rfl⟩; rw [List.getElem_take]
    have ht_le : t ≤ (idx - 1).toNat := by simp only [List.length_take] at ht; omega
    exact Int.le_trans hlast_ge (pairwise_ge_getElem_le _ (desc_pairwise_ge_of_asc hpw)
      t (idx - 1).toNat (by omega) hi_lt ht_le)
  rcases insertAscNat_rev_map_split x asc hpw with ⟨u, v, hins, huv, hu_ge, hv_lt⟩
  have huniq := split_ge_lt_unique ((asc.reverse.map Int.ofNat).take idx.toNat)
    ((asc.reverse.map Int.ofNat).drop idx.toNat) u v
    (by rw [List.take_append_drop]; exact huv.symm) htake_ge hdrop_lt hu_ge hv_lt
  exact ⟨by rw [hdecomp, hins, ← huniq.1, ← huniq.2], insertAscNat_pairwise_le x asc hpw⟩
theorem pqPushLoopInv_exit {asc : List Nat} {x : Nat} {h : List Int} {idx : Int}
    (hinv : PqPushLoopInv asc x h idx)
    (hexit : ¬ (0 < idx) ∨ ∃ (hprev_lt : (idx - 1).toNat < h.length) (hcur_lt : idx.toNat < h.length),
      ¬ (h[(idx - 1).toNat]'hprev_lt < h[idx.toNat]'hcur_lt)) :
    DescHeapRel h (insertAscNat x asc) := by
  rcases hexit with hzero | ⟨hprev_lt, hcur_lt, hge⟩
  · exact pqPushLoopInv_exit_zero hinv hzero
  · exact if hpos : 0 < idx then pqPushLoopInv_exit_ge hinv hpos hge else pqPushLoopInv_exit_zero hinv hpos
theorem descSpaceIndexRel_push_at {llbcBuckets : List (List Int)} {buckets : GapBuckets}
    {b : Int} {x : Nat} {h' : List Int} (hrel : DescSpaceIndexRel llbcBuckets buckets)
    (hb0 : 0 ≤ b) (hb10 : b < 10)
    (hpush : DescHeapRel h' (insertAscNat x (buckets[b.toNat]'(by have := hrel.2.1; omega)))) :
    DescSpaceIndexRel (llbcBuckets.set b.toNat h')
      (buckets.set b.toNat (insertAscNat x (buckets.getD b.toNat []))) := by
  have hb_lt : b.toNat < buckets.length := by have := hrel.2.1; omega
  have hgetD : buckets.getD b.toNat [] = buckets[b.toNat]'hb_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt]
  apply DescSpaceIndexRel.of_getElem (by simp [hrel.1]) (by simp [hrel.2.1]); intro k hk
  by_cases hkb : k = b.toNat
  · subst k; simp only [List.getElem_set_self, hgetD]; exact hpush
  · simp only [List.getElem_set_ne (Ne.symm hkb)]; exact hrel.bucket k hk

/-! ### `InitEmptyBucketsInv` & `BuildSpaceIndexLoopInv` -/

def InitEmptyBucketsInv (llbcBuckets : List (List Int)) (b : Int) : Prop :=
  0 ≤ b ∧ b ≤ 10 ∧ llbcBuckets = List.replicate b.toNat []
theorem initEmptyBucketsInv_init : InitEmptyBucketsInv [] 0 := ⟨by omega, by omega, rfl⟩
theorem initEmptyBucketsInv_step {llbcBuckets : List (List Int)} {b : Int}
    (hinv : InitEmptyBucketsInv llbcBuckets b) (hb : b < 10) :
    InitEmptyBucketsInv (llbcBuckets ++ [[]]) (b + 1) := by
  rcases hinv with ⟨hb0, _, heq⟩; refine ⟨by omega, by omega, ?_⟩
  rw [heq, show (b + 1).toNat = b.toNat + 1 by omega, List.replicate_succ']
theorem initEmptyBucketsInv_exit {llbcBuckets : List (List Int)} {b : Int}
    (hinv : InitEmptyBucketsInv llbcBuckets b) (hexit : ¬ (b < 10)) :
    llbcBuckets = List.replicate 10 [] ∧ DescSpaceIndexRel llbcBuckets (List.replicate 10 []) := by
  rcases hinv with ⟨_, hble, heq⟩; rw [show b.toNat = 10 by omega] at heq; subst heq
  refine ⟨rfl, DescSpaceIndexRel.of_getElem (by simp) (by simp) fun k hk => ?_⟩
  simp only [List.getElem_replicate]; exact descHeapRel_nil

def BuildSpaceIndexLoopInv (disk : List Item) (llbcBuckets : List (List Int)) (idx : Int) : Prop :=
  0 ≤ idx ∧ idx ≤ (disk.length : Int) ∧
  DescSpaceIndexRel llbcBuckets (buildSpaceIndexPrefix disk idx.toNat)
theorem buildSpaceIndexLoopInv_init (disk : List Item) {llbcBuckets : List (List Int)}
    (hrel : DescSpaceIndexRel llbcBuckets (List.replicate 10 [])) :
    BuildSpaceIndexLoopInv disk llbcBuckets 0 := ⟨by omega, by omega, hrel⟩
theorem buildSpaceIndexLoopInv_bounds {disk : List Item} {llbcBuckets : List (List Int)} {idx : Int}
    (hinv : BuildSpaceIndexLoopInv disk llbcBuckets idx) (hv : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10) (hlt : idx < (disk.length : Int)) :
    0 ≤ idx ∧ idx.toNat < disk.length ∧ 0 ≤ (disk[idx.toNat]'(by have := hinv.1; omega)).1 ∧
    0 ≤ (disk[idx.toNat]'(by have := hinv.1; omega)).2 ∧
    (disk[idx.toNat]'(by have := hinv.1; omega)).2 < 10 := by
  have hi_lt : idx.toNat < disk.length := by have := hinv.1; omega
  exact ⟨hinv.1, hi_lt, hv.pos_nonneg idx.toNat hi_lt, hv.len_nonneg idx.toNat hi_lt, hlen10 idx.toNat hi_lt⟩
theorem buildSpaceIndexLoopInv_step_push {disk : List Item}
    {llbcBuckets : List (List Int)} {idx : Int} {h' : List Int}
    (hinv : BuildSpaceIndexLoopInv disk llbcBuckets idx) (hlt : idx < (disk.length : Int))
    {hi_lt : idx.toNat < disk.length} (hodd : idx % 2 = 1)
    (hlen_pos : 0 < (disk[idx.toNat]'hi_lt).2) (hlen_lt10 : (disk[idx.toNat]'hi_lt).2 < 10)
    (hpush : DescHeapRel h' (insertAscNat (disk[idx.toNat]'hi_lt).1.toNat
      ((buildSpaceIndexPrefix disk idx.toNat)[(disk[idx.toNat]'hi_lt).2.toNat]'(by
        have := hinv.2.2.2.1; omega)))) :
    BuildSpaceIndexLoopInv disk (llbcBuckets.set (disk[idx.toNat]'hi_lt).2.toNat h') (idx + 1) := by
  rcases hinv with ⟨h0, _, hrel⟩
  have hgetD : disk.getD idx.toNat defaultItem = disk[idx.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  have hcond : idx.toNat % 2 = 1 ∧ 0 < (disk[idx.toNat]'hi_lt).2.toNat ∧
      (disk[idx.toNat]'hi_lt).2.toNat < 10 := ⟨by omega, by omega, by omega⟩
  refine ⟨by omega, by omega, ?_⟩; rw [show (idx + 1).toNat = idx.toNat + 1 by omega]
  change DescSpaceIndexRel _ (buildSpaceIndexStep disk idx.toNat (buildSpaceIndexPrefix disk idx.toNat))
  dsimp only [buildSpaceIndexStep]; rw [hgetD]; simp only [hcond, and_self, ↓reduceIte]
  exact descSpaceIndexRel_push_at hrel (by omega) hlen_lt10 hpush
theorem buildSpaceIndexLoopInv_step_push_tmod {disk : List Item}
    {llbcBuckets : List (List Int)} {idx : Int} {h' : List Int}
    (hinv : BuildSpaceIndexLoopInv disk llbcBuckets idx) (hlt : idx < (disk.length : Int))
    {hi_lt : idx.toNat < disk.length} (hodd : idx.tmod 2 = 1)
    (hlen_pos : 0 < (disk[idx.toNat]'hi_lt).2) (hlen_lt10 : (disk[idx.toNat]'hi_lt).2 < 10)
    (hpush : DescHeapRel h' (insertAscNat (disk[idx.toNat]'hi_lt).1.toNat
      ((buildSpaceIndexPrefix disk idx.toNat)[(disk[idx.toNat]'hi_lt).2.toNat]'(by
        have := hinv.2.2.2.1; omega)))) :
    BuildSpaceIndexLoopInv disk (llbcBuckets.set (disk[idx.toNat]'hi_lt).2.toNat h') (idx + 1) := by
  rw [int_tmod_eq_emod_of_nonneg hinv.1 (by omega)] at hodd
  exact buildSpaceIndexLoopInv_step_push hinv hlt hodd hlen_pos hlen_lt10 hpush
theorem buildSpaceIndexLoopInv_step_skip {disk : List Item}
    {llbcBuckets : List (List Int)} {idx : Int}
    (hinv : BuildSpaceIndexLoopInv disk llbcBuckets idx) (hlt : idx < (disk.length : Int))
    {hi_lt : idx.toNat < disk.length} (hskip : ¬ (idx % 2 = 1 ∧ 0 < (disk[idx.toNat]'hi_lt).2)) :
    BuildSpaceIndexLoopInv disk llbcBuckets (idx + 1) := by
  rcases hinv with ⟨h0, _, hrel⟩
  have hgetD : disk.getD idx.toNat defaultItem = disk[idx.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  have hncond : ¬ (idx.toNat % 2 = 1 ∧ 0 < (disk[idx.toNat]'hi_lt).2.toNat ∧
      (disk[idx.toNat]'hi_lt).2.toNat < 10) := fun ⟨ho, hp, _⟩ => hskip ⟨by omega, by omega⟩
  refine ⟨by omega, by omega, ?_⟩; rw [show (idx + 1).toNat = idx.toNat + 1 by omega]
  change DescSpaceIndexRel _ (buildSpaceIndexStep disk idx.toNat (buildSpaceIndexPrefix disk idx.toNat))
  dsimp only [buildSpaceIndexStep]; rw [hgetD]; simp only [hncond, ↓reduceIte]; exact hrel
theorem buildSpaceIndexLoopInv_step_skip_tmod {disk : List Item}
    {llbcBuckets : List (List Int)} {idx : Int}
    (hinv : BuildSpaceIndexLoopInv disk llbcBuckets idx) (hlt : idx < (disk.length : Int))
    {hi_lt : idx.toNat < disk.length} (hskip : ¬ (idx.tmod 2 = 1 ∧ 0 < (disk[idx.toNat]'hi_lt).2)) :
    BuildSpaceIndexLoopInv disk llbcBuckets (idx + 1) := by
  rw [int_tmod_eq_emod_of_nonneg hinv.1 (by omega)] at hskip
  exact buildSpaceIndexLoopInv_step_skip hinv hlt hskip
theorem buildSpaceIndexLoopInv_exit {disk : List Item}
    {llbcBuckets : List (List Int)} {idx : Int}
    (hinv : BuildSpaceIndexLoopInv disk llbcBuckets idx) (hexit : ¬ (idx < (disk.length : Int))) :
    DescSpaceIndexRel llbcBuckets (buildSpaceIndex disk) := by
  rcases hinv with ⟨h0, hle, hrel⟩; rwa [show idx.toNat = disk.length by omega] at hrel

/-! ### `FindBestGapLoopInv`, `Part2ChecksumLoopInv`, & `Part2OuterLoopInv` -/

def FindBestGapRel (acc : Option (Nat × Nat)) (sii bestPos : Int) : Prop :=
  match acc with | none => sii = -1 | some (b, p) => sii = (b : Int) ∧ bestPos = (p : Int)
def FindBestGapLoopInv (buckets : GapBuckets) (fLen : Nat)
    (llbcBuckets : List (List Int)) (k sii bestPos : Int) : Prop :=
  DescSpaceIndexRel llbcBuckets buckets ∧ (fLen : Int) ≤ k ∧ k ≤ 10 ∧
  ∃ acc : Option (Nat × Nat), FindBestGapRel acc sii bestPos ∧
    findBestGapGo buckets k.toNat acc = findBestGap buckets fLen
theorem findBestGapLoopInv_init {llbcBuckets : List (List Int)} {buckets : GapBuckets}
    (hrel : DescSpaceIndexRel llbcBuckets buckets) {fLen : Int} (hf0 : 0 ≤ fLen) (hf10 : fLen ≤ 10) :
    FindBestGapLoopInv buckets fLen.toNat llbcBuckets fLen (-1) 0 :=
  ⟨hrel, by omega, hf10, none, rfl, rfl⟩
theorem findBestGapLoopInv_bounds {buckets : GapBuckets} {fLen : Nat}
    {llbcBuckets : List (List Int)} {k sii bestPos : Int}
    (hinv : FindBestGapLoopInv buckets fLen llbcBuckets k sii bestPos) (hk10 : k < 10) :
    0 ≤ k ∧ k.toNat < 10 ∧ k.toNat < llbcBuckets.length ∧ k < (llbcBuckets.length : Int) := by
  rcases hinv with ⟨⟨hlen_l, _⟩, hlo, _, _⟩; exact ⟨by omega, by omega, by omega, by omega⟩
theorem findBestGapLoopInv_step_empty {buckets : GapBuckets} {fLen : Nat}
    {llbcBuckets : List (List Int)} {k sii bestPos : Int}
    (hinv : FindBestGapLoopInv buckets fLen llbcBuckets k sii bestPos) (hk10 : k < 10)
    {hk_lt : k.toNat < llbcBuckets.length}
    (hempty : ¬ (0 < ((llbcBuckets[k.toNat]'hk_lt).length : Int))) :
    FindBestGapLoopInv buckets fLen llbcBuckets (k + 1) sii bestPos := by
  rcases hinv with ⟨hrel, hlo, _, acc, hacc_rel, hgo⟩
  have hk_nat : k.toNat < 10 := by omega
  have hk_bk_lt : k.toNat < buckets.length := by have := hrel.2.1; omega
  have hbk_nil : buckets[k.toNat]'hk_bk_lt = [] :=
    ((hrel.bucket k.toNat hk_nat).isEmpty_iff).mp (by omega)
  have hstep_eq : findBestGapStep buckets k.toNat acc = acc := by
    dsimp only [findBestGapStep]; rw [List.getElem?_eq_getElem hk_bk_lt, hbk_nil]
  refine ⟨hrel, by omega, by omega, acc, hacc_rel, ?_⟩
  rw [show (k + 1).toNat = k.toNat + 1 by omega, ← hstep_eq,
    ← findBestGapGo_step buckets k.toNat acc hk_nat, hgo]
theorem findBestGapLoopInv_step_update {buckets : GapBuckets} {fLen : Nat}
    {llbcBuckets : List (List Int)} {k sii bestPos : Int}
    (hinv : FindBestGapLoopInv buckets fLen llbcBuckets k sii bestPos) (hk10 : k < 10)
    {hk_lt : k.toNat < llbcBuckets.length}
    (hne : 0 < ((llbcBuckets[k.toNat]'hk_lt).length : Int))
    (hupd : sii = -1 ∨
      (llbcBuckets[k.toNat]'hk_lt)[(llbcBuckets[k.toNat]'hk_lt).length - 1]'(by omega) < bestPos) :
    FindBestGapLoopInv buckets fLen llbcBuckets (k + 1) k
      ((llbcBuckets[k.toNat]'hk_lt)[(llbcBuckets[k.toNat]'hk_lt).length - 1]'(by omega)) := by
  rcases hinv with ⟨hrel, hlo, _, acc, hacc_rel, hgo⟩
  have hk_nat : k.toNat < 10 := by omega
  have hk_bk_lt : k.toNat < buckets.length := by have := hrel.2.1; omega
  have hr_k := hrel.bucket k.toNat hk_nat
  rcases (hr_k.nonempty_int_iff).mp hne with ⟨np₀, rest, hbk_cons⟩
  have hr_k' : DescHeapRel (llbcBuckets[k.toNat]'hk_lt) (np₀ :: rest) := by rwa [hbk_cons] at hr_k
  rw [(descHeapRel_peek_cons hr_k').2.1] at hupd ⊢
  have hstep_eq : findBestGapStep buckets k.toNat acc = some (k.toNat, np₀) := by
    dsimp only [findBestGapStep]; rw [List.getElem?_eq_getElem hk_bk_lt, hbk_cons]
    cases acc with
    | none => rfl
    | some bp =>
      rcases bp with ⟨b, p⟩; rcases hacc_rel with ⟨hsii_eq, hbp_eq⟩; simp [show np₀ < p by omega]
  refine ⟨hrel, by omega, by omega, some (k.toNat, np₀), ⟨by omega, rfl⟩, ?_⟩
  rw [show (k + 1).toNat = k.toNat + 1 by omega, ← hstep_eq,
    ← findBestGapGo_step buckets k.toNat acc hk_nat, hgo]
theorem findBestGapLoopInv_step_keep {buckets : GapBuckets} {fLen : Nat}
    {llbcBuckets : List (List Int)} {k sii bestPos : Int}
    (hinv : FindBestGapLoopInv buckets fLen llbcBuckets k sii bestPos) (hk10 : k < 10)
    {hk_lt : k.toNat < llbcBuckets.length}
    (hne : 0 < ((llbcBuckets[k.toNat]'hk_lt).length : Int))
    (hkeep : sii ≠ -1 ∧
      ¬ ((llbcBuckets[k.toNat]'hk_lt)[(llbcBuckets[k.toNat]'hk_lt).length - 1]'(by omega) < bestPos)) :
    FindBestGapLoopInv buckets fLen llbcBuckets (k + 1) sii bestPos := by
  rcases hinv with ⟨hrel, hlo, _, acc, hacc_rel, hgo⟩
  have hk_nat : k.toNat < 10 := by omega
  have hk_bk_lt : k.toNat < buckets.length := by have := hrel.2.1; omega
  have hr_k := hrel.bucket k.toNat hk_nat
  rcases (hr_k.nonempty_int_iff).mp hne with ⟨np₀, rest, hbk_cons⟩
  have hr_k' : DescHeapRel (llbcBuckets[k.toNat]'hk_lt) (np₀ :: rest) := by rwa [hbk_cons] at hr_k
  rw [(descHeapRel_peek_cons hr_k').2.1] at hkeep
  have hstep_eq : findBestGapStep buckets k.toNat acc = acc := by
    dsimp only [findBestGapStep]; rw [List.getElem?_eq_getElem hk_bk_lt, hbk_cons]
    cases acc with
    | none => exact absurd hacc_rel hkeep.1
    | some bp =>
      rcases bp with ⟨b, p⟩; rcases hacc_rel with ⟨_, hbp_eq⟩; simp [show ¬ (np₀ < p) by omega]
  refine ⟨hrel, by omega, by omega, acc, hacc_rel, ?_⟩
  rw [show (k + 1).toNat = k.toNat + 1 by omega, ← hstep_eq,
    ← findBestGapGo_step buckets k.toNat acc hk_nat, hgo]
theorem findBestGapLoopInv_exit {buckets : GapBuckets} {fLen : Nat}
    {llbcBuckets : List (List Int)} {k sii bestPos : Int}
    (hinv : FindBestGapLoopInv buckets fLen llbcBuckets k sii bestPos) (hexit : ¬ (k < 10)) :
    FindBestGapRel (findBestGap buckets fLen) sii bestPos := by
  rcases hinv with ⟨_, _, hkle, acc, hacc_rel, hgo⟩
  rw [findBestGapGo_done buckets k.toNat acc (by omega)] at hgo; rwa [← hgo]

def Part2ChecksumLoopInv (pos j fLen c result₀ result : Int) : Prop :=
  0 ≤ pos ∧ 0 ≤ j ∧ j % 2 = 0 ∧ 0 ≤ fLen ∧ 0 ≤ c ∧ c ≤ fLen ∧
  result = result₀ + (rangeChecksum pos.toNat c.toNat (j.toNat / 2) : Int)
theorem part2ChecksumLoopInv_init {pos j fLen result₀ : Int}
    (hpos : 0 ≤ pos) (hj0 : 0 ≤ j) (hjeven : j % 2 = 0) (hflen : 0 ≤ fLen) :
    Part2ChecksumLoopInv pos j fLen 0 result₀ result₀ :=
  ⟨hpos, hj0, hjeven, hflen, by omega, hflen, by simp [rangeChecksum_zero]⟩
theorem part2ChecksumLoopInv_step {pos j fLen c result₀ result : Int}
    (hinv : Part2ChecksumLoopInv pos j fLen c result₀ result) (hlt : c < fLen) :
    Part2ChecksumLoopInv pos j fLen (c + 1) result₀ (result + ((pos + c) * j) / 2) := by
  rcases hinv with ⟨hpos, hj0, hjeven, hflen, hc0, _, hres⟩
  refine ⟨hpos, hj0, hjeven, hflen, by omega, by omega, ?_⟩
  rw [show (c + 1).toNat = c.toNat + 1 by omega, rangeChecksum_add, mul_even_ediv_two (pos + c) j hjeven]
  simp only [rangeChecksum, Nat.add_zero]
  rw [Int.natCast_add, Int.natCast_mul,
    show ((pos.toNat + c.toNat : Nat) : Int) = pos + c by omega,
    show ((j.toNat / 2 : Nat) : Int) = j / 2 by omega, hres]; omega
theorem part2ChecksumLoopInv_step_tdiv {pos j fLen c result₀ result : Int}
    (hinv : Part2ChecksumLoopInv pos j fLen c result₀ result) (hlt : c < fLen) :
    Part2ChecksumLoopInv pos j fLen (c + 1) result₀ (result + ((pos + c) * j).tdiv 2) := by
  have hnn : 0 ≤ (pos + c) * j :=
    Int.mul_nonneg (by have := hinv.1; have := hinv.2.2.2.2.1; omega) hinv.2.1
  rw [int_tdiv_eq_ediv_of_nonneg hnn (by omega)]; exact part2ChecksumLoopInv_step hinv hlt
theorem part2ChecksumLoopInv_step_div_id {pos j fLen c result₀ result : Int}
    (hinv : Part2ChecksumLoopInv pos j fLen c result₀ result) (hlt : c < fLen) :
    Part2ChecksumLoopInv pos j fLen (c + 1) result₀ (result + (pos + c) * (j / 2)) := by
  rw [← mul_even_ediv_two (pos + c) j hinv.2.2.1]; exact part2ChecksumLoopInv_step hinv hlt
theorem part2ChecksumLoopInv_step_tdiv_id {pos j fLen c result₀ result : Int}
    (hinv : Part2ChecksumLoopInv pos j fLen c result₀ result) (hlt : c < fLen) :
    Part2ChecksumLoopInv pos j fLen (c + 1) result₀ (result + (pos + c) * (j.tdiv 2)) := by
  rw [int_tdiv_eq_ediv_of_nonneg hinv.2.1 (by omega)]; exact part2ChecksumLoopInv_step_div_id hinv hlt
theorem part2ChecksumLoopInv_exit {pos j fLen c result₀ result : Int}
    (hinv : Part2ChecksumLoopInv pos j fLen c result₀ result) (hexit : ¬ (c < fLen)) :
    result = result₀ + (rangeChecksum pos.toNat fLen.toNat (j.toNat / 2) : Int) := by
  rcases hinv with ⟨_, _, _, _, _, hcle, hres⟩; have hceq : c = fLen := by omega
  subst c; exact hres

def Part2OuterLoopInv (disk : List Item) (initBuckets : GapBuckets)
    (llbcBuckets : List (List Int)) (j result : Int) : Prop :=
  ValidDisk disk ∧ (∀ t (ht : t < disk.length), disk[t].2 < 10) ∧
  0 ≤ j ∧ j.toNat < disk.length ∧ j % 2 = 0 ∧
  ∃ buckets : GapBuckets, DescSpaceIndexRel llbcBuckets buckets ∧
    result + (part2LoopSpec disk buckets j.toNat : Int) = (part2NatSpec disk initBuckets : Int)
theorem part2OuterLoopInv_init {disk : List Item} {initBuckets : GapBuckets}
    {llbcBuckets : List (List Int)} (hv : ValidDisk disk)
    (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10)
    (hrel : DescSpaceIndexRel llbcBuckets initBuckets) :
    Part2OuterLoopInv disk initBuckets llbcBuckets ((disk.length : Int) - 1) 0 := by
  have hne := hv.length_pos
  refine ⟨hv, hlen10, hv.last_idx_nonneg, by omega, hv.last_idx_even_int, initBuckets, hrel, ?_⟩
  rw [show ((disk.length : Int) - 1).toNat = disk.length - 1 by omega, Int.zero_add, part2NatSpec]
theorem part2OuterLoopInv_bounds {disk : List Item} {initBuckets : GapBuckets}
    {llbcBuckets : List (List Int)} {j result : Int}
    (hinv : Part2OuterLoopInv disk initBuckets llbcBuckets j result) (hj_pos : 0 < j) :
    2 ≤ j ∧ j.toNat < disk.length ∧ j < (disk.length : Int) ∧
    0 ≤ (disk[j.toNat]'hinv.2.2.2.1).1 ∧ 0 < (disk[j.toNat]'hinv.2.2.2.1).2 ∧
    (disk[j.toNat]'hinv.2.2.2.1).2 < 10 := by
  rcases hinv with ⟨hv, hlen10, _, hj_lt, hj_even, _⟩
  have hflen : 0 < (disk[j.toNat]'hj_lt).2 := by
    have h := hv.file_len_pos (j.toNat / 2) (by omega) (by omega)
    simpa [show 2 * (j.toNat / 2) = j.toNat by omega] using h
  exact ⟨by omega, hj_lt, by omega, hv.pos_nonneg j.toNat hj_lt, hflen, hlen10 j.toNat hj_lt⟩
theorem part2Move_bounds {llbcBuckets : List (List Int)} {buckets : GapBuckets}
    {fPos fLen sii bestPos : Int} (hrel : DescSpaceIndexRel llbcBuckets buckets) (hf0 : 0 ≤ fLen)
    (hgap : FindBestGapRel (findBestGap buckets fLen.toNat) sii bestPos)
    (hsii_ne : sii ≠ -1) (_hlt_pos : bestPos < fPos) :
    ∃ (b p : Nat) (hslt : sii.toNat < llbcBuckets.length),
      findBestGap buckets fLen.toNat = some (b, p) ∧ sii = (b : Int) ∧ bestPos = (p : Int) ∧
      0 ≤ sii ∧ sii < 10 ∧ 0 < (llbcBuckets[sii.toNat]'hslt).length ∧
      0 ≤ bestPos ∧ fLen ≤ sii ∧ 0 ≤ sii - fLen ∧ sii - fLen < 10 := by
  have hsorted : ∀ b, b < 10 → List.Pairwise (· ≤ ·) (buckets[b]?.getD []) :=
    fun b hb => (hrel.2.2 b hb).2
  cases hfg : findBestGap buckets fLen.toNat with
  | none => rw [hfg] at hgap; exact absurd hgap hsii_ne
  | some bp =>
    rcases bp with ⟨b, p⟩; rw [hfg] at hgap; rcases hgap with ⟨hsii_eq, hbp_eq⟩
    rcases findBestGap_some_bounds buckets fLen.toNat b p hrel.2.1 hsorted hfg with ⟨hlo, hhi, rest, hhead⟩
    rw [List.getElem?_eq_getElem (by have := hrel.2.1; omega), Option.getD_some] at hhead
    have hne_b : 0 < (llbcBuckets[b]'(by have := hrel.1; omega)).length :=
      ((hrel.bucket b hhi).nonempty_iff).mpr ⟨p, rest, hhead⟩
    exact ⟨b, p, by have := hrel.1; omega, rfl, hsii_eq, hbp_eq, by omega, by omega,
      by simpa [show sii.toNat = b by omega] using hne_b, by omega, by omega, by omega, by omega⟩
theorem part2OuterLoopInv_step_stay {disk : List Item} {initBuckets buckets : GapBuckets}
    {llbcBuckets : List (List Int)} {j result sii bestPos : Int}
    (hv : ValidDisk disk) (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10)
    (hj_pos : 0 < j) (hj_lt : j.toNat < disk.length) (hj_even : j % 2 = 0)
    (hrel : DescSpaceIndexRel llbcBuckets buckets)
    (hsum : result + (part2LoopSpec disk buckets j.toNat : Int) = (part2NatSpec disk initBuckets : Int))
    (hgap : FindBestGapRel (findBestGap buckets (disk[j.toNat]'hj_lt).2.toNat) sii bestPos)
    (hstay : ¬ (sii ≠ -1 ∧ bestPos < (disk[j.toNat]'hj_lt).1)) :
    let f := disk[j.toNat]'hj_lt
    Part2OuterLoopInv disk initBuckets llbcBuckets (j - 2)
      (result + (rangeChecksum f.1.toNat f.2.toNat (j.toNat / 2) : Int)) := by
  have hf_pos_nn := hv.pos_nonneg j.toNat hj_lt
  have hgetD : disk.getD j.toNat defaultItem = disk[j.toNat]'hj_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  have hstep_eq : part2Step disk buckets j.toNat =
      (buckets, rangeChecksum (disk[j.toNat]'hj_lt).1.toNat (disk[j.toNat]'hj_lt).2.toNat (j.toNat / 2)) := by
    rw [part2Step, hgetD]; dsimp only
    cases hfg : findBestGap buckets (disk[j.toNat]'hj_lt).2.toNat with
    | none => rfl
    | some bp =>
      rcases bp with ⟨b, p⟩; rw [hfg] at hgap; rcases hgap with ⟨hsii_eq, hbp_eq⟩
      simp [show ¬ (p < (disk[j.toNat]'hj_lt).1.toNat) from fun hlt => hstay ⟨by omega, by omega⟩]
  refine ⟨hv, hlen10, by omega, by omega, by omega, buckets, hrel, ?_⟩
  rw [part2LoopSpec_step disk buckets j.toNat (by omega), hstep_eq] at hsum
  dsimp only at hsum ⊢; rw [show (j - 2).toNat = j.toNat - 2 by omega]; omega
theorem part2OuterLoopInv_step_move_pop_only {disk : List Item} {initBuckets buckets : GapBuckets}
    {llbcBuckets : List (List Int)} {j result sii bestPos : Int}
    (hv : ValidDisk disk) (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10)
    (hj_pos : 0 < j) (hj_lt : j.toNat < disk.length) (hj_even : j % 2 = 0)
    (hrel : DescSpaceIndexRel llbcBuckets buckets)
    (hsum : result + (part2LoopSpec disk buckets j.toNat : Int) = (part2NatSpec disk initBuckets : Int))
    (hgap : FindBestGapRel (findBestGap buckets (disk[j.toNat]'hj_lt).2.toNat) sii bestPos)
    (hsii_ne : sii ≠ -1) (hlt_pos : bestPos < (disk[j.toNat]'hj_lt).1)
    (hno_rem : ¬ (0 < sii - (disk[j.toNat]'hj_lt).2)) :
    let f := disk[j.toNat]'hj_lt
    let llbcBuckets' := llbcBuckets.set sii.toNat
      (llbcBuckets[sii.toNat]'(by
        rcases part2Move_bounds hrel (hv.len_nonneg j.toNat hj_lt) hgap hsii_ne hlt_pos
          with ⟨_, _, hslt, _⟩; exact hslt)).dropLast
    Part2OuterLoopInv disk initBuckets llbcBuckets' (j - 2)
      (result + (rangeChecksum bestPos.toNat f.2.toNat (j.toNat / 2) : Int)) := by
  have hf_pos_nn := hv.pos_nonneg j.toNat hj_lt; have hf_len_nn := hv.len_nonneg j.toNat hj_lt
  rcases part2Move_bounds hrel hf_len_nn hgap hsii_ne hlt_pos with
    ⟨b, p, _, hfg, hsii_eq, hbp_eq, hs0, hs10, hne_s, _, _, _, _⟩
  have hrel0 := descSpaceIndexRel_pop_at hrel hs0 hs10 hne_s
  have hgetD : disk.getD j.toNat defaultItem = disk[j.toNat]'hj_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  have hstep_eq : part2Step disk buckets j.toNat =
      (buckets.set b (buckets.getD b []).tail, rangeChecksum p (disk[j.toNat]'hj_lt).2.toNat (j.toNat / 2)) := by
    rw [part2Step, hgetD]; dsimp only; rw [hfg]
    simp [show p < (disk[j.toNat]'hj_lt).1.toNat by omega, show ¬ (b - (disk[j.toNat]'hj_lt).2.toNat > 0) by omega]
  refine ⟨hv, hlen10, by omega, by omega, by omega,
    buckets.set b (buckets.getD b []).tail, by simpa [show sii.toNat = b by omega] using hrel0, ?_⟩
  rw [part2LoopSpec_step disk buckets j.toNat (by omega), hstep_eq] at hsum; dsimp only at hsum ⊢
  rw [show (j - 2).toNat = j.toNat - 2 by omega, show bestPos.toNat = p by omega]; omega
theorem part2OuterLoopInv_step_move_pop_push {disk : List Item} {initBuckets buckets : GapBuckets}
    {llbcBuckets : List (List Int)} {j result sii bestPos : Int} {hNew : List Int}
    (hv : ValidDisk disk) (hlen10 : ∀ t (ht : t < disk.length), disk[t].2 < 10)
    (hj_pos : 0 < j) (hj_lt : j.toNat < disk.length) (hj_even : j % 2 = 0)
    (hrel : DescSpaceIndexRel llbcBuckets buckets)
    (hsum : result + (part2LoopSpec disk buckets j.toNat : Int) = (part2NatSpec disk initBuckets : Int))
    (hgap : FindBestGapRel (findBestGap buckets (disk[j.toNat]'hj_lt).2.toNat) sii bestPos)
    (hsii_ne : sii ≠ -1) (hlt_pos : bestPos < (disk[j.toNat]'hj_lt).1)
    (hrem : 0 < sii - (disk[j.toNat]'hj_lt).2)
    (hpush : let f := disk[j.toNat]'hj_lt
      let b0 := buckets.set sii.toNat (buckets.getD sii.toNat []).tail
      let newLen := (sii - f.2).toNat
      DescHeapRel hNew (insertAscNat (bestPos + f.2).toNat
        (b0[newLen]'(by
          rcases part2Move_bounds hrel (hv.len_nonneg j.toNat hj_lt) hgap hsii_ne hlt_pos
            with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
          have := hrel.2.1; dsimp only [f, newLen]; simp [b0]; omega)))) :
    let f := disk[j.toNat]'hj_lt
    let llbcBuckets0 := llbcBuckets.set sii.toNat
      (llbcBuckets[sii.toNat]'(by
        rcases part2Move_bounds hrel (hv.len_nonneg j.toNat hj_lt) hgap hsii_ne hlt_pos
          with ⟨_, _, hslt, _⟩; exact hslt)).dropLast
    Part2OuterLoopInv disk initBuckets (llbcBuckets0.set (sii - f.2).toNat hNew) (j - 2)
      (result + (rangeChecksum bestPos.toNat f.2.toNat (j.toNat / 2) : Int)) := by
  have hf_pos_nn := hv.pos_nonneg j.toNat hj_lt; have hf_len_nn := hv.len_nonneg j.toNat hj_lt
  rcases part2Move_bounds hrel hf_len_nn hgap hsii_ne hlt_pos with
    ⟨b, p, _, hfg, hsii_eq, hbp_eq, hs0, hs10, hne_s, _, _, hnl0, hnl10⟩
  have hrel0 := descSpaceIndexRel_pop_at hrel hs0 hs10 hne_s; dsimp only at hpush
  have hrel1 := descSpaceIndexRel_push_at hrel0 hnl0 hnl10 hpush
  have hgetD : disk.getD j.toNat defaultItem = disk[j.toNat]'hj_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  let b0 := buckets.set b (buckets.getD b []).tail; let newLen := b - (disk[j.toNat]'hj_lt).2.toNat
  let b1 := b0.set newLen (insertAscNat (p + (disk[j.toNat]'hj_lt).2.toNat) (b0.getD newLen []))
  have hstep_eq : part2Step disk buckets j.toNat =
      (b1, rangeChecksum p (disk[j.toNat]'hj_lt).2.toNat (j.toNat / 2)) := by
    rw [part2Step, hgetD]; dsimp only; rw [hfg]
    simp [show p < (disk[j.toNat]'hj_lt).1.toNat by omega,
      show b - (disk[j.toNat]'hj_lt).2.toNat > 0 by omega, b0, newLen, b1]
  refine ⟨hv, hlen10, by omega, by omega, by omega, b1, ?_, ?_⟩
  · simpa [show sii.toNat = b by omega,
      show (sii - (disk[j.toNat]'hj_lt).2).toNat = b - (disk[j.toNat]'hj_lt).2.toNat by omega,
      show (bestPos + (disk[j.toNat]'hj_lt).2).toNat = p + (disk[j.toNat]'hj_lt).2.toNat by omega,
      b0, newLen, b1] using hrel1
  · rw [part2LoopSpec_step disk buckets j.toNat (by omega), hstep_eq] at hsum; dsimp only at hsum ⊢
    rw [show (j - 2).toNat = j.toNat - 2 by omega, show bestPos.toNat = p by omega]; omega
theorem part2OuterLoopInv_exit {disk : List Item} {initBuckets : GapBuckets}
    {llbcBuckets : List (List Int)} {j result : Int}
    (hinv : Part2OuterLoopInv disk initBuckets llbcBuckets j result) (hexit : ¬ (0 < j)) :
    result = (part2NatSpec disk initBuckets : Int) := by
  rcases hinv with ⟨_, _, hj0, _, _, buckets, _, hsum⟩
  rw [show j.toNat = 0 by omega, part2LoopSpec_zero] at hsum; omega
theorem part2OuterLoopInv_exit_flatChecksum {disk : List Item} {initBuckets : GapBuckets}
    {llbcBuckets : List (List Int)} {j result : Int}
    (hinv : Part2OuterLoopInv disk initBuckets llbcBuckets j result)
    (hsi : SpaceIndexValid disk initBuckets) (hexit : ¬ (0 < j)) :
    result = (flatChecksum 0 (compactWholeFiles (expandDisk disk)) : Int) := by
  rw [part2OuterLoopInv_exit hinv hexit, part2NatSpec_eq_flatChecksum disk initBuckets hinv.1 hinv.2.1 hsi]

/-! ## Section 5: Canonical AoC 2024 Day 09 Part 2 Worked Example (`"2333133121414131402" → 2858`) -/

def checkDiskLenLt10 (disk : List Item) : Bool := disk.all fun item => decide (item.2 < 10)
theorem disk_len_lt_10_of_check (disk : List Item) (h : checkDiskLenLt10 disk = true) :
    ∀ t (ht : t < disk.length), disk[t].2 < 10 := by
  simp only [checkDiskLenLt10, List.all_eq_true, decide_eq_true_eq] at h
  exact fun t ht => h disk[t] (List.getElem_mem ht)

theorem exampleDisk2024Day09_len_lt_10 :
    ∀ t (ht : t < exampleDisk2024Day09.length), exampleDisk2024Day09[t].2 < 10 :=
  disk_len_lt_10_of_check exampleDisk2024Day09 rfl

theorem exampleDisk2024Day09_part2_flatChecksum_nat :
    flatChecksum 0 (compactWholeFiles (expandDisk exampleDisk2024Day09)) = 2858 := by
  rw [compactWholeFiles_eq_fuel]; rfl

theorem exampleDisk2024Day09_part2_flatChecksum :
    (flatChecksum 0 (compactWholeFiles (expandDisk exampleDisk2024Day09)) : Int) = 2858 := by
  rw [exampleDisk2024Day09_part2_flatChecksum_nat]; rfl

theorem exampleDisk2024Day09_part2NatSpec :
    (part2NatSpec exampleDisk2024Day09 (buildSpaceIndex exampleDisk2024Day09) : Int) = 2858 := by
  rw [part2NatSpec_eq_flatChecksum exampleDisk2024Day09 (buildSpaceIndex exampleDisk2024Day09)
    exampleDisk2024Day09_valid exampleDisk2024Day09_len_lt_10
    (buildSpaceIndex_spaceIndexValid exampleDisk2024Day09
      exampleDisk2024Day09_valid exampleDisk2024Day09_len_lt_10)]
  exact exampleDisk2024Day09_part2_flatChecksum

end LeanDev.LLBC.Aoc2024Day09
