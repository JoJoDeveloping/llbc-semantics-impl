/-
  Pure Mathematical Specification and Inward Two-Pointer Loop-Invariant Lemmas
  for Advent of Code 2024 Day 09 Part 1 (`flatChecksum 0 (compactBlocks (expandDisk disk))`).

  Mirrors the verified Aeneas specification (`Aoc2024Day09/Spec.lean` and `Proof.lean`) over
  `LLBC`'s `Int × Int` item representation (`item.1 = pos`, `item.2 = len`), providing both:
  1. The declarative block-expansion and free-space compaction model
     (`expandDisk`, `compactBlocks`, `flatChecksum`).
  2. The `Int`-indexed imperative tail specifications (`part1EvenInnerSpec`,
     `part1OddInnerSpec`, `part1LoopSpec`, `part1Spec`) and turnkey loop invariants
     (`Part1OuterInv`, `Part1EvenInnerInv`, `Part1OddInnerInv`) ready for `wp_loop_invariant`.
-/

namespace LeanDev.LLBC.Aoc2024Day09

/-! ## Section 1: `Item` & `ValidDisk` (`Int × Int` Representation) -/

/-- Disk map entry `(pos, len)` matching `LLBC.Ty.pair .int .int`, where
    `item.1` is the starting block position and `item.2` is the run length. -/
abbrev Item : Type := Int × Int

/-- Default `Item` sentinel used for out-of-bounds `List.getD` lookups in pure specs. -/
abbrev defaultItem : Item := (0, 0)

/-- Total block length of a disk item list (converting each `len : Int` via `Int.toNat`). -/
def sumLens (disk : List Item) : Nat :=
  (disk.map (fun x => x.2.toNat)).sum

@[simp]
theorem sumLens_nil : sumLens [] = 0 := rfl

@[simp]
theorem sumLens_cons (x : Item) (xs : List Item) :
    sumLens (x :: xs) = x.2.toNat + sumLens xs := by
  simp [sumLens]

theorem sumLens_append (xs ys : List Item) :
    sumLens (xs ++ ys) = sumLens xs + sumLens ys := by
  simp [sumLens, List.map_append, List.sum_append]

theorem sumLens_take_succ (disk : List Item) (i : Nat) (hi : i < disk.length) :
    sumLens (disk.take (i + 1)) = sumLens (disk.take i) + disk[i].2.toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, sumLens_append]
  simp [sumLens]

theorem sumLens_take_le (disk : List Item) (i : Nat) :
    sumLens (disk.take i) ≤ sumLens disk := by
  have h := List.take_append_drop i disk
  conv => rhs; rw [← h]
  rw [sumLens_append]
  omega

/-- Valid contiguous disk layout precondition for AoC 2024 Day 09 `part1`:
    - `disk.length` is odd (non-empty and ending at an even file index `j = disk.length - 1`),
    - every run length `disk[t].2` is non-negative (`0 ≤ disk[t].2`),
    - every file at a non-zero even index `2 * m` (`m > 0`) has strictly positive length (`0 < disk[2 * m].2`),
    - `disk[0].1 = 0` and positions advance contiguously by `disk[t + 1].1 = disk[t].1 + disk[t].2`. -/
def ValidDisk (disk : List Item) : Prop :=
  disk.length % 2 = 1 ∧
  (∀ t (ht : t < disk.length), 0 ≤ disk[t].2) ∧
  (∀ m (hm : 2 * m < disk.length), 0 < m → 0 < disk[2 * m].2) ∧
  (∀ h : 0 < disk.length, disk[0].1 = 0) ∧
  (∀ t (ht : t + 1 < disk.length), disk[t + 1].1 = disk[t].1 + disk[t].2)

theorem ValidDisk.length_odd {disk : List Item} (hv : ValidDisk disk) :
    disk.length % 2 = 1 := hv.1

theorem ValidDisk.length_pos {disk : List Item} (hv : ValidDisk disk) :
    0 < disk.length := by
  have := hv.1
  omega

theorem ValidDisk.ne_nil {disk : List Item} (hv : ValidDisk disk) :
    disk ≠ [] := by
  intro h
  have := hv.length_pos
  simp [h] at this

theorem ValidDisk.last_idx_even_nat {disk : List Item} (hv : ValidDisk disk) :
    (disk.length - 1) % 2 = 0 := by
  have := hv.1
  omega

theorem ValidDisk.last_idx_even_int {disk : List Item} (hv : ValidDisk disk) :
    ((disk.length : Int) - 1) % 2 = 0 := by
  have := hv.1
  omega

theorem ValidDisk.last_idx_nonneg {disk : List Item} (hv : ValidDisk disk) :
    0 ≤ (disk.length : Int) - 1 := by
  have := hv.length_pos
  omega

theorem ValidDisk.len_nonneg {disk : List Item} (hv : ValidDisk disk)
    (t : Nat) (ht : t < disk.length) :
    0 ≤ disk[t].2 :=
  hv.2.1 t ht

theorem ValidDisk.file_len_pos {disk : List Item} (hv : ValidDisk disk)
    (m : Nat) (hm : 2 * m < disk.length) (hm0 : 0 < m) :
    0 < disk[2 * m].2 :=
  hv.2.2.1 m hm hm0

/-- On a contiguous disk with non-negative lengths starting at `0`,
    `disk[i].1` equals `(sumLens (disk.take i) : Int)`. -/
theorem validDisk_pos_eq_sumLens (disk : List Item)
    (hlen : ∀ t (ht : t < disk.length), 0 ≤ disk[t].2)
    (h0 : ∀ h : 0 < disk.length, disk[0].1 = 0)
    (hstep : ∀ t (ht : t + 1 < disk.length), disk[t + 1].1 = disk[t].1 + disk[t].2)
    (i : Nat) (hi : i < disk.length) :
    disk[i].1 = (sumLens (disk.take i) : Int) := by
  induction i with
  | zero =>
    simp [h0 hi]
  | succ i ih =>
    have hi' : i < disk.length := by omega
    have hnn : 0 ≤ disk[i].2 := hlen i hi'
    rw [hstep i hi, ih hi', sumLens_take_succ disk i hi']
    omega

theorem ValidDisk.pos_eq_sumLens {disk : List Item} (hv : ValidDisk disk)
    (i : Nat) (hi : i < disk.length) :
    disk[i].1 = (sumLens (disk.take i) : Int) :=
  validDisk_pos_eq_sumLens disk hv.2.1 hv.2.2.2.1 hv.2.2.2.2 i hi

theorem ValidDisk.pos_nonneg {disk : List Item} (hv : ValidDisk disk)
    (i : Nat) (hi : i < disk.length) :
    0 ≤ disk[i].1 := by
  rw [hv.pos_eq_sumLens i hi]
  omega

theorem ValidDisk.pos_toNat_eq_sumLens {disk : List Item} (hv : ValidDisk disk)
    (i : Nat) (hi : i < disk.length) :
    disk[i].1.toNat = sumLens (disk.take i) := by
  have h := hv.pos_eq_sumLens i hi
  omega

/-- Construct a contiguous `List Item` from run lengths starting at position `pos`. -/
def buildDiskFromLengthsAux (pos : Int) : List Int → List Item
  | [] => []
  | len :: rest => (pos, len) :: buildDiskFromLengthsAux (pos + len) rest

/-- Construct a contiguous `List Item` from run lengths starting at position `0`
    (matching the parsing loop in `2024/day09/src/main.rs`). -/
def buildDiskFromLengths (lens : List Int) : List Item :=
  buildDiskFromLengthsAux 0 lens

@[simp]
theorem buildDiskFromLengthsAux_length (pos : Int) (lens : List Int) :
    (buildDiskFromLengthsAux pos lens).length = lens.length := by
  induction lens generalizing pos with
  | nil => rfl
  | cons _ rest ih => simp [buildDiskFromLengthsAux, ih]

@[simp]
theorem buildDiskFromLengths_length (lens : List Int) :
    (buildDiskFromLengths lens).length = lens.length :=
  buildDiskFromLengthsAux_length 0 lens

/-- Boolean checker for `ValidDisk`, enabling fast kernel verification on concrete inputs. -/
def checkValidDiskAux (idx : Nat) (expectedPos : Int) : List Item → Bool
  | [] => idx % 2 == 1
  | (pos, len) :: rest =>
    (pos == expectedPos) &&
    (decide (0 ≤ len)) &&
    (decide (idx % 2 = 0 ∧ 0 < idx → 0 < len)) &&
    checkValidDiskAux (idx + 1) (expectedPos + len) rest

def checkValidDisk (disk : List Item) : Bool :=
  checkValidDiskAux 0 0 disk

private theorem checkValidDiskAux_sound :
    ∀ (disk : List Item) (idx : Nat) (expectedPos : Int),
      checkValidDiskAux idx expectedPos disk = true →
      (idx + disk.length) % 2 = 1 ∧
      (∀ t (ht : t < disk.length), 0 ≤ disk[t].2) ∧
      (∀ t (ht : t < disk.length), (idx + t) % 2 = 0 → 0 < idx + t → 0 < disk[t].2) ∧
      (∀ h : 0 < disk.length, disk[0].1 = expectedPos) ∧
      (∀ t (ht : t + 1 < disk.length), disk[t + 1].1 = disk[t].1 + disk[t].2)
  | [], idx, _, h => by
    simp only [checkValidDiskAux, beq_iff_eq] at h
    refine ⟨by simpa using h, ?_, ?_, ?_, ?_⟩
    · intro t ht; simp at ht
    · intro t ht; simp at ht
    · intro h0; simp at h0
    · intro t ht; simp at ht
  | (pos, len) :: rest, idx, expectedPos, h => by
    simp only [checkValidDiskAux, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hpos, hlen⟩, hfile⟩, hrest⟩
    have ih := checkValidDiskAux_sound rest (idx + 1) (expectedPos + len) hrest
    rcases ih with ⟨hodd, ih_len, ih_file, ih_0, ih_step⟩
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact hlen
      | succ t' =>
        have ht' : t' < rest.length := by simp at ht; omega
        exact ih_len t' ht'
    · intro t ht heven hpos_idx
      cases t with
      | zero =>
        exact hfile ⟨by simpa using heven, by simpa using hpos_idx⟩
      | succ t' =>
        have ht' : t' < rest.length := by simp at ht; omega
        exact ih_file t' ht' (by omega) (by omega)
    · intro _; exact hpos
    · intro t ht
      cases t with
      | zero =>
        have hrest_pos : 0 < rest.length := by simp at ht; omega
        have h0 := ih_0 hrest_pos
        simp [h0, hpos]
      | succ t' =>
        have ht' : t' + 1 < rest.length := by simp at ht; omega
        exact ih_step t' ht'

theorem validDisk_of_checkValidDisk (disk : List Item) (h : checkValidDisk disk = true) :
    ValidDisk disk := by
  have hs := checkValidDiskAux_sound disk 0 0 h
  rcases hs with ⟨hodd, hlen, hfile, h0, hstep⟩
  refine ⟨by simpa using hodd, hlen, ?_, h0, hstep⟩
  intro m hm hm0
  exact hfile (2 * m) hm (by omega) (by omega)

/-! ## Section 2: Pure Declarative Block-Expansion & Compaction Specification -/

/-- Checksum contribution of `len` contiguous blocks starting at `pos` with file ID `id`:
    `∑ k < len, (pos + k) * id`. -/
def rangeChecksum (pos len id : Nat) : Nat :=
  match len with
  | 0 => 0
  | len' + 1 => pos * id + rangeChecksum (pos + 1) len' id

@[simp]
theorem rangeChecksum_zero (pos id : Nat) :
    rangeChecksum pos 0 id = 0 := rfl

@[simp]
theorem rangeChecksum_succ (pos len id : Nat) :
    rangeChecksum pos (len + 1) id = pos * id + rangeChecksum (pos + 1) len id := rfl

@[simp]
theorem rangeChecksum_zero_id (pos len : Nat) :
    rangeChecksum pos len 0 = 0 := by
  induction len generalizing pos with
  | zero => rfl
  | succ len ih => simp [ih]

theorem rangeChecksum_add (pos a b id : Nat) :
    rangeChecksum pos (a + b) id = rangeChecksum pos a id + rangeChecksum (pos + a) b id := by
  induction a generalizing pos with
  | zero => simp
  | succ a ih =>
    simp only [Nat.succ_add, rangeChecksum_succ, ih (pos + 1)]
    have h : (pos + a).succ = pos + (a + 1) := by omega
    rw [h]
    omega

theorem rangeChecksum_step (pos s e id : Nat) (h : s < e) :
    rangeChecksum (pos + s) (e - s) id =
      (pos + s) * id + rangeChecksum (pos + (s + 1)) (e - (s + 1)) id := by
  have h1 : e - s = (e - (s + 1)) + 1 := by omega
  rw [h1, rangeChecksum_succ]
  have h2 : pos + s + 1 = pos + (s + 1) := by omega
  rw [h2]

theorem head_le_rangeChecksum (pos s e id : Nat) (h : s < e) :
    (pos + s) * id ≤ rangeChecksum (pos + s) (e - s) id := by
  rw [rangeChecksum_step pos s e id h]
  omega

/-- Expand a slice of `Item`s starting at disk index `idx` into flat blocks:
    even indices `2 * m` emit `some m`, odd indices emit `none`. -/
def expandFrom (idx : Nat) : List Item → List (Option Nat)
  | [] => []
  | item :: rest =>
    let blk := if idx % 2 = 0 then some (idx / 2) else none
    List.replicate item.2.toNat blk ++ expandFrom (idx + 1) rest

/-- Expand a disk map into individual blocks (`some file_id` or `none` for free space). -/
def expandDisk (disk : List Item) : List (Option Nat) :=
  expandFrom 0 disk

@[simp]
theorem expandFrom_nil (idx : Nat) : expandFrom idx [] = [] := rfl

@[simp]
theorem expandFrom_cons (idx : Nat) (item : Item) (rest : List Item) :
    expandFrom idx (item :: rest) =
      List.replicate item.2.toNat (if idx % 2 = 0 then some (idx / 2) else none) ++
        expandFrom (idx + 1) rest := rfl

theorem expandFrom_append (idx : Nat) (xs ys : List Item) :
    expandFrom idx (xs ++ ys) = expandFrom idx xs ++ expandFrom (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [expandFrom]
  | cons x xs ih =>
    simp only [List.cons_append, expandFrom, List.append_assoc]
    rw [ih (idx + 1)]
    have hidx : idx + 1 + xs.length = idx + (x :: xs).length := by simp; omega
    rw [hidx]

/-- Flat-block checksum starting at block position `pos`:
    `none` contributes `0`; `some id` contributes `pos * id`. -/
def flatChecksum (pos : Nat) : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => flatChecksum (pos + 1) rest
  | some id :: rest => pos * id + flatChecksum (pos + 1) rest

@[simp]
theorem flatChecksum_nil (pos : Nat) : flatChecksum pos [] = 0 := rfl

@[simp]
theorem flatChecksum_cons_none (pos : Nat) (rest : List (Option Nat)) :
    flatChecksum pos (none :: rest) = flatChecksum (pos + 1) rest := rfl

@[simp]
theorem flatChecksum_cons_some (pos id : Nat) (rest : List (Option Nat)) :
    flatChecksum pos (some id :: rest) = pos * id + flatChecksum (pos + 1) rest := rfl

theorem flatChecksum_replicate_some (pos len id : Nat) (rest : List (Option Nat)) :
    flatChecksum pos (List.replicate len (some id) ++ rest) =
      rangeChecksum pos len id + flatChecksum (pos + len) rest := by
  induction len generalizing pos with
  | zero => simp
  | succ len ih =>
    simp only [List.replicate_succ, List.cons_append, flatChecksum, rangeChecksum_succ, ih (pos + 1)]
    have hpos : pos + 1 + len = pos + (len + 1) := by omega
    rw [hpos]
    omega

/-- Pop the rightmost `some id` from a reversed block list, skipping trailing `none`s. -/
def popRightSomeAux : List (Option Nat) → Option (Nat × List (Option Nat))
  | [] => none
  | none :: rest => popRightSomeAux rest
  | some id :: rest => some (id, rest.reverse)

/-- Pop the rightmost `some id` from a block list, skipping trailing `none`s. -/
def popRightSome (xs : List (Option Nat)) : Option (Nat × List (Option Nat)) :=
  popRightSomeAux xs.reverse

theorem popRightSomeAux_length_lt (xs : List (Option Nat)) (id : Nat) (pfx : List (Option Nat))
    (h : popRightSomeAux xs = some (id, pfx)) :
    pfx.length < xs.length := by
  induction xs with
  | nil => simp [popRightSomeAux] at h
  | cons x rest ih =>
    rcases x with _ | y
    · simp only [popRightSomeAux] at h
      have := ih h
      simp; omega
    · simp only [popRightSomeAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp

theorem popRightSome_length_lt (xs : List (Option Nat)) (id : Nat) (pfx : List (Option Nat))
    (h : popRightSome xs = some (id, pfx)) :
    pfx.length < xs.length := by
  have := popRightSomeAux_length_lt xs.reverse id pfx h
  simpa using this

/-- High-level flat-block compaction: moves the rightmost `some id` block into each
    leftmost `none` slot until no `some id` remains after any `none`. -/
def compactBlocks : List (Option Nat) → List (Option Nat)
  | [] => []
  | some id :: rest => some id :: compactBlocks rest
  | none :: rest =>
    match _h : popRightSome rest with
    | none => []
    | some (id, rest') => some id :: compactBlocks rest'
termination_by xs => xs.length
decreasing_by
  · simp
  · have := popRightSome_length_lt rest _ _ _h
    simp; omega

theorem popRightSome_append_none (xs : List (Option Nat)) :
    popRightSome (xs ++ [none]) = popRightSome xs := by
  simp [popRightSome, popRightSomeAux]

theorem popRightSome_append_some (xs : List (Option Nat)) (id : Nat) :
    popRightSome (xs ++ [some id]) = some (id, xs) := by
  simp [popRightSome, popRightSomeAux]

theorem popRightSome_replicate_none (k : Nat) :
    popRightSome (List.replicate k none) = none := by
  induction k with
  | zero => simp [popRightSome, popRightSomeAux]
  | succ k ih =>
    rw [List.replicate_succ']
    simpa [popRightSome, popRightSomeAux] using ih

@[simp]
theorem compactBlocks_nil : compactBlocks [] = [] := by
  simp [compactBlocks]

@[simp]
theorem compactBlocks_cons_some (id : Nat) (rest : List (Option Nat)) :
    compactBlocks (some id :: rest) = some id :: compactBlocks rest := by
  simp [compactBlocks]

theorem compactBlocks_cons_none_eq (rest : List (Option Nat)) :
    compactBlocks (none :: rest) =
      match popRightSome rest with
      | none => []
      | some (id, rest') => some id :: compactBlocks rest' := by
  conv => lhs; unfold compactBlocks
  rcases popRightSome rest with _ | ⟨id, rest'⟩ <;> rfl

theorem compactBlocks_replicate_none (k : Nat) :
    compactBlocks (List.replicate k none) = [] := by
  rcases k with _ | k
  · simp
  · rw [List.replicate_succ, compactBlocks_cons_none_eq, popRightSome_replicate_none]

theorem compactBlocks_replicate_some (len id : Nat) (rest : List (Option Nat)) :
    compactBlocks (List.replicate len (some id) ++ rest) =
      List.replicate len (some id) ++ compactBlocks rest := by
  induction len with
  | zero => simp
  | succ len ih =>
    simp [List.replicate_succ, compactBlocks_cons_some, ih]

theorem compactBlocks_append_none (xs : List (Option Nat)) :
    compactBlocks (xs ++ [none]) = compactBlocks xs := by
  induction xs using compactBlocks.induct with
  | case1 =>
    simp [compactBlocks_nil, compactBlocks_cons_none_eq, popRightSome, popRightSomeAux]
  | case2 id rest ih =>
    simp [compactBlocks_cons_some, ih]
  | case3 rest h =>
    simp [compactBlocks_cons_none_eq, popRightSome_append_none, h]
  | case4 rest id rest' h _ih =>
    simp [compactBlocks_cons_none_eq, popRightSome_append_none, h]

theorem compactBlocks_append_replicate_none (xs : List (Option Nat)) (k : Nat) :
    compactBlocks (xs ++ List.replicate k none) = compactBlocks xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, compactBlocks_append_none, ih]

theorem compactBlocks_cons_none_append_some (xs : List (Option Nat)) (id : Nat) :
    compactBlocks (none :: (xs ++ [some id])) = some id :: compactBlocks xs := by
  simp [compactBlocks_cons_none_eq, popRightSome_append_some]

/-- Structurally recursive fuel-bounded evaluator equivalent to `compactBlocks`,
    used for instantaneous kernel reduction (`rfl`) on concrete examples. -/
def compactBlocksFuel : Nat → List (Option Nat) → List (Option Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, some id :: rest => some id :: compactBlocksFuel fuel rest
  | fuel + 1, none :: rest =>
    match popRightSome rest with
    | none => []
    | some (id, rest') => some id :: compactBlocksFuel fuel rest'

theorem compactBlocks_eq_fuel (fuel : Nat) :
    ∀ (xs : List (Option Nat)), xs.length ≤ fuel → compactBlocks xs = compactBlocksFuel fuel xs := by
  induction fuel with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [compactBlocksFuel]
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro xs hlen
    cases xs with
    | nil => simp [compactBlocksFuel]
    | cons x rest =>
      cases x with
      | some id =>
        simp only [compactBlocks_cons_some, compactBlocksFuel]
        rw [ih rest (by simp at hlen; omega)]
      | none =>
        rw [compactBlocks_cons_none_eq]
        simp only [compactBlocksFuel]
        cases hpop : popRightSome rest with
        | none => rfl
        | some pair =>
          rcases pair with ⟨id, rest'⟩
          have hlt := popRightSome_length_lt rest id rest' hpop
          simp only
          rw [ih rest' (by simp at hlen; omega)]

/-- Remaining expanded slice of `disk` between indices `i` and `j` (inclusive). -/
def remainingExpanded (disk : List Item) (i j : Nat) : List (Option Nat) :=
  if i ≤ j then expandFrom i ((disk.drop i).take (j + 1 - i)) else []

theorem remainingExpanded_gt (disk : List Item) (i j : Nat) (h : j < i) :
    remainingExpanded disk i j = [] := by
  simp [remainingExpanded, Nat.not_le_of_gt h]

theorem remainingExpanded_init (disk : List Item) (h : 0 < disk.length) :
    remainingExpanded disk 0 (disk.length - 1) = expandDisk disk := by
  have h1 : 0 ≤ disk.length - 1 := by omega
  have h2 : disk.length - 1 + 1 - 0 = disk.length := by omega
  simp [remainingExpanded, expandDisk, h1, h2]

theorem remainingExpanded_step_left (disk : List Item) (i j : Nat)
    (hij : i ≤ j) (hi : i < disk.length) :
    remainingExpanded disk i j =
      List.replicate disk[i].2.toNat (if i % 2 = 0 then some (i / 2) else none) ++
        remainingExpanded disk (i + 1) j := by
  have hdrop : disk.drop i = disk[i] :: disk.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hlen : j + 1 - i = (j - i) + 1 := by omega
  simp only [remainingExpanded, hij, ↓reduceIte, hdrop, hlen, List.take_succ_cons, expandFrom]
  by_cases hij1 : i + 1 ≤ j
  · have hlen2 : j + 1 - (i + 1) = j - i := by omega
    simp [hij1, hlen2]
  · have hji : j = i := by omega
    subst hji
    simp [Nat.not_le_of_gt (Nat.lt_succ_self j)]

theorem remainingExpanded_step_right (disk : List Item) (i j : Nat)
    (hij : i < j) (hj : j < disk.length) :
    remainingExpanded disk i j =
      remainingExpanded disk i (j - 1) ++
        List.replicate disk[j].2.toNat (if j % 2 = 0 then some (j / 2) else none) := by
  have hj1 : j + 1 - i = (j - i) + 1 := by omega
  have hsub : j - i < (disk.drop i).length := by simp; omega
  have htake : (disk.drop i).take (j + 1 - i) =
      (disk.drop i).take (j - i) ++ [(disk.drop i)[j - i]'hsub] := by
    rw [hj1, List.take_add_one, List.getElem?_eq_getElem hsub, Option.toList_some]
  have hget : (disk.drop i)[j - i]'hsub = disk[j] := by
    simp only [List.getElem_drop]
    congr 1
    omega
  have hidx : i + ((disk.drop i).take (j - i)).length = j := by
    have hlen : ((disk.drop i).take (j - i)).length = min (j - i) (disk.length - i) := by simp
    omega
  have hij_le : i ≤ j := by omega
  have hij1 : i ≤ j - 1 := by omega
  have hlen2 : j - 1 + 1 - i = j - i := by omega
  simp only [remainingExpanded, hij_le, ↓reduceIte, hij1, hlen2, htake, expandFrom_append,
    hget, hidx, expandFrom, List.append_nil]

theorem remainingExpanded_set_of_lt (disk : List Item) (j a b : Nat) (x : Item) (hb : b < j) :
    remainingExpanded (disk.set j x) a b = remainingExpanded disk a b := by
  simp only [remainingExpanded]
  split
  · congr 1
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_set]
      have hne : j ≠ a + k := by
        simp only [List.length_take, List.length_drop, List.length_set] at hk1
        omega
      simp [hne]
  · rfl

/-! ## Section 3: Pure Imperative Two-Pointer Tail Specifications over `Int` -/

/-- When `m : Int` is even (`m % 2 = 0`), `((x * m) / 2)` equals `x * (m / 2)`, matching Rust's
    left-associative `(pos + k) * i / 2` and `(pos + k) * j / 2` on even indices `i` and `j`. -/
theorem mul_even_ediv_two (x m : Int) (hm : m % 2 = 0) :
    (x * m) / 2 = x * (m / 2) := by
  have hm2 : m = (m / 2) * 2 := by omega
  conv => lhs; rw [hm2]
  rw [← Int.mul_assoc, Int.mul_ediv_cancel _ (by decide : (2 : Int) ≠ 0)]

/-- Truncated division `Int.tdiv` coincides with Euclidean division `/` on non-negative `Int`s. -/
theorem int_tdiv_eq_ediv_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a.tdiv b = a / b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => omega
  | negSucc m => omega

/-- Truncated remainder `Int.tmod` coincides with Euclidean modulo `%` on non-negative `Int`s. -/
theorem int_tmod_eq_emod_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a.tmod b = a % b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => omega
  | negSucc m => omega

theorem int_emod_two_dichotomy (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by
  omega

/-- Pure `Int`-typed tail specification of `part1`'s even-`i` inner file-checksum loop:
    `for k in k..iterEnd { result += ((pos + k) * i) / 2; }`. -/
def part1EvenInnerSpec (pos i k iterEnd result : Int) : Int :=
  if k < iterEnd then
    part1EvenInnerSpec pos i (k + 1) iterEnd (result + ((pos + k) * i) / 2)
  else
    result
termination_by (iterEnd - k).toNat
decreasing_by omega

theorem part1EvenInnerSpec_done (pos i k iterEnd result : Int) (h : ¬ (k < iterEnd)) :
    part1EvenInnerSpec pos i k iterEnd result = result := by
  rw [part1EvenInnerSpec]
  simp [h]

theorem part1EvenInnerSpec_step (pos i k iterEnd result : Int) (h : k < iterEnd) :
    part1EvenInnerSpec pos i k iterEnd result =
      part1EvenInnerSpec pos i (k + 1) iterEnd (result + ((pos + k) * i) / 2) := by
  conv => lhs; rw [part1EvenInnerSpec]
  simp [h]

theorem part1EvenInnerSpec_eq_rangeChecksum (pos i k iterEnd result : Int)
    (hpos : 0 ≤ pos) (hi : 0 ≤ i) (heven : i % 2 = 0)
    (hk0 : 0 ≤ k) (hke : k ≤ iterEnd) :
    part1EvenInnerSpec pos i k iterEnd result =
      result + (rangeChecksum (pos + k).toNat (iterEnd - k).toNat (i.toNat / 2) : Int) := by
  induction hd : (iterEnd - k).toNat generalizing k result with
  | zero =>
    have hnot : ¬ (k < iterEnd) := by omega
    rw [part1EvenInnerSpec_done pos i k iterEnd result hnot, rangeChecksum_zero]
    omega
  | succ d ih =>
    have hlt : k < iterEnd := by omega
    rw [part1EvenInnerSpec_step pos i k iterEnd result hlt]
    rw [ih (k + 1) (result + ((pos + k) * i) / 2) (by omega) (by omega) (by omega)]
    rw [mul_even_ediv_two (pos + k) i heven]
    have hpk : (pos + k).toNat + 1 = (pos + (k + 1)).toNat := by omega
    have hid : i / 2 = ((i.toNat / 2 : Nat) : Int) := by omega
    have hpk_cast : pos + k = (((pos + k).toNat : Nat) : Int) := by omega
    rw [rangeChecksum_succ, hpk, hid]
    conv => lhs; rw [hpk_cast]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega

theorem part1EvenInnerSpec_zero_eq_rangeChecksum (pos i len result : Int)
    (hpos : 0 ≤ pos) (hi : 0 ≤ i) (heven : i % 2 = 0) (hlen : 0 ≤ len) :
    part1EvenInnerSpec pos i 0 len result =
      result + (rangeChecksum pos.toNat len.toNat (i.toNat / 2) : Int) := by
  have h := part1EvenInnerSpec_eq_rangeChecksum pos i 0 len result hpos hi heven (by omega) hlen
  simpa [Int.add_zero, Int.sub_zero] using h

/-- Pure `Int`-typed tail specification of `part1`'s odd-`i` inner free-space filling loop,
    returning `(disk', j', result')`. -/
def part1OddInnerSpec (disk : List Item) (i j k iterEnd result : Int) :
    List Item × Int × Int :=
  if k < iterEnd then
    let itemI := disk.getD i.toNat defaultItem
    let itemJ := disk.getD j.toNat defaultItem
    let result' := result + ((itemI.1 + k) * j) / 2
    let len' := itemJ.2 - 1
    let disk' := disk.set j.toNat (itemJ.1, len')
    if len' = 0 then
      let j' := j - 2
      if i > j' then
        (disk', j', result')
      else
        part1OddInnerSpec disk' i j' (k + 1) iterEnd result'
    else
      part1OddInnerSpec disk' i j (k + 1) iterEnd result'
  else
    (disk, j, result)
termination_by (iterEnd - k).toNat
decreasing_by all_goals omega

theorem part1OddInnerSpec_done (disk : List Item) (i j k iterEnd result : Int)
    (h : ¬ (k < iterEnd)) :
    part1OddInnerSpec disk i j k iterEnd result = (disk, j, result) := by
  rw [part1OddInnerSpec]
  simp [h]

theorem part1OddInnerSpec_step_keep_j (disk : List Item) (i j k iterEnd result : Int)
    (hk : k < iterEnd)
    (hnz : (disk.getD j.toNat defaultItem).2 - 1 ≠ 0) :
    part1OddInnerSpec disk i j k iterEnd result =
      let itemI := disk.getD i.toNat defaultItem
      let itemJ := disk.getD j.toNat defaultItem
      part1OddInnerSpec
        (disk.set j.toNat (itemJ.1, itemJ.2 - 1))
        i j (k + 1) iterEnd
        (result + ((itemI.1 + k) * j) / 2) := by
  conv => lhs; rw [part1OddInnerSpec]
  simp only [hk, hnz, ↓reduceIte]

theorem part1OddInnerSpec_step_dec_j_continue (disk : List Item) (i j k iterEnd result : Int)
    (hk : k < iterEnd)
    (hz : (disk.getD j.toNat defaultItem).2 - 1 = 0)
    (hle : ¬ (i > j - 2)) :
    part1OddInnerSpec disk i j k iterEnd result =
      let itemI := disk.getD i.toNat defaultItem
      let itemJ := disk.getD j.toNat defaultItem
      part1OddInnerSpec
        (disk.set j.toNat (itemJ.1, itemJ.2 - 1))
        i (j - 2) (k + 1) iterEnd
        (result + ((itemI.1 + k) * j) / 2) := by
  conv => lhs; rw [part1OddInnerSpec]
  simp only [hk, hz, hle, ↓reduceIte]

theorem part1OddInnerSpec_step_dec_j_break (disk : List Item) (i j k iterEnd result : Int)
    (hk : k < iterEnd)
    (hz : (disk.getD j.toNat defaultItem).2 - 1 = 0)
    (hgt : i > j - 2) :
    part1OddInnerSpec disk i j k iterEnd result =
      let itemI := disk.getD i.toNat defaultItem
      let itemJ := disk.getD j.toNat defaultItem
      (disk.set j.toNat (itemJ.1, itemJ.2 - 1),
       j - 2,
       result + ((itemI.1 + k) * j) / 2) := by
  conv => lhs; rw [part1OddInnerSpec]
  simp only [hk, hz, hgt, ↓reduceIte]

/-- `part1OddInnerSpec` never increases the right pointer `j`. -/
theorem part1OddInnerSpec_j_le (disk : List Item) (i j k iterEnd result : Int) :
    (part1OddInnerSpec disk i j k iterEnd result).2.1 ≤ j := by
  induction hd : (iterEnd - k).toNat generalizing disk j k result with
  | zero =>
    have hnot : ¬ (k < iterEnd) := by omega
    rw [part1OddInnerSpec_done _ _ _ _ _ _ hnot]
    exact Int.le_refl _
  | succ d ih =>
    have hlt : k < iterEnd := by omega
    rw [part1OddInnerSpec]
    simp only [hlt, ↓reduceIte]
    split
    · split
      · simp; omega
      · exact Int.le_trans (ih _ (j - 2) (k + 1) _ (by omega)) (by omega)
    · exact ih _ j (k + 1) _ (by omega)

/-- `part1OddInnerSpec` preserves `disk.length`. -/
theorem part1OddInnerSpec_length (disk : List Item) (i j k iterEnd result : Int) :
    (part1OddInnerSpec disk i j k iterEnd result).1.length = disk.length := by
  induction hd : (iterEnd - k).toNat generalizing disk j k result with
  | zero =>
    have hnot : ¬ (k < iterEnd) := by omega
    rw [part1OddInnerSpec_done _ _ _ _ _ _ hnot]
  | succ d ih =>
    have hlt : k < iterEnd := by omega
    rw [part1OddInnerSpec]
    simp only [hlt, ↓reduceIte]
    split
    · split
      · simp
      · rw [ih _ _ (k + 1) _ (by omega)]; simp
    · rw [ih _ _ (k + 1) _ (by omega)]; simp

private theorem getD_set_ne (disk : List Item) (j t : Nat) (x : Item) (hne : j ≠ t) :
    (disk.set j x).getD t defaultItem = disk.getD t defaultItem := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem getD_set_self (disk : List Item) (j : Nat) (x : Item) (hj : j < disk.length) :
    (disk.set j x).getD j defaultItem = x := by
  have hj' : j < (disk.set j x).length := by simpa using hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']

private theorem getD_set_fst_eq (disk : List Item) (j t : Nat) (x : Item)
    (hx : x.1 = (disk.getD j defaultItem).1) :
    ((disk.set j x).getD t defaultItem).1 = (disk.getD t defaultItem).1 := by
  by_cases htj : j = t
  · subst htj
    by_cases hj : j < disk.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (by simpa using hj : j < (disk.set j x).length), hx]
    · have hle : disk.length ≤ j := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle,
        List.getElem?_eq_none (by simpa using hle : (disk.set j x).length ≤ j)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne htj]

/-- `part1OddInnerSpec` never alters `.1` (`pos`) of any disk item. -/
theorem part1OddInnerSpec_pos_eq (disk : List Item) (i j k iterEnd result : Int) (t : Nat) :
    ((part1OddInnerSpec disk i j k iterEnd result).1.getD t defaultItem).1 =
      (disk.getD t defaultItem).1 := by
  induction hd : (iterEnd - k).toNat generalizing disk j k result with
  | zero =>
    have hnot : ¬ (k < iterEnd) := by omega
    rw [part1OddInnerSpec_done _ _ _ _ _ _ hnot]
  | succ d ih =>
    have hlt : k < iterEnd := by omega
    rw [part1OddInnerSpec]
    simp only [hlt, ↓reduceIte]
    split
    · split
      · exact getD_set_fst_eq disk j.toNat t _ rfl
      · rw [ih _ _ (k + 1) _ (by omega)]
        exact getD_set_fst_eq disk j.toNat t _ rfl
    · rw [ih _ _ (k + 1) _ (by omega)]
      exact getD_set_fst_eq disk j.toNat t _ rfl

/-- Pure `Int`-typed tail specification of `part1`'s outer inward two-pointer loop:
    `while i <= j { ...; i += 1 }`. -/
def part1LoopSpec (disk : List Item) (i j result : Int) : Int :=
  if i ≤ j then
    if i % 2 = 0 then
      let f := disk.getD i.toNat defaultItem
      let result' := part1EvenInnerSpec f.1 i 0 f.2 result
      part1LoopSpec disk (i + 1) j result'
    else
      let s := disk.getD i.toNat defaultItem
      let res := part1OddInnerSpec disk i j 0 s.2 result
      part1LoopSpec res.1 (i + 1) res.2.1 res.2.2
  else
    result
termination_by (j + 1 - i).toNat
decreasing_by
  · omega
  · have hle := part1OddInnerSpec_j_le disk i j 0 (disk.getD i.toNat defaultItem).2 result
    omega

theorem part1LoopSpec_exit (disk : List Item) (i j result : Int) (h : ¬ (i ≤ j)) :
    part1LoopSpec disk i j result = result := by
  rw [part1LoopSpec]
  simp [h]

theorem part1LoopSpec_step_even (disk : List Item) (i j result : Int)
    (hij : i ≤ j) (heven : i % 2 = 0) :
    part1LoopSpec disk i j result =
      let f := disk.getD i.toNat defaultItem
      part1LoopSpec disk (i + 1) j (part1EvenInnerSpec f.1 i 0 f.2 result) := by
  conv => lhs; rw [part1LoopSpec]
  simp [hij, heven]

theorem part1LoopSpec_step_odd (disk : List Item) (i j result : Int)
    (hij : i ≤ j) (hodd : i % 2 ≠ 0) :
    part1LoopSpec disk i j result =
      let s := disk.getD i.toNat defaultItem
      let res := part1OddInnerSpec disk i j 0 s.2 result
      part1LoopSpec res.1 (i + 1) res.2.1 res.2.2 := by
  conv => lhs; rw [part1LoopSpec]
  simp [hij, hodd]

/-- Top-level pure `Int` two-pointer specification of `part1`. -/
def part1Spec (disk : List Item) : Int :=
  part1LoopSpec disk 0 ((disk.length : Int) - 1) 0

/-- Core invariant theorem connecting `part1OddInnerSpec` to `flatChecksum` over `compactBlocks`. -/
theorem part1OddInnerSpec_inv (disk : List Item) (i j k iterEnd result : Int)
    (hi0 : 0 ≤ i) (hij : i < j) (hj : j.toNat < disk.length)
    (hi_odd : i % 2 = 1) (hj_even : j % 2 = 0)
    (hk0 : 0 ≤ k) (hke : k ≤ iterEnd)
    (hpos_i : 0 ≤ (disk.getD i.toNat defaultItem).1)
    (hlen_nn : ∀ t (ht : t < disk.length), 0 ≤ disk[t].2)
    (hfile_pos : ∀ m, 2 * m ≤ j.toNat → 0 < m → 0 < (disk.getD (2 * m) defaultItem).2) :
    let res := part1OddInnerSpec disk i j k iterEnd result
    res.1.length = disk.length ∧
    0 ≤ res.2.1 ∧
    res.2.1 ≤ j ∧
    res.2.1 % 2 = 0 ∧
    (∀ t (ht : t < res.1.length), 0 ≤ res.1[t].2) ∧
    (∀ t, t < res.2.1.toNat → res.1.getD t defaultItem = disk.getD t defaultItem) ∧
    (∀ m, 2 * m ≤ res.2.1.toNat → 0 < m →
      0 < (res.1.getD (2 * m) defaultItem).2) ∧
    res.2.2 + (flatChecksum (((disk.getD i.toNat defaultItem).1 + iterEnd).toNat)
        (compactBlocks (remainingExpanded res.1 (i.toNat + 1) res.2.1.toNat)) : Int) =
      result + (flatChecksum (((disk.getD i.toNat defaultItem).1 + k).toNat)
        (compactBlocks (List.replicate (iterEnd - k).toNat none ++
          remainingExpanded disk (i.toNat + 1) j.toNat)) : Int) := by
  induction hd : (iterEnd - k).toNat generalizing disk j k result with
  | zero =>
    have hnot : ¬ (k < iterEnd) := by omega
    have hkeq : k = iterEnd := by omega
    have hres : part1OddInnerSpec disk i j k iterEnd result = (disk, j, result) :=
      part1OddInnerSpec_done disk i j k iterEnd result hnot
    dsimp only
    rw [hres, hkeq, List.replicate_zero, List.nil_append]
    dsimp only
    exact ⟨rfl, by omega, Int.le_refl _, hj_even, hlen_nn, fun _ _ => rfl, hfile_pos, rfl⟩
  | succ d ih =>
    have hlt : k < iterEnd := by omega
    have hi_lt : i.toNat < disk.length := by omega
    have hj_ge2 : 2 ≤ j := by omega
    have hj_even_nat : j.toNat % 2 = 0 := by omega
    have hi_getD : disk.getD i.toNat defaultItem = disk[i.toNat] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
    have hj_getD : disk.getD j.toNat defaultItem = disk[j.toNat] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hj_pos : 0 < disk[j.toNat].2 := by
      have hm : 0 < j.toNat / 2 := by omega
      have h2m : 2 * (j.toNat / 2) = j.toNat := by omega
      have h := hfile_pos (j.toNat / 2) (by omega) hm
      rw [h2m, hj_getD] at h
      exact h
    have hpos_i' : 0 ≤ disk[i.toNat].1 := by rw [← hi_getD]; exact hpos_i
    let itemJ' : Item := (disk[j.toNat].1, disk[j.toNat].2 - 1)
    let disk' : List Item := disk.set j.toNat itemJ'
    let result' : Int := result + ((disk[i.toNat].1 + k) * j) / 2
    have hlen'_nn : 0 ≤ disk[j.toNat].2 - 1 := by omega
    have hdisk'_len : disk'.length = disk.length := by simp [disk']
    have hdisk'_nn : ∀ t (ht : t < disk'.length), 0 ≤ disk'[t].2 := by
      intro t ht
      by_cases htj : j.toNat = t
      · subst htj
        simp [disk', itemJ']
        omega
      · simp [disk', List.getElem_set_ne htj, hlen_nn t (by simpa [hdisk'_len] using ht)]
    have hdisk'_getD_lt : ∀ t, t < j.toNat → disk'.getD t defaultItem = disk.getD t defaultItem := by
      intro t ht
      exact getD_set_ne disk j.toNat t itemJ' (by omega)
    have hstep_expand :
        (flatChecksum ((disk[i.toNat].1 + k).toNat)
          (compactBlocks (List.replicate (d + 1) none ++
            remainingExpanded disk (i.toNat + 1) j.toNat)) : Int) =
        ((disk[i.toNat].1 + k) * j) / 2 +
          (flatChecksum ((disk[i.toNat].1 + (k + 1)).toNat)
            (compactBlocks (List.replicate d none ++
              (remainingExpanded disk (i.toNat + 1) (j.toNat - 1) ++
                List.replicate (disk[j.toNat].2 - 1).toNat (some (j.toNat / 2))))) : Int) := by
      have hj_len_eq : disk[j.toNat].2.toNat = (disk[j.toNat].2 - 1).toNat + 1 := by omega
      have hright : remainingExpanded disk (i.toNat + 1) j.toNat =
          remainingExpanded disk (i.toNat + 1) (j.toNat - 1) ++
            (List.replicate (disk[j.toNat].2 - 1).toNat (some (j.toNat / 2)) ++ [some (j.toNat / 2)]) := by
        by_cases hij_lt : i.toNat + 1 < j.toNat
        · rw [remainingExpanded_step_right disk (i.toNat + 1) j.toNat hij_lt hj]
          simp only [hj_even_nat, ↓reduceIte]
          rw [hj_len_eq, List.replicate_succ']
        · have hij_eq : i.toNat + 1 = j.toNat := by omega
          rw [hij_eq, remainingExpanded_step_left disk j.toNat j.toNat (Nat.le_refl _) hj]
          have hgt1 : remainingExpanded disk (j.toNat + 1) j.toNat = [] :=
            remainingExpanded_gt disk (j.toNat + 1) j.toNat (by omega)
          have hgt2 : remainingExpanded disk j.toNat (j.toNat - 1) = [] :=
            remainingExpanded_gt disk j.toNat (j.toNat - 1) (by omega)
          rw [hgt1, hgt2, List.append_nil, List.nil_append]
          simp only [hj_even_nat, ↓reduceIte]
          rw [hj_len_eq, List.replicate_succ']
      rw [List.replicate_succ, List.cons_append, hright, ← List.append_assoc, ← List.append_assoc,
        compactBlocks_cons_none_append_some, flatChecksum_cons_some]
      have hpos_succ : (disk[i.toNat].1 + k).toNat + 1 = (disk[i.toNat].1 + (k + 1)).toNat := by
        omega
      have hdiv_eq :
          (((disk[i.toNat].1 + k).toNat * (j.toNat / 2) : Nat) : Int) =
            ((disk[i.toNat].1 + k) * j) / 2 := by
        rw [mul_even_ediv_two (disk[i.toNat].1 + k) j hj_even]
        have h1 : (((disk[i.toNat].1 + k).toNat : Nat) : Int) = disk[i.toNat].1 + k := by omega
        have h2 : (((j.toNat / 2 : Nat) : Int)) = j / 2 := by omega
        rw [Int.natCast_mul, h1, h2]
      rw [hpos_succ, Int.natCast_add, hdiv_eq, List.append_assoc]
    by_cases hzero : disk[j.toNat].2 - 1 = 0
    · have hj'_nn : 0 ≤ j - 2 := by omega
      have hj'_le : j - 2 ≤ j := by omega
      have hj'_even : (j - 2) % 2 = 0 := by omega
      have hzero_nat : (disk[j.toNat].2 - 1).toNat = 0 := by omega
      by_cases hgt : i > j - 2
      · have hpart : part1OddInnerSpec disk i j k iterEnd result = (disk', j - 2, result') := by
          rw [part1OddInnerSpec_step_dec_j_break disk i j k iterEnd result hlt
            (by rw [hj_getD]; exact hzero) hgt]
          dsimp only
          rw [hi_getD, hj_getD]
        dsimp only
        rw [hpart]
        dsimp only
        refine ⟨hdisk'_len, hj'_nn, hj'_le, hj'_even, hdisk'_nn,
          fun t ht => hdisk'_getD_lt t (by omega), ?_, ?_⟩
        · intro m hm hm0
          rw [hdisk'_getD_lt (2 * m) (by omega)]
          exact hfile_pos m (by omega) hm0
        · have hrem1 : remainingExpanded disk' (i.toNat + 1) (j - 2).toNat = [] :=
            remainingExpanded_gt disk' (i.toNat + 1) (j - 2).toNat (by omega)
          have hrem2 : remainingExpanded disk (i.toNat + 1) (j.toNat - 1) = [] :=
            remainingExpanded_gt disk (i.toNat + 1) (j.toNat - 1) (by omega)
          rw [hrem1, compactBlocks_nil, flatChecksum_nil, hi_getD, hstep_expand,
            hzero_nat, List.replicate_zero, hrem2, List.append_nil, List.append_nil,
            compactBlocks_replicate_none, flatChecksum_nil]
          dsimp only [result']
          omega
      · have hij' : i < j - 2 := by omega
        have hpart : part1OddInnerSpec disk i j k iterEnd result =
            part1OddInnerSpec disk' i (j - 2) (k + 1) iterEnd result' := by
          rw [part1OddInnerSpec_step_dec_j_continue disk i j k iterEnd result hlt
            (by rw [hj_getD]; exact hzero) hgt]
          dsimp only
          rw [hi_getD, hj_getD]
        dsimp only
        rw [hpart]
        have hdisk'_i : disk'.getD i.toNat defaultItem = disk[i.toNat] := by
          rw [hdisk'_getD_lt i.toNat (by omega), hi_getD]
        have hfile_pos' : ∀ m, 2 * m ≤ (j - 2).toNat → 0 < m →
            0 < (disk'.getD (2 * m) defaultItem).2 := by
          intro m hm hm0
          rw [hdisk'_getD_lt (2 * m) (by omega)]
          exact hfile_pos m (by omega) hm0
        have ih_res := ih disk' (j - 2) (k + 1) result' hij' (by rw [hdisk'_len]; omega) hj'_even
          (by omega) (by omega) (by rw [hdisk'_i]; exact hpos_i') hdisk'_nn hfile_pos' (by omega)
        rcases ih_res with ⟨ih_len, ih_jnn, ih_jle, ih_jeven, ih_nn, ih_lt, ih_fpos, ih_eq⟩
        have hrem_mid : remainingExpanded disk (i.toNat + 1) (j.toNat - 1) =
            remainingExpanded disk' (i.toNat + 1) (j - 2).toNat ++
              List.replicate disk[j.toNat - 1].2.toNat none := by
          have hij1_lt : i.toNat + 1 < j.toNat - 1 := by omega
          rw [remainingExpanded_step_right disk (i.toNat + 1) (j.toNat - 1) hij1_lt (by omega)]
          have hj1_odd : ¬ ((j.toNat - 1) % 2 = 0) := by omega
          have hj2_eq : j.toNat - 1 - 1 = (j - 2).toNat := by omega
          simp only [hj1_odd, ↓reduceIte, hj2_eq]
          rw [remainingExpanded_set_of_lt disk j.toNat (i.toNat + 1) (j - 2).toNat itemJ' (by omega)]
        refine ⟨by rw [ih_len, hdisk'_len], ih_jnn, by omega, ih_jeven, ih_nn, ?_, ih_fpos, ?_⟩
        · intro t ht
          rw [ih_lt t ht, hdisk'_getD_lt t (by omega)]
        · rw [hdisk'_i] at ih_eq
          rw [hi_getD, ih_eq, hstep_expand, hzero_nat, List.replicate_zero, List.append_nil,
            hrem_mid, ← List.append_assoc, compactBlocks_append_replicate_none]
          dsimp only [result']
          omega
    · have hpart : part1OddInnerSpec disk i j k iterEnd result =
          part1OddInnerSpec disk' i j (k + 1) iterEnd result' := by
        rw [part1OddInnerSpec_step_keep_j disk i j k iterEnd result hlt
          (by rw [hj_getD]; exact hzero)]
        dsimp only
        rw [hi_getD, hj_getD]
      dsimp only
      rw [hpart]
      have hdisk'_i : disk'.getD i.toNat defaultItem = disk[i.toNat] := by
        rw [hdisk'_getD_lt i.toNat (by omega), hi_getD]
      have hfile_pos' : ∀ m, 2 * m ≤ j.toNat → 0 < m →
          0 < (disk'.getD (2 * m) defaultItem).2 := by
        intro m hm hm0
        by_cases hmj : 2 * m = j.toNat
        · rw [hmj, getD_set_self disk j.toNat itemJ' hj]
          dsimp only [itemJ']
          omega
        · rw [hdisk'_getD_lt (2 * m) (by omega)]
          exact hfile_pos m hm hm0
      have ih_res := ih disk' j (k + 1) result' hij (by simpa [hdisk'_len] using hj) hj_even
        (by omega) (by omega) (by rw [hdisk'_i]; exact hpos_i') hdisk'_nn hfile_pos' (by omega)
      rcases ih_res with ⟨ih_len, ih_jnn, ih_jle, ih_jeven, ih_nn, ih_lt, ih_fpos, ih_eq⟩
      have hrem_eq' : remainingExpanded disk' (i.toNat + 1) j.toNat =
          remainingExpanded disk (i.toNat + 1) (j.toNat - 1) ++
            List.replicate (disk[j.toNat].2 - 1).toNat (some (j.toNat / 2)) := by
        have hj_disk' : j.toNat < disk'.length := by simpa [hdisk'_len] using hj
        have hj_item' : (disk'[j.toNat]'hj_disk').2.toNat = (disk[j.toNat].2 - 1).toNat := by
          simp [disk', itemJ']
        have hblk : (if j.toNat % 2 = 0 then some (j.toNat / 2) else none) = some (j.toNat / 2) := by
          simp [hj_even_nat]
        by_cases hij_lt : i.toNat + 1 < j.toNat
        · rw [remainingExpanded_step_right disk' (i.toNat + 1) j.toNat hij_lt hj_disk',
            remainingExpanded_set_of_lt disk j.toNat (i.toNat + 1) (j.toNat - 1) itemJ' (by omega),
            hblk, hj_item']
        · have hij_eq : i.toNat + 1 = j.toNat := by omega
          rw [hij_eq, remainingExpanded_step_left disk' j.toNat j.toNat (Nat.le_refl _) hj_disk']
          have hgt1 : remainingExpanded disk' (j.toNat + 1) j.toNat = [] :=
            remainingExpanded_gt disk' (j.toNat + 1) j.toNat (by omega)
          have hgt2 : remainingExpanded disk j.toNat (j.toNat - 1) = [] :=
            remainingExpanded_gt disk j.toNat (j.toNat - 1) (by omega)
          rw [hblk, hj_item', hgt1, hgt2, List.append_nil, List.nil_append]
      refine ⟨by rw [ih_len, hdisk'_len], ih_jnn, ih_jle, ih_jeven, ih_nn, ?_, ih_fpos, ?_⟩
      · intro t ht
        rw [ih_lt t ht, hdisk'_getD_lt t (by omega)]
      · rw [hdisk'_i] at ih_eq
        rw [hi_getD, ih_eq, hstep_expand, hrem_eq']
        dsimp only [result']
        omega

/-- Equivalence of the `Int` outer two-pointer loop `part1LoopSpec` and flat-block
    compaction checksums (`flatChecksum`). -/
theorem part1LoopSpec_eq_flatChecksum (disk : List Item) (i j result : Int)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hj : j.toNat < disk.length) (hj_even : j % 2 = 0)
    (hlen_nn : ∀ t (ht : t < disk.length), 0 ≤ disk[t].2)
    (hfile_pos : ∀ m, 2 * m ≤ j.toNat → 0 < m → 0 < (disk.getD (2 * m) defaultItem).2)
    (hpos_eq : ∀ t, t ≤ j.toNat → (disk.getD t defaultItem).1 = (sumLens (disk.take t) : Int)) :
    part1LoopSpec disk i j result =
      result + (flatChecksum (sumLens (disk.take i.toNat))
        (compactBlocks (remainingExpanded disk i.toNat j.toNat)) : Int) := by
  induction hn : (j + 1 - i).toNat using Nat.strongRecOn generalizing disk i j result with
  | _ n ih =>
    by_cases hij : i ≤ j
    · have hi_lt : i.toNat < disk.length := by omega
      have hij_nat : i.toNat ≤ j.toNat := by omega
      have hi_getD : disk.getD i.toNat defaultItem = disk[i.toNat] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
      have hpos_i : disk[i.toNat].1 = (sumLens (disk.take i.toNat) : Int) := by
        have h := hpos_eq i.toNat hij_nat
        rwa [hi_getD] at h
      have hpos_i_nn : 0 ≤ disk[i.toNat].1 := by rw [hpos_i]; omega
      have hlen_i_nn : 0 ≤ disk[i.toNat].2 := hlen_nn i.toNat hi_lt
      have hi1_toNat : (i + 1).toNat = i.toNat + 1 := by omega
      by_cases hieven : i % 2 = 0
      · have hieven_nat : i.toNat % 2 = 0 := by omega
        rw [part1LoopSpec_step_even disk i j result hij hieven]
        dsimp only
        rw [hi_getD,
          part1EvenInnerSpec_zero_eq_rangeChecksum disk[i.toNat].1 i disk[i.toNat].2 result
            hpos_i_nn hi0 hieven hlen_i_nn]
        rw [ih ((j + 1 - (i + 1)).toNat) (by omega) disk (i + 1) j _
          (by omega) hj0 hj hj_even hlen_nn hfile_pos hpos_eq rfl]
        rw [remainingExpanded_step_left disk i.toNat j.toNat hij_nat hi_lt]
        simp only [hieven_nat, ↓reduceIte]
        have hpos_toNat : disk[i.toNat].1.toNat = sumLens (disk.take i.toNat) := by omega
        rw [compactBlocks_replicate_some, flatChecksum_replicate_some, hpos_toNat,
          hi1_toNat, sumLens_take_succ disk i.toNat hi_lt]
        omega
      · have hij_lt : i < j := by omega
        have hi_odd : i % 2 = 1 := by omega
        have hieven_nat : ¬ (i.toNat % 2 = 0) := by omega
        rw [part1LoopSpec_step_odd disk i j result hij hieven]
        dsimp only
        rw [hi_getD]
        have hinv := part1OddInnerSpec_inv disk i j 0 disk[i.toNat].2 result
          hi0 hij_lt hj hi_odd hj_even (by omega) hlen_i_nn
          (by rw [hi_getD]; exact hpos_i_nn) hlen_nn hfile_pos
        have hpos_all : ∀ t,
            ((part1OddInnerSpec disk i j 0 disk[i.toNat].2 result).1.getD t defaultItem).1 =
              (disk.getD t defaultItem).1 :=
          part1OddInnerSpec_pos_eq disk i j 0 disk[i.toNat].2 result
        generalize hres_eq : part1OddInnerSpec disk i j 0 disk[i.toNat].2 result = res at hinv hpos_all ⊢
        rcases res with ⟨resDisk, resJ, resAcc⟩
        dsimp only at hinv hpos_all ⊢
        rcases hinv with ⟨hlen_res, hj_nn', hj_le', hj_even', hlen_nn', hlt_pres, hfile_pos', heq⟩
        have hj_lt' : resJ.toNat < resDisk.length := by omega
        have hpos_eq' : ∀ t, t ≤ resJ.toNat →
            (resDisk.getD t defaultItem).1 = (sumLens (resDisk.take t) : Int) := by
          intro t ht
          have ht_take : resDisk.take t = disk.take t := by
            apply List.ext_getElem
            · simp [hlen_res]
            · intro k hk1 hk2
              simp only [List.getElem_take]
              have hk_lt : k < resJ.toNat := by simp at hk1; omega
              have hk_res : k < resDisk.length := by omega
              have hk_disk : k < disk.length := by omega
              have hgetk := hlt_pres k hk_lt
              have h1 : resDisk.getD k defaultItem = resDisk[k]'hk_res := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_res]
              have h2 : disk.getD k defaultItem = disk[k]'hk_disk := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_disk]
              rw [← h1, ← h2, hgetk]
          rw [ht_take, ← hpos_eq t (by omega)]
          exact hpos_all t
        rw [ih ((resJ + 1 - (i + 1)).toNat) (by omega) resDisk (i + 1) resJ resAcc
          (by omega) hj_nn' hj_lt' hj_even' hlen_nn' hfile_pos' hpos_eq' rfl]
        rw [hi_getD, Int.add_zero, Int.sub_zero] at heq
        have hleft : remainingExpanded disk i.toNat j.toNat =
            List.replicate disk[i.toNat].2.toNat none ++
              remainingExpanded disk (i.toNat + 1) j.toNat := by
          rw [remainingExpanded_step_left disk i.toNat j.toNat hij_nat hi_lt]
          simp [hieven_nat]
        have hpos_toNat : disk[i.toNat].1.toNat = sumLens (disk.take i.toNat) := by omega
        have hpos_end_toNat :
            (disk[i.toNat].1 + disk[i.toNat].2).toNat =
              sumLens (disk.take (i.toNat + 1)) := by
          rw [sumLens_take_succ disk i.toNat hi_lt]
          omega
        rw [hleft, ← hpos_toNat]
        rw [hpos_end_toNat] at heq
        by_cases hcont : i.toNat + 1 ≤ resJ.toNat
        · have htake_eq' : resDisk.take (i.toNat + 1) = disk.take (i.toNat + 1) := by
            apply List.ext_getElem
            · simp [hlen_res]
            · intro k hk1 hk2
              simp only [List.getElem_take]
              have hk_lt : k < resJ.toNat := by simp at hk1; omega
              have hk_res : k < resDisk.length := by omega
              have hk_disk : k < disk.length := by omega
              have hgetk := hlt_pres k hk_lt
              have h1 : resDisk.getD k defaultItem = resDisk[k]'hk_res := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_res]
              have h2 : disk.getD k defaultItem = disk[k]'hk_disk := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_disk]
              rw [← h1, ← h2, hgetk]
          rw [hi1_toNat, htake_eq']
          exact heq
        · have hgt1 : remainingExpanded resDisk (i.toNat + 1) resJ.toNat = [] :=
            remainingExpanded_gt resDisk (i.toNat + 1) resJ.toNat (by omega)
          rw [hi1_toNat, hgt1, compactBlocks_nil, flatChecksum_nil]
          rw [hgt1, compactBlocks_nil, flatChecksum_nil] at heq
          exact heq
    · rw [part1LoopSpec_exit disk i j result hij,
        remainingExpanded_gt disk i.toNat j.toNat (by omega),
        compactBlocks_nil, flatChecksum_nil]
      omega

/-- Under `ValidDisk`, the `Int` two-pointer specification `part1Spec` equals the
    high-level flat-block compaction checksum `(flatChecksum 0 (compactBlocks (expandDisk disk)) : Int)`. -/
theorem part1Spec_eq_flatChecksum (disk : List Item) (hv : ValidDisk disk) :
    part1Spec disk = (flatChecksum 0 (compactBlocks (expandDisk disk)) : Int) := by
  have hne : 0 < disk.length := hv.length_pos
  have hj0 : 0 ≤ (disk.length : Int) - 1 := hv.last_idx_nonneg
  have hj_toNat : ((disk.length : Int) - 1).toNat = disk.length - 1 := by omega
  have hj_lt : ((disk.length : Int) - 1).toNat < disk.length := by omega
  have hj_even : ((disk.length : Int) - 1) % 2 = 0 := hv.last_idx_even_int
  have hfile_pos : ∀ m, 2 * m ≤ ((disk.length : Int) - 1).toNat → 0 < m →
      0 < (disk.getD (2 * m) defaultItem).2 := by
    intro m hm hm0
    have h2m : 2 * m < disk.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2m, Option.getD_some]
    exact hv.file_len_pos m h2m hm0
  have hpos_eq : ∀ t, t ≤ ((disk.length : Int) - 1).toNat →
      (disk.getD t defaultItem).1 = (sumLens (disk.take t) : Int) := by
    intro t ht
    have ht_lt : t < disk.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
    exact hv.pos_eq_sumLens t ht_lt
  rw [part1Spec, part1LoopSpec_eq_flatChecksum disk 0 ((disk.length : Int) - 1) 0
    (by omega) hj0 hj_lt hj_even hv.len_nonneg hfile_pos hpos_eq]
  simp only [Int.toNat_zero, List.take_zero, sumLens_nil, hj_toNat,
    remainingExpanded_init disk hne, Int.zero_add]

/-! ## Section 4: Imperative-Step Loop Invariants & Transition Lemmas for `wp_loop_invariant` -/

private theorem take_set_eq_of_le (disk : List Item) (j t : Nat) (x : Item) (ht : t ≤ j) :
    (disk.set j x).take t = disk.take t := by
  apply List.ext_getElem
  · simp
  · intro r hr1 hr2
    simp only [List.getElem_take]
    have hne : j ≠ r := by simp at hr1; omega
    simp [List.getElem_set_ne hne]

private theorem natCast_mul_even_ediv_two (x m : Int)
    (hx : 0 ≤ x) (hm0 : 0 ≤ m) (hmeven : m % 2 = 0) :
    ((x.toNat * (m.toNat / 2) : Nat) : Int) = (x * m) / 2 := by
  rw [mul_even_ediv_two x m hmeven]
  have h1 : ((x.toNat : Nat) : Int) = x := by omega
  have h2 : (((m.toNat / 2 : Nat) : Int)) = m / 2 := by omega
  rw [Int.natCast_mul, h1, h2]

/-- Turnkey loop invariant for `part1`'s outer `while i <= j` loop (`wp_loop_invariant`). -/
def Part1OuterInv (origDisk disk : List Item) (i j result : Int) : Prop :=
  disk.length = origDisk.length ∧
  0 ≤ i ∧
  0 ≤ j ∧
  j.toNat < disk.length ∧
  j % 2 = 0 ∧
  (∀ t, (disk.getD t defaultItem).1 = (origDisk.getD t defaultItem).1) ∧
  (∀ t (ht : t < disk.length), 0 ≤ disk[t].2) ∧
  (∀ m, 2 * m ≤ j.toNat → 0 < m → 0 < (disk.getD (2 * m) defaultItem).2) ∧
  (∀ t, t ≤ j.toNat → (disk.getD t defaultItem).1 = (sumLens (disk.take t) : Int)) ∧
  result + (flatChecksum (sumLens (disk.take i.toNat))
      (compactBlocks (remainingExpanded disk i.toNat j.toNat)) : Int) =
    (flatChecksum 0 (compactBlocks (expandDisk origDisk)) : Int)

/-- Turnkey loop invariant for `part1`'s even-`i` (`i % 2 = 0`) inner file-checksum loop
    `for k in 0..disk[i].2 { result += ((disk[i].1 + k) * i) / 2; }`. -/
def Part1EvenInnerInv (origDisk disk : List Item) (i j k result : Int) : Prop :=
  Part1OuterInv origDisk disk i j
    (result - (rangeChecksum (disk.getD i.toNat defaultItem).1.toNat k.toNat (i.toNat / 2) : Int)) ∧
  i ≤ j ∧
  i % 2 = 0 ∧
  0 ≤ k ∧
  k ≤ (disk.getD i.toNat defaultItem).2

/-- Turnkey loop invariant for `part1`'s odd-`i` (`i % 2 = 1`) inner free-space filling loop
    `for k in 0..iterEnd { result += ((disk[i].1 + k) * j) / 2; ... }`. -/
def Part1OddInnerInv (origDisk disk : List Item) (i j k iterEnd result : Int) : Prop :=
  disk.length = origDisk.length ∧
  0 ≤ i ∧
  i < j ∧
  j.toNat < disk.length ∧
  i % 2 = 1 ∧
  j % 2 = 0 ∧
  0 ≤ k ∧
  k ≤ iterEnd ∧
  iterEnd = (disk.getD i.toNat defaultItem).2 ∧
  (∀ t, (disk.getD t defaultItem).1 = (origDisk.getD t defaultItem).1) ∧
  (∀ t (ht : t < disk.length), 0 ≤ disk[t].2) ∧
  (∀ m, 2 * m ≤ j.toNat → 0 < m → 0 < (disk.getD (2 * m) defaultItem).2) ∧
  (∀ t, t ≤ j.toNat → (disk.getD t defaultItem).1 = (sumLens (disk.take t) : Int)) ∧
  result + (flatChecksum (((disk.getD i.toNat defaultItem).1 + k).toNat)
      (compactBlocks (List.replicate (iterEnd - k).toNat none ++
        remainingExpanded disk (i.toNat + 1) j.toNat)) : Int) =
    (flatChecksum 0 (compactBlocks (expandDisk origDisk)) : Int)

/-- Entry lemma for `Part1OuterInv` at `(i := 0, j := (disk.length : Int) - 1, result := 0)`. -/
theorem part1OuterInv_init {disk : List Item} (hv : ValidDisk disk) :
    Part1OuterInv disk disk 0 ((disk.length : Int) - 1) 0 := by
  have hne : 0 < disk.length := hv.length_pos
  have hj0 : 0 ≤ (disk.length : Int) - 1 := hv.last_idx_nonneg
  have hj_toNat : ((disk.length : Int) - 1).toNat = disk.length - 1 := by omega
  refine ⟨rfl, by omega, hj0, by omega, hv.last_idx_even_int, fun _ => rfl,
    hv.len_nonneg, ?_, ?_, ?_⟩
  · intro m hm hm0
    have h2m : 2 * m < disk.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2m, Option.getD_some]
    exact hv.file_len_pos m h2m hm0
  · intro t ht
    have ht_lt : t < disk.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
    exact hv.pos_eq_sumLens t ht_lt
  · simp [hj_toNat, remainingExpanded_init disk hne]

/-- Bounds available inside the outer loop whenever `i ≤ j`. -/
theorem part1OuterInv_bounds {origDisk disk : List Item} {i j result : Int}
    (hinv : Part1OuterInv origDisk disk i j result) (hij : i ≤ j) :
    disk.length = origDisk.length ∧
    0 ≤ i ∧
    0 ≤ j ∧
    i.toNat < disk.length ∧
    j.toNat < disk.length ∧
    i < (disk.length : Int) ∧
    j < (disk.length : Int) ∧
    0 ≤ (disk.getD i.toNat defaultItem).1 ∧
    0 ≤ (disk.getD i.toNat defaultItem).2 := by
  rcases hinv with ⟨hlen, hi0, hj0, hj_lt, _, _, hlen_nn, _, hpos_eq, _⟩
  have hi_lt : i.toNat < disk.length := by omega
  have hpos_i := hpos_eq i.toNat (by omega)
  have hget : disk.getD i.toNat defaultItem = disk[i.toNat] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  refine ⟨hlen, hi0, hj0, hi_lt, hj_lt, by omega, by omega, ?_, ?_⟩
  · rw [hpos_i]; omega
  · rw [hget]; exact hlen_nn i.toNat hi_lt

/-- All item `.1` (`pos`) fields remain identical to `origDisk` under `Part1OuterInv`. -/
theorem part1OuterInv_pos_eq_orig {origDisk disk : List Item} {i j result : Int}
    (hinv : Part1OuterInv origDisk disk i j result) (t : Nat) :
    (disk.getD t defaultItem).1 = (origDisk.getD t defaultItem).1 :=
  hinv.2.2.2.2.2.1 t

/-- Connection from `Part1OuterInv` to the tail specification `part1LoopSpec`. -/
theorem part1OuterInv_part1LoopSpec_eq {origDisk disk : List Item} {i j result : Int}
    (hinv : Part1OuterInv origDisk disk i j result) :
    part1LoopSpec disk i j result =
      (flatChecksum 0 (compactBlocks (expandDisk origDisk)) : Int) := by
  rcases hinv with ⟨_, hi0, hj0, hj_lt, hj_even, _, hlen_nn, hfile_pos, hpos_eq, hsum⟩
  rw [part1LoopSpec_eq_flatChecksum disk i j result hi0 hj0 hj_lt hj_even hlen_nn hfile_pos hpos_eq]
  exact hsum

/-- Outer loop exit lemma: when `¬ (i ≤ j)` (i.e. `j < i`), `result` equals
    `(flatChecksum 0 (compactBlocks (expandDisk origDisk)) : Int)`. -/
theorem part1OuterInv_exit {origDisk disk : List Item} {i j result : Int}
    (hinv : Part1OuterInv origDisk disk i j result) (hexit : ¬ (i ≤ j)) :
    result = (flatChecksum 0 (compactBlocks (expandDisk origDisk)) : Int) := by
  have h := part1OuterInv_part1LoopSpec_eq hinv
  rwa [part1LoopSpec_exit disk i j result hexit] at h

/-- Entry lemma for `Part1EvenInnerInv` at `k = 0` when `i ≤ j` and `i % 2 = 0`. -/
theorem part1EvenInnerInv_init {origDisk disk : List Item} {i j result : Int}
    (hinv : Part1OuterInv origDisk disk i j result) (hij : i ≤ j) (heven : i % 2 = 0) :
    Part1EvenInnerInv origDisk disk i j 0 result := by
  have hb := part1OuterInv_bounds hinv hij
  refine ⟨?_, hij, heven, by omega, hb.2.2.2.2.2.2.2.2⟩
  simpa [rangeChecksum_zero] using hinv

/-- Bounds available at any point of `Part1EvenInnerInv`. -/
theorem part1EvenInnerInv_bounds {origDisk disk : List Item} {i j k result : Int}
    (hinv : Part1EvenInnerInv origDisk disk i j k result) :
    0 ≤ i ∧
    i.toNat < disk.length ∧
    i < (disk.length : Int) ∧
    0 ≤ k ∧
    k ≤ (disk.getD i.toNat defaultItem).2 ∧
    0 ≤ (disk.getD i.toNat defaultItem).1 := by
  rcases hinv with ⟨houter, hij, _, hk0, hke⟩
  have hb := part1OuterInv_bounds houter hij
  exact ⟨hb.2.1, hb.2.2.2.1, hb.2.2.2.2.2.1, hk0, hke, hb.2.2.2.2.2.2.2.1⟩

/-- Step lemma for the even-`i` inner loop (`result += ((disk[i].1 + k) * i) / 2`, `k += 1`). -/
theorem part1EvenInnerInv_step {origDisk disk : List Item} {i j k result : Int}
    (hinv : Part1EvenInnerInv origDisk disk i j k result)
    {hi_lt : i.toNat < disk.length}
    (hk : k < (disk[i.toNat]'hi_lt).2) :
    Part1EvenInnerInv origDisk disk i j (k + 1)
      (result + ((disk[i.toNat]'hi_lt).1 + k) * i / 2) := by
  have hb := part1EvenInnerInv_bounds hinv
  rcases hinv with ⟨houter, hij, heven, hk0, _⟩
  have hi0 : 0 ≤ i := hb.1
  have hget : disk.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  have hpos_nn : 0 ≤ (disk[i.toNat]'hi_lt).1 := by rw [← hget]; exact hb.2.2.2.2.2
  refine ⟨?_, hij, heven, by omega, by rw [hget]; omega⟩
  rw [hget] at houter ⊢
  have hk_succ : (k + 1).toNat = k.toNat + 1 := by omega
  have hr : rangeChecksum (disk[i.toNat]'hi_lt).1.toNat (k + 1).toNat (i.toNat / 2) =
      rangeChecksum (disk[i.toNat]'hi_lt).1.toNat k.toNat (i.toNat / 2) +
        ((disk[i.toNat]'hi_lt).1.toNat + k.toNat) * (i.toNat / 2) := by
    rw [hk_succ, rangeChecksum_add]
    simp [rangeChecksum]
  have hpk_toNat : (disk[i.toNat]'hi_lt).1.toNat + k.toNat =
      ((disk[i.toNat]'hi_lt).1 + k).toNat := by omega
  have hterm :
      ((((disk[i.toNat]'hi_lt).1.toNat + k.toNat) * (i.toNat / 2) : Nat) : Int) =
        ((disk[i.toNat]'hi_lt).1 + k) * i / 2 := by
    rw [hpk_toNat]
    exact natCast_mul_even_ediv_two ((disk[i.toNat]'hi_lt).1 + k) i (by omega) hi0 heven
  have hsub_eq :
      result + ((disk[i.toNat]'hi_lt).1 + k) * i / 2 -
        (rangeChecksum (disk[i.toNat]'hi_lt).1.toNat (k + 1).toNat (i.toNat / 2) : Int) =
      result - (rangeChecksum (disk[i.toNat]'hi_lt).1.toNat k.toNat (i.toNat / 2) : Int) := by
    rw [hr, Int.natCast_add, hterm]
    omega
  simpa [hsub_eq] using houter

/-- Variant of `part1EvenInnerInv_step` when `i / 2` is pre-divided (`(pos + k) * (i / 2)`). -/
theorem part1EvenInnerInv_step_div {origDisk disk : List Item} {i j k result : Int}
    (hinv : Part1EvenInnerInv origDisk disk i j k result)
    {hi_lt : i.toNat < disk.length}
    (hk : k < (disk[i.toNat]'hi_lt).2) :
    Part1EvenInnerInv origDisk disk i j (k + 1)
      (result + ((disk[i.toNat]'hi_lt).1 + k) * (i / 2)) := by
  rw [← mul_even_ediv_two ((disk[i.toNat]'hi_lt).1 + k) i hinv.2.2.1]
  exact part1EvenInnerInv_step hinv hk

/-- Exit lemma for the even-`i` inner loop: once `¬ (k < disk[i].2)`, incrementing `i` to `i + 1`
    re-establishes `Part1OuterInv origDisk disk (i + 1) j result`. -/
theorem part1EvenInnerInv_exit {origDisk disk : List Item} {i j k result : Int}
    (hinv : Part1EvenInnerInv origDisk disk i j k result)
    {hi_lt : i.toNat < disk.length}
    (hexit : ¬ (k < (disk[i.toNat]'hi_lt).2)) :
    Part1OuterInv origDisk disk (i + 1) j result := by
  rcases hinv with ⟨houter, hij, heven, hk0, hke⟩
  have hget : disk.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  rw [hget] at hke houter
  have hkeq : k = (disk[i.toNat]'hi_lt).2 := by omega
  subst hkeq
  rcases houter with ⟨hlen, hi0, hj0, hj_lt, hj_even, hpos_orig, hlen_nn, hfile_pos, hpos_eq, hsum⟩
  refine ⟨hlen, by omega, hj0, hj_lt, hj_even, hpos_orig, hlen_nn, hfile_pos, hpos_eq, ?_⟩
  have hij_nat : i.toNat ≤ j.toNat := by omega
  have hieven_nat : i.toNat % 2 = 0 := by omega
  have hi1_toNat : (i + 1).toNat = i.toNat + 1 := by omega
  have hpos_i : (disk[i.toNat]'hi_lt).1 = (sumLens (disk.take i.toNat) : Int) := by
    have h := hpos_eq i.toNat hij_nat
    rwa [hget] at h
  have hpos_toNat : (disk[i.toNat]'hi_lt).1.toNat = sumLens (disk.take i.toNat) := by omega
  rw [remainingExpanded_step_left disk i.toNat j.toNat hij_nat hi_lt] at hsum
  simp only [hieven_nat, ↓reduceIte] at hsum
  rw [compactBlocks_replicate_some, flatChecksum_replicate_some, ← hpos_toNat] at hsum
  rw [hi1_toNat, sumLens_take_succ disk i.toNat hi_lt, ← hpos_toNat]
  omega

/-- Entry lemma for `Part1OddInnerInv` at `(k := 0, iterEnd := disk[i].2)` when `i ≤ j`
    and `i % 2 ≠ 0` (equivalently `i % 2 = 1`). -/
theorem part1OddInnerInv_init {origDisk disk : List Item} {i j result : Int}
    (hinv : Part1OuterInv origDisk disk i j result)
    (hij : i ≤ j) (hodd : i % 2 ≠ 0)
    {hi_lt : i.toNat < disk.length} :
    Part1OddInnerInv origDisk disk i j 0 ((disk[i.toNat]'hi_lt).2) result := by
  have hget : disk.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  rcases hinv with ⟨hlen, hi0, hj0, hj_lt, hj_even, hpos_orig, hlen_nn, hfile_pos, hpos_eq, hsum⟩
  have hi_odd : i % 2 = 1 := by omega
  have hij_lt : i < j := by omega
  have hij_nat : i.toNat ≤ j.toNat := by omega
  have hieven_nat : ¬ (i.toNat % 2 = 0) := by omega
  have hpos_i : (disk[i.toNat]'hi_lt).1 = (sumLens (disk.take i.toNat) : Int) := by
    have h := hpos_eq i.toNat hij_nat
    rwa [hget] at h
  have hpos_toNat : (disk[i.toNat]'hi_lt).1.toNat = sumLens (disk.take i.toNat) := by omega
  refine ⟨hlen, hi0, hij_lt, hj_lt, hi_odd, hj_even, by omega, hlen_nn i.toNat hi_lt,
    (congrArg Prod.snd hget).symm, hpos_orig, hlen_nn, hfile_pos, hpos_eq, ?_⟩
  rw [hget, Int.add_zero, Int.sub_zero, hpos_toNat]
  rw [remainingExpanded_step_left disk i.toNat j.toNat hij_nat hi_lt] at hsum
  simpa [hieven_nat] using hsum

/-- Bounds available at any point of `Part1OddInnerInv` (including `2 ≤ j` and `0 < disk[j].2`). -/
theorem part1OddInnerInv_bounds {origDisk disk : List Item} {i j k iterEnd result : Int}
    (hinv : Part1OddInnerInv origDisk disk i j k iterEnd result) :
    disk.length = origDisk.length ∧
    0 ≤ i ∧
    i < j ∧
    2 ≤ j ∧
    i.toNat < disk.length ∧
    j.toNat < disk.length ∧
    i < (disk.length : Int) ∧
    j < (disk.length : Int) ∧
    0 ≤ k ∧
    k ≤ iterEnd ∧
    iterEnd = (disk.getD i.toNat defaultItem).2 ∧
    0 ≤ (disk.getD i.toNat defaultItem).1 ∧
    0 < (disk.getD j.toNat defaultItem).2 := by
  rcases hinv with
    ⟨hlen, hi0, hij_lt, hj_lt, hi_odd, hj_even, hk0, hke, hend, _, _, hfile_pos, hpos_eq, _⟩
  have hi_lt : i.toNat < disk.length := by omega
  have hj_ge2 : 2 ≤ j := by omega
  have hpos_i := hpos_eq i.toNat (by omega)
  have hj_pos : 0 < (disk.getD j.toNat defaultItem).2 := by
    have hm : 0 < j.toNat / 2 := by omega
    have h2m : 2 * (j.toNat / 2) = j.toNat := by omega
    have h := hfile_pos (j.toNat / 2) (by omega) hm
    rwa [h2m] at h
  exact ⟨hlen, hi0, hij_lt, hj_ge2, hi_lt, hj_lt, by omega, by omega, hk0, hke,
    hend, by rw [hpos_i]; omega, hj_pos⟩

/-- All item `.1` (`pos`) fields remain identical to `origDisk` throughout `Part1OddInnerInv`. -/
theorem part1OddInnerInv_pos_eq_orig {origDisk disk : List Item} {i j k iterEnd result : Int}
    (hinv : Part1OddInnerInv origDisk disk i j k iterEnd result) (t : Nat) :
    (disk.getD t defaultItem).1 = (origDisk.getD t defaultItem).1 :=
  hinv.2.2.2.2.2.2.2.2.2.1 t

/-- Normal exit of the odd-`i` inner loop (`¬ (k < iterEnd)`): incrementing `i` to `i + 1`
    re-establishes `Part1OuterInv origDisk disk (i + 1) j result`. -/
theorem part1OddInnerInv_exit_normal {origDisk disk : List Item} {i j k iterEnd result : Int}
    (hinv : Part1OddInnerInv origDisk disk i j k iterEnd result)
    (hexit : ¬ (k < iterEnd)) :
    Part1OuterInv origDisk disk (i + 1) j result := by
  have hb := part1OddInnerInv_bounds hinv
  have hi_lt : i.toNat < disk.length := hb.2.2.2.2.1
  rcases hinv with
    ⟨hlen, hi0, hij_lt, hj_lt, _, hj_even, _, hke, hend, hpos_orig, hlen_nn, hfile_pos, hpos_eq, hsum⟩
  have hget_i : disk.getD i.toNat defaultItem = disk[i.toNat] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  rw [hget_i] at hend hsum
  have hkeq : k = disk[i.toNat].2 := by omega
  subst hend
  subst hkeq
  refine ⟨hlen, by omega, by omega, hj_lt, hj_even, hpos_orig, hlen_nn, hfile_pos, hpos_eq, ?_⟩
  have hi1_toNat : (i + 1).toNat = i.toNat + 1 := by omega
  have hpos_i : disk[i.toNat].1 = (sumLens (disk.take i.toNat) : Int) := by
    have h := hpos_eq i.toNat (by omega)
    rwa [hget_i] at h
  have hlen_i_nn := hlen_nn i.toNat hi_lt
  have hsub0 : (disk[i.toNat].2 - disk[i.toNat].2).toNat = 0 := by omega
  have hpos_next :
      (disk[i.toNat].1 + disk[i.toNat].2).toNat = sumLens (disk.take (i.toNat + 1)) := by
    rw [sumLens_take_succ disk i.toNat hi_lt, hpos_i]
    omega
  rw [hsub0, List.replicate_zero, List.nil_append, hpos_next] at hsum
  simpa [hi1_toNat] using hsum

/-- Step lemma for the odd-`i` inner loop when `k < iterEnd` and `disk[j].2 - 1 ≠ 0`
    (`j` stays unchanged, `k` advances to `k + 1`). -/
theorem part1OddInnerInv_step_keep_j {origDisk disk : List Item} {i j k iterEnd result : Int}
    (hinv : Part1OddInnerInv origDisk disk i j k iterEnd result)
    (hk : k < iterEnd)
    {hi_lt : i.toNat < disk.length} {hj_lt : j.toNat < disk.length}
    (hnz : (disk[j.toNat]'hj_lt).2 - 1 ≠ 0) :
    let itemJ := disk[j.toNat]'hj_lt
    let disk' := disk.set j.toNat (itemJ.1, itemJ.2 - 1)
    let result' := result + ((disk[i.toNat]'hi_lt).1 + k) * j / 2
    Part1OddInnerInv origDisk disk' i j (k + 1) iterEnd result' := by
  have hb := part1OddInnerInv_bounds hinv
  have hget_j : disk.getD j.toNat defaultItem = disk[j.toNat]'hj_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  have hj_pos : 0 < (disk[j.toNat]'hj_lt).2 := by
    have h := hb.2.2.2.2.2.2.2.2.2.2.2.2
    rwa [hget_j] at h
  rcases hinv with
    ⟨hlen, hi0, hij_lt, _, hi_odd, hj_even, hk0, _, hend, hpos_orig, hlen_nn, hfile_pos, hpos_eq, hsum⟩
  have hget_i : disk.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  let itemJ' : Item := ((disk[j.toNat]'hj_lt).1, (disk[j.toNat]'hj_lt).2 - 1)
  let disk' := disk.set j.toNat itemJ'
  have hdisk'_len : disk'.length = disk.length := by simp [disk']
  have hj_lt' : j.toNat < disk'.length := by simpa [hdisk'_len] using hj_lt
  have hget_i' : disk'.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    rw [getD_set_ne disk j.toNat i.toNat itemJ' (by omega), hget_i]
  have hpos_orig' : ∀ t, (disk'.getD t defaultItem).1 = (origDisk.getD t defaultItem).1 :=
    fun t => (getD_set_fst_eq disk j.toNat t itemJ' (by rw [hget_j])).trans (hpos_orig t)
  have hdisk'_nn : ∀ t (ht : t < disk'.length), 0 ≤ disk'[t].2 := by
    intro t ht
    by_cases htj : j.toNat = t
    · subst htj; simp [disk', itemJ']; omega
    · simp [disk', List.getElem_set_ne htj, hlen_nn t (by simpa [hdisk'_len] using ht)]
  have hfile_pos' : ∀ m, 2 * m ≤ j.toNat → 0 < m →
      0 < (disk'.getD (2 * m) defaultItem).2 := by
    intro m hm hm0
    by_cases hmj : 2 * m = j.toNat
    · rw [hmj, getD_set_self disk j.toNat itemJ' hj_lt]; dsimp only [itemJ']; omega
    · rw [getD_set_ne disk j.toNat (2 * m) itemJ' (Ne.symm hmj)]; exact hfile_pos m hm hm0
  have hpos_eq' : ∀ t, t ≤ j.toNat →
      (disk'.getD t defaultItem).1 = (sumLens (disk'.take t) : Int) := by
    intro t ht
    rw [take_set_eq_of_le disk j.toNat t itemJ' ht, ← hpos_eq t ht]
    exact getD_set_fst_eq disk j.toNat t itemJ' (by rw [hget_j])
  dsimp only
  refine ⟨by rw [hdisk'_len, hlen], hi0, hij_lt, hj_lt', hi_odd, hj_even, by omega, by omega,
    by rw [hget_i', ← hget_i]; exact hend, hpos_orig', hdisk'_nn, hfile_pos', hpos_eq', ?_⟩
  rw [hget_i']
  rw [hget_i] at hsum
  have hj_even_nat : j.toNat % 2 = 0 := by omega
  have hrem_eq : (iterEnd - k).toNat = (iterEnd - (k + 1)).toNat + 1 := by omega
  have hrep : List.replicate (iterEnd - k).toNat (none : Option Nat) =
      (none : Option Nat) :: List.replicate (iterEnd - (k + 1)).toNat (none : Option Nat) := by
    rw [hrem_eq, List.replicate_succ]
  have hj_len_eq : (disk[j.toNat]'hj_lt).2.toNat = ((disk[j.toNat]'hj_lt).2 - 1).toNat + 1 := by
    omega
  have hright : remainingExpanded disk (i.toNat + 1) j.toNat =
      remainingExpanded disk' (i.toNat + 1) j.toNat ++ [some (j.toNat / 2)] := by
    have hj_item' : (disk'[j.toNat]'hj_lt').2.toNat = ((disk[j.toNat]'hj_lt).2 - 1).toNat := by
      simp [disk', itemJ']
    have hblk : (if j.toNat % 2 = 0 then some (j.toNat / 2) else none) = some (j.toNat / 2) := by
      simp [hj_even_nat]
    by_cases hij1 : i.toNat + 1 < j.toNat
    · rw [remainingExpanded_step_right disk (i.toNat + 1) j.toNat hij1 hj_lt,
        remainingExpanded_step_right disk' (i.toNat + 1) j.toNat hij1 hj_lt',
        remainingExpanded_set_of_lt disk j.toNat (i.toNat + 1) (j.toNat - 1) itemJ' (by omega),
        hblk, hj_item', hj_len_eq, List.replicate_succ', List.append_assoc]
    · have hij_eq : i.toNat + 1 = j.toNat := by omega
      rw [hij_eq,
        remainingExpanded_step_left disk j.toNat j.toNat (Nat.le_refl _) hj_lt,
        remainingExpanded_step_left disk' j.toNat j.toNat (Nat.le_refl _) hj_lt',
        remainingExpanded_gt disk (j.toNat + 1) j.toNat (by omega),
        remainingExpanded_gt disk' (j.toNat + 1) j.toNat (by omega),
        List.append_nil, List.append_nil, hblk, hj_item', hj_len_eq, List.replicate_succ']
  rw [hrep, List.cons_append, hright, ← List.append_assoc,
    compactBlocks_cons_none_append_some, flatChecksum_cons_some] at hsum
  have hpos_i_nn : 0 ≤ (disk[i.toNat]'hi_lt).1 := by
    have h := hpos_eq i.toNat (by omega); rw [hget_i] at h; rw [h]; omega
  have hpos_succ : ((disk[i.toNat]'hi_lt).1 + k).toNat + 1 =
      ((disk[i.toNat]'hi_lt).1 + (k + 1)).toNat := by omega
  have hdiv_eq :=
    natCast_mul_even_ediv_two ((disk[i.toNat]'hi_lt).1 + k) j (by omega) (by omega) hj_even
  rw [hpos_succ, Int.natCast_add, hdiv_eq] at hsum
  dsimp only [disk', itemJ'] at hsum
  omega

/-- Step lemma for the odd-`i` inner loop when `k < iterEnd`, `disk[j].2 - 1 = 0`,
    and `¬ (i > j - 2)` (`j` steps to `j - 2` and the inner loop continues to `k + 1`). -/
theorem part1OddInnerInv_step_dec_j_continue {origDisk disk : List Item} {i j k iterEnd result : Int}
    (hinv : Part1OddInnerInv origDisk disk i j k iterEnd result)
    (hk : k < iterEnd)
    {hi_lt : i.toNat < disk.length} {hj_lt : j.toNat < disk.length}
    (hz : (disk[j.toNat]'hj_lt).2 - 1 = 0)
    (hle : ¬ (i > j - 2)) :
    let itemJ := disk[j.toNat]'hj_lt
    let disk' := disk.set j.toNat (itemJ.1, itemJ.2 - 1)
    let result' := result + ((disk[i.toNat]'hi_lt).1 + k) * j / 2
    Part1OddInnerInv origDisk disk' i (j - 2) (k + 1) iterEnd result' := by
  rcases hinv with
    ⟨hlen, hi0, hij_lt, _, hi_odd, hj_even, hk0, _, hend, hpos_orig, hlen_nn, hfile_pos, hpos_eq, hsum⟩
  have hget_i : disk.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  have hget_j : disk.getD j.toNat defaultItem = disk[j.toNat]'hj_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  let itemJ' : Item := ((disk[j.toNat]'hj_lt).1, (disk[j.toNat]'hj_lt).2 - 1)
  let disk' := disk.set j.toNat itemJ'
  have hij'_lt : i < j - 2 := by omega
  have hj'_even : (j - 2) % 2 = 0 := by omega
  have hdisk'_len : disk'.length = disk.length := by simp [disk']
  have hj'_lt : (j - 2).toNat < disk'.length := by rw [hdisk'_len]; omega
  have hget_i' : disk'.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    rw [getD_set_ne disk j.toNat i.toNat itemJ' (by omega), hget_i]
  have hpos_orig' : ∀ t, (disk'.getD t defaultItem).1 = (origDisk.getD t defaultItem).1 :=
    fun t => (getD_set_fst_eq disk j.toNat t itemJ' (by rw [hget_j])).trans (hpos_orig t)
  have hdisk'_nn : ∀ t (ht : t < disk'.length), 0 ≤ disk'[t].2 := by
    intro t ht
    by_cases htj : j.toNat = t
    · subst htj; simp [disk', itemJ']; omega
    · simp [disk', List.getElem_set_ne htj, hlen_nn t (by simpa [hdisk'_len] using ht)]
  have hfile_pos' : ∀ m, 2 * m ≤ (j - 2).toNat → 0 < m →
      0 < (disk'.getD (2 * m) defaultItem).2 := by
    intro m hm hm0
    rw [getD_set_ne disk j.toNat (2 * m) itemJ' (by omega)]
    exact hfile_pos m (by omega) hm0
  have hpos_eq' : ∀ t, t ≤ (j - 2).toNat →
      (disk'.getD t defaultItem).1 = (sumLens (disk'.take t) : Int) := by
    intro t ht
    rw [take_set_eq_of_le disk j.toNat t itemJ' (by omega),
      ← hpos_eq t (by omega), getD_set_ne disk j.toNat t itemJ' (by omega)]
  dsimp only
  refine ⟨by rw [hdisk'_len, hlen], hi0, hij'_lt, hj'_lt, hi_odd, hj'_even, by omega, by omega,
    by rw [hget_i', ← hget_i]; exact hend, hpos_orig', hdisk'_nn, hfile_pos', hpos_eq', ?_⟩
  rw [hget_i']
  rw [hget_i] at hsum
  have hj_even_nat : j.toNat % 2 = 0 := by omega
  have hrem_eq : (iterEnd - k).toNat = (iterEnd - (k + 1)).toNat + 1 := by omega
  have hrep : List.replicate (iterEnd - k).toNat (none : Option Nat) =
      (none : Option Nat) :: List.replicate (iterEnd - (k + 1)).toNat (none : Option Nat) := by
    rw [hrem_eq, List.replicate_succ]
  have hj_len1 : (disk[j.toNat]'hj_lt).2.toNat = 1 := by omega
  have hij1_lt : i.toNat + 1 < j.toNat := by omega
  have hij1_lt_j1 : i.toNat + 1 < j.toNat - 1 := by omega
  have hj1_odd : ¬ ((j.toNat - 1) % 2 = 0) := by omega
  have hj2_eq : j.toNat - 1 - 1 = (j - 2).toNat := by omega
  have hright : remainingExpanded disk (i.toNat + 1) j.toNat =
      (remainingExpanded disk' (i.toNat + 1) (j - 2).toNat ++
        List.replicate disk[j.toNat - 1].2.toNat none) ++ [some (j.toNat / 2)] := by
    rw [remainingExpanded_step_right disk (i.toNat + 1) j.toNat hij1_lt hj_lt,
      remainingExpanded_step_right disk (i.toNat + 1) (j.toNat - 1) hij1_lt_j1 (by omega)]
    simp only [hj_even_nat, hj_len1, ↓reduceIte, List.replicate_one, hj1_odd, hj2_eq]
    rw [remainingExpanded_set_of_lt disk j.toNat (i.toNat + 1) (j - 2).toNat itemJ' (by omega)]
  rw [hrep, List.cons_append, hright, ← List.append_assoc,
    compactBlocks_cons_none_append_some, flatChecksum_cons_some,
    ← List.append_assoc, compactBlocks_append_replicate_none] at hsum
  have hpos_i_nn : 0 ≤ (disk[i.toNat]'hi_lt).1 := by
    have h := hpos_eq i.toNat (by omega); rw [hget_i] at h; rw [h]; omega
  have hpos_succ : ((disk[i.toNat]'hi_lt).1 + k).toNat + 1 =
      ((disk[i.toNat]'hi_lt).1 + (k + 1)).toNat := by omega
  have hdiv_eq :=
    natCast_mul_even_ediv_two ((disk[i.toNat]'hi_lt).1 + k) j (by omega) (by omega) hj_even
  rw [hpos_succ, Int.natCast_add, hdiv_eq] at hsum
  dsimp only [disk', itemJ'] at hsum
  omega

/-- Early-`break` lemma for the odd-`i` inner loop when `k < iterEnd`, `disk[j].2 - 1 = 0`,
    and `i > j - 2`: `j` steps to `j - 2`, `break` exits the inner loop, `i` steps to `i + 1`,
    re-establishing `Part1OuterInv` AND already reaching the final checksum! -/
theorem part1OddInnerInv_step_dec_j_break {origDisk disk : List Item} {i j k iterEnd result : Int}
    (hinv : Part1OddInnerInv origDisk disk i j k iterEnd result)
    (hk : k < iterEnd)
    {hi_lt : i.toNat < disk.length} {hj_lt : j.toNat < disk.length}
    (hz : (disk[j.toNat]'hj_lt).2 - 1 = 0)
    (hgt : i > j - 2) :
    let itemJ := disk[j.toNat]'hj_lt
    let disk' := disk.set j.toNat (itemJ.1, itemJ.2 - 1)
    let result' := result + ((disk[i.toNat]'hi_lt).1 + k) * j / 2
    Part1OuterInv origDisk disk' (i + 1) (j - 2) result' ∧
    result' = (flatChecksum 0 (compactBlocks (expandDisk origDisk)) : Int) := by
  rcases hinv with
    ⟨hlen, hi0, hij_lt, _, hi_odd, hj_even, hk0, _, _, hpos_orig, hlen_nn, hfile_pos, hpos_eq, hsum⟩
  have hj_ge2 : 2 ≤ j := by omega
  have hget_i : disk.getD i.toNat defaultItem = disk[i.toNat]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  have hget_j : disk.getD j.toNat defaultItem = disk[j.toNat]'hj_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  let itemJ' : Item := ((disk[j.toNat]'hj_lt).1, (disk[j.toNat]'hj_lt).2 - 1)
  let disk' := disk.set j.toNat itemJ'
  let result' := result + ((disk[i.toNat]'hi_lt).1 + k) * j / 2
  have hj'_nn : 0 ≤ j - 2 := by omega
  have hj'_even : (j - 2) % 2 = 0 := by omega
  have hij_eq : i + 1 = j := by omega
  have hdisk'_len : disk'.length = disk.length := by simp [disk']
  have hj'_lt : (j - 2).toNat < disk'.length := by rw [hdisk'_len]; omega
  have hpos_orig' : ∀ t, (disk'.getD t defaultItem).1 = (origDisk.getD t defaultItem).1 :=
    fun t => (getD_set_fst_eq disk j.toNat t itemJ' (by rw [hget_j])).trans (hpos_orig t)
  have hdisk'_nn : ∀ t (ht : t < disk'.length), 0 ≤ disk'[t].2 := by
    intro t ht
    by_cases htj : j.toNat = t
    · subst htj; simp [disk', itemJ']; omega
    · simp [disk', List.getElem_set_ne htj, hlen_nn t (by simpa [hdisk'_len] using ht)]
  have hfile_pos' : ∀ m, 2 * m ≤ (j - 2).toNat → 0 < m →
      0 < (disk'.getD (2 * m) defaultItem).2 := by
    intro m hm hm0
    rw [getD_set_ne disk j.toNat (2 * m) itemJ' (by omega)]
    exact hfile_pos m (by omega) hm0
  have hpos_eq' : ∀ t, t ≤ (j - 2).toNat →
      (disk'.getD t defaultItem).1 = (sumLens (disk'.take t) : Int) := by
    intro t ht
    rw [take_set_eq_of_le disk j.toNat t itemJ' (by omega),
      ← hpos_eq t (by omega), getD_set_ne disk j.toNat t itemJ' (by omega)]
  have hres_eq : result' = (flatChecksum 0 (compactBlocks (expandDisk origDisk)) : Int) := by
    rw [hget_i] at hsum
    have hj_even_nat : j.toNat % 2 = 0 := by omega
    have hrem_eq : (iterEnd - k).toNat = (iterEnd - (k + 1)).toNat + 1 := by omega
    have hrep : List.replicate (iterEnd - k).toNat (none : Option Nat) =
        (none : Option Nat) :: List.replicate (iterEnd - (k + 1)).toNat (none : Option Nat) := by
      rw [hrem_eq, List.replicate_succ]
    have hj_len1 : (disk[j.toNat]'hj_lt).2.toNat = 1 := by omega
    have hij_nat_eq : i.toNat + 1 = j.toNat := by omega
    have hright : remainingExpanded disk (i.toNat + 1) j.toNat = [] ++ [some (j.toNat / 2)] := by
      rw [hij_nat_eq, remainingExpanded_step_left disk j.toNat j.toNat (Nat.le_refl _) hj_lt,
        remainingExpanded_gt disk (j.toNat + 1) j.toNat (by omega), List.append_nil]
      simp [hj_even_nat, hj_len1]
    rw [hrep, List.cons_append, hright, ← List.append_assoc,
      compactBlocks_cons_none_append_some, flatChecksum_cons_some, List.append_nil,
      compactBlocks_replicate_none, flatChecksum_nil, Nat.add_zero] at hsum
    have hpos_i_nn : 0 ≤ (disk[i.toNat]'hi_lt).1 := by
      have h := hpos_eq i.toNat (by omega); rw [hget_i] at h; rw [h]; omega
    have hdiv_eq :=
      natCast_mul_even_ediv_two ((disk[i.toNat]'hi_lt).1 + k) j (by omega) (by omega) hj_even
    rw [hdiv_eq] at hsum
    dsimp only [result']
    omega
  dsimp only
  refine ⟨⟨by rw [hdisk'_len, hlen], by omega, hj'_nn, hj'_lt, hj'_even,
    hpos_orig', hdisk'_nn, hfile_pos', hpos_eq', ?_⟩, hres_eq⟩
  have hgt_rem : remainingExpanded disk' (i + 1).toNat (j - 2).toNat = [] :=
    remainingExpanded_gt disk' (i + 1).toNat (j - 2).toNat (by omega)
  rw [hgt_rem, compactBlocks_nil, flatChecksum_nil]
  omega

/-! ## Section 5: Canonical AoC 2024 Day 09 Worked Example (`"2333133121414131402"`) -/

/-- Run lengths from the AoC 2024 Day 09 worked example `"2333133121414131402"` (`19` digits). -/
def exampleLengths2024Day09 : List Int :=
  [2, 3, 3, 3, 1, 3, 3, 1, 2, 1, 4, 1, 4, 1, 3, 1, 4, 0, 2]

/-- Canonical 19-item `List Item` for the AoC 2024 Day 09 worked example `"2333133121414131402"`. -/
def exampleDisk2024Day09 : List Item :=
  [ (0, 2), (2, 3), (5, 3), (8, 3), (11, 1),
    (12, 3), (15, 3), (18, 1), (19, 2), (21, 1),
    (22, 4), (26, 1), (27, 4), (31, 1), (32, 3),
    (35, 1), (36, 4), (40, 0), (40, 2) ]

theorem exampleDisk2024Day09_eq_build :
    exampleDisk2024Day09 = buildDiskFromLengths exampleLengths2024Day09 := rfl

theorem exampleDisk2024Day09_length :
    exampleDisk2024Day09.length = 19 := rfl

theorem exampleDisk2024Day09_valid :
    ValidDisk exampleDisk2024Day09 :=
  validDisk_of_checkValidDisk exampleDisk2024Day09 rfl

theorem exampleDisk2024Day09_flatChecksum_nat :
    flatChecksum 0 (compactBlocks (expandDisk exampleDisk2024Day09)) = 1928 := by
  rw [compactBlocks_eq_fuel 42 _ (by decide)]
  rfl

theorem exampleDisk2024Day09_flatChecksum :
    (flatChecksum 0 (compactBlocks (expandDisk exampleDisk2024Day09)) : Int) = 1928 := by
  rw [exampleDisk2024Day09_flatChecksum_nat]
  rfl

theorem exampleDisk2024Day09_part1Spec :
    part1Spec exampleDisk2024Day09 = 1928 := by
  rw [part1Spec_eq_flatChecksum exampleDisk2024Day09 exampleDisk2024Day09_valid]
  exact exampleDisk2024Day09_flatChecksum

end LeanDev.LLBC.Aoc2024Day09
