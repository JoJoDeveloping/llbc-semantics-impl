import LeanDev.Examples.Aoc.Aoc2018Day03Part2Spec

/-!
# Pure Mathematical Specification & Sweep-Line Invariants for AoC 2018 Day 03 Part 1 (`part1`)

Pure mathematical specification, 2D integer-lattice coverage area characterization, and
sweep-line / sorted-`Vec` `BTreeMap` / insertion-sort loop-invariant library for
Advent of Code 2018 Day 03 Part 1 (`namespace LeanDev.LLBC.Aoc2018Day03`):

1. **Core-Lean-4 Integer Ranges (`intRange`)**:
   `intRange lo hi` (`[lo, hi)`), length, membership, `Nodup`, interval splitting (`intRange_split`),
   and filter-count lemmas (`count_intRange_const_true`, `count_intRange_const_false`,
   `count_intRange_split`).
2. **2D Integer-Lattice Coverage & Bounding-Box-Independent `overlapArea`**:
   `coverCount`, `overlapColCount`, `overlapCellsInBox`, `rect_step`, `rect_tail_zero`,
   `rectsBBox`, `overlapArea`, and full bounding-box independence (`overlapCellsInBox_eq_overlapArea`).
3. **Sweep-Line Events & In-Place Insertion Sort (`SortOuterInv`, `SortInnerInv`)**:
   `Event`, `mkRectEvents`, `mkEvents`, event-construction loop invariants, and adjacent-swap
   insertion-sort outer/inner loop invariants (`SortOuterInv`, `SortInnerInv`).
4. **Sorted-`Vec<Int × Int>` `BTreeMap` Invariants (`BTreeSorted`, `sumVals`, `diffEval`)**:
   Turnkey specifications and shift/search loop invariants for `btree_find_pos`,
   `btree_insert_zero_at`, `btree_entry_or_default` update, and `btree_remove`.
5. **Sweep-Line Loop Invariants (`overlapSliceLen`, `Part1ColEventsInv`, `Part1ColIterInv`, `Part1OuterInv`)**:
   `overlapSliceAux`, `overlapSliceLen_eq_overlapColCount`, `eventDelta`, `eventsSum`,
   `eventsSum_mkEvents_filter`, `take_eq_filter_of_sorted`, `coverCount_const_between`,
   and turnkey init/step/exit theorems establishing `total = overlapArea rects`.
6. **Canonical Worked Example (`exampleRects → 4`)**:
   `exampleEvents`, `overlapArea_exampleRects`, and `overlapCellsInBox_exampleRects_8x8`.
-/

namespace LeanDev.LLBC.Aoc2018Day03

/-! ## 1. Core-Lean-4 Half-Open Integer Ranges (`intRange`) -/

/-- Half-open integer range `[lo, hi)` represented as a strictly increasing `List Int`. -/
def intRange (lo hi : Int) : List Int :=
  (List.range (hi - lo).toNat).map (fun (k : Nat) => lo + (k : Int))

theorem intRange_eq_nil_of_ge {lo hi : Int} (h : hi ≤ lo) : intRange lo hi = [] := by
  have h0 : (hi - lo).toNat = 0 := by omega
  simp [intRange, h0]

@[simp] theorem intRange_self (x : Int) : intRange x x = [] := intRange_eq_nil_of_ge (Int.le_refl x)
@[simp] theorem intRange_length (lo hi : Int) : (intRange lo hi).length = (hi - lo).toNat := by
  simp [intRange]

theorem mem_intRange_iff (lo hi x : Int) : x ∈ intRange lo hi ↔ lo ≤ x ∧ x < hi := by
  simp only [intRange, List.mem_map, List.mem_range]
  exact ⟨fun ⟨k, hk, h⟩ => by omega, fun ⟨hlo, hhi⟩ => ⟨(x - lo).toNat, by omega, by omega⟩⟩

theorem intRange_pairwise_lt (lo hi : Int) : (intRange lo hi).Pairwise (· < ·) := by
  unfold intRange; rw [List.pairwise_map]; exact List.pairwise_lt_range.imp (fun {_ _} _ => by omega)

theorem intRange_nodup (lo hi : Int) : List.Nodup (intRange lo hi) :=
  (intRange_pairwise_lt lo hi).imp (fun {_ _} _ => by omega)

theorem intRange_split {lo mid hi : Int} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    intRange lo hi = intRange lo mid ++ intRange mid hi := by
  unfold intRange; have hadd : (hi - lo).toNat = (mid - lo).toNat + (hi - mid).toNat := by omega
  rw [hadd, List.range_add, List.map_append, List.map_map]; congr 1; apply List.map_congr_left
  intro k _; dsimp only [Function.comp]; omega

theorem list_filter_congr_mem {α : Type} {xs : List α} {P Q : α → Bool}
    (h : ∀ x ∈ xs, P x = Q x) : xs.filter P = xs.filter Q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem count_intRange_const_true {lo hi : Int} (hle : lo ≤ hi) (P : Int → Bool)
    (hP : ∀ x ∈ intRange lo hi, P x = true) : (((intRange lo hi).filter P).length : Int) = hi - lo := by
  rw [List.filter_eq_self.mpr hP, intRange_length]; omega

theorem count_intRange_const_false {lo hi : Int} (P : Int → Bool)
    (hP : ∀ x ∈ intRange lo hi, P x = false) : (((intRange lo hi).filter P).length : Int) = 0 := by
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by rw [hP x hx]; decide)]; rfl

theorem count_intRange_split {lo mid hi : Int} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (P : Int → Bool) :
    (((intRange lo hi).filter P).length : Int) =
      (((intRange lo mid).filter P).length : Int) + (((intRange mid hi).filter P).length : Int) := by
  rw [intRange_split h1 h2, List.filter_append, List.length_append, Int.natCast_add]

/-! ## 2. 2D Integer-Lattice Coverage, Declarative Overlap Area, & Bounding-Box Independence -/

/-- Number of rectangles in `rects` covering integer lattice cell `(px, py)`. -/
def coverCount (rects : List Rect) (px py : Int) : Int :=
  ((rects.filter (fun r => decide (rectCovers r px py))).length : Int)

@[simp] theorem coverCount_nil (px py : Int) : coverCount [] px py = 0 := rfl

theorem coverCount_cons (r : Rect) (rs : List Rect) (px py : Int) :
    coverCount (r :: rs) px py = (if rectCovers r px py then 1 else 0) + coverCount rs px py := by
  unfold coverCount; by_cases h : rectCovers r px py <;> simp [h, Int.add_comm]

theorem coverCount_append (rs1 rs2 : List Rect) (px py : Int) :
    coverCount (rs1 ++ rs2) px py = coverCount rs1 px py + coverCount rs2 px py := by
  simp only [coverCount, List.filter_append, List.length_append, Int.natCast_add]

theorem coverCount_bounds (rects : List Rect) (px py : Int) :
    0 ≤ coverCount rects px py ∧ coverCount rects px py ≤ (rects.length : Int) := by
  unfold coverCount; have := List.length_filter_le (fun r => decide (rectCovers r px py)) rects; omega

theorem coverCount_eq_zero_of_all_not_covers (rects : List Rect) (px py : Int)
    (h : ∀ r ∈ rects, ¬ rectCovers r px py) : coverCount rects px py = 0 := by
  induction rects with
  | nil => rfl
  | cons r rs ih =>
    rw [coverCount_cons, ih (fun r' hr' => h r' (List.mem_cons_of_mem r hr'))]
    simp [h r List.mem_cons_self]

theorem coverCount_eq_zero_outside (rects : List Rect) (xMin xMax yMin yMax px py : Int)
    (hbbox : ∀ r ∈ rects, xMin ≤ r.x ∧ r.x + r.w ≤ xMax ∧ yMin ≤ r.y ∧ r.y + r.h ≤ yMax)
    (hout : ¬ (xMin ≤ px ∧ px < xMax ∧ yMin ≤ py ∧ py < yMax)) : coverCount rects px py = 0 :=
  coverCount_eq_zero_of_all_not_covers rects px py (fun r hr hcov => by
    have := hbbox r hr; unfold rectCovers at hcov; omega)

/-- 1D column count of `y ∈ [yMin, yMax)` satisfying Boolean predicate `P`. -/
def overlapColCount (P : Int → Bool) (yMin yMax : Int) : Int :=
  (((intRange yMin yMax).filter P).length : Int)

/-- Declarative 2D count of integer lattice cells `(px, py) ∈ [xMin, xMax) × [yMin, yMax)`
    covered by strictly more than `1` rectangle in `rects`. -/
def overlapCellsInBox (rects : List Rect) (xMin xMax yMin yMax : Int) : Int :=
  (intRange xMin xMax).foldl
    (fun acc px => acc + overlapColCount (fun py => decide (1 < coverCount rects px py)) yMin yMax)
    0

private theorem foldl_int_add_init {α : Type} (f : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih (init + f x), ih (0 + f x)]; omega

private theorem foldl_int_add_append {α : Type} (f : α → Int) (xs ys : List α) :
    (xs ++ ys).foldl (fun acc x => acc + f x) 0 =
      xs.foldl (fun acc x => acc + f x) 0 + ys.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_int_add_init]

private theorem foldl_int_add_congr {α : Type} {f g : α → Int} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    xs.foldl (fun acc x => acc + f x) 0 = xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [foldl_int_add_init f rest (0 + f x), foldl_int_add_init g rest (0 + g x),
        h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldl_int_add_const {α : Type} (f : α → Int) (xs : List α) (c : Int)
    (h : ∀ x ∈ xs, f x = c) :
    xs.foldl (fun acc x => acc + f x) 0 = c * (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons, Int.natCast_add]
    rw [foldl_int_add_init f rest (0 + f x), h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    simp only [Int.natCast_one, Int.mul_add, Int.mul_one]; omega

theorem overlapColCount_congr {P Q : Int → Bool} {yMin yMax : Int}
    (h : ∀ py, yMin ≤ py → py < yMax → P py = Q py) :
    overlapColCount P yMin yMax = overlapColCount Q yMin yMax := by
  unfold overlapColCount; rw [list_filter_congr_mem]
  intro py hpy; rw [mem_intRange_iff] at hpy; exact h py hpy.1 hpy.2

theorem overlapColCount_const_false {P : Int → Bool} {yMin yMax : Int}
    (h : ∀ py, yMin ≤ py → py < yMax → P py = false) : overlapColCount P yMin yMax = 0 :=
  count_intRange_const_false P (fun py hpy => by rw [mem_intRange_iff] at hpy; exact h py hpy.1 hpy.2)

@[simp] theorem overlapCellsInBox_empty_x (rects : List Rect) {xMin xMax : Int} (h : xMax ≤ xMin)
    (yMin yMax : Int) : overlapCellsInBox rects xMin xMax yMin yMax = 0 := by
  simp [overlapCellsInBox, intRange_eq_nil_of_ge h]

/-- Sweep-line rectangle strip step: when `[loX, x)` has `x`-constant overlap predicate `Q`,
    extending `[xMin, loX)` to `[xMin, x)` adds `overlapColCount Q yMin yMax * (x - loX)`. -/
theorem rect_step (rects : List Rect) {xMin loX x yMin yMax : Int}
    (h1 : xMin ≤ loX) (h2 : loX ≤ x) (Q : Int → Bool)
    (hconst : ∀ px py, loX ≤ px → px < x → yMin ≤ py → py < yMax →
      decide (1 < coverCount rects px py) = Q py) :
    overlapCellsInBox rects xMin x yMin yMax =
      overlapCellsInBox rects xMin loX yMin yMax + overlapColCount Q yMin yMax * (x - loX) := by
  unfold overlapCellsInBox; rw [intRange_split h1 h2, foldl_int_add_append]; congr 1
  rw [foldl_int_add_const _ (intRange loX x) (overlapColCount Q yMin yMax)]
  · rw [intRange_length]; have hx : ((x - loX).toNat : Int) = x - loX := by omega
    rw [hx]
  · intro px hpx; rw [mem_intRange_iff] at hpx
    exact overlapColCount_congr (fun py hy1 hy2 => hconst px py hpx.1 hpx.2 hy1 hy2)

/-- Zero-tail strip lemma: if no cell in `[loX, xMax) × [yMin, yMax)` has `1 < coverCount`,
    then `overlapCellsInBox` over `[xMin, xMax)` equals `overlapCellsInBox` over `[xMin, loX)`. -/
theorem rect_tail_zero (rects : List Rect) {xMin loX xMax yMin yMax : Int}
    (h1 : xMin ≤ loX) (h2 : loX ≤ xMax)
    (hzero : ∀ px py, loX ≤ px → px < xMax → yMin ≤ py → py < yMax →
      ¬ (1 < coverCount rects px py)) :
    overlapCellsInBox rects xMin xMax yMin yMax = overlapCellsInBox rects xMin loX yMin yMax := by
  rw [rect_step rects h1 h2 (fun _ => false)]
  · rw [overlapColCount_const_false (fun _ _ _ => rfl), Int.zero_mul, Int.add_zero]
  · intro px py h1' h2' h3' h4'; exact decide_eq_false (hzero px py h1' h2' h3' h4')

/-- Zero-head strip lemma: if no cell in `[xMin, loX) × [yMin, yMax)` has `1 < coverCount`,
    then `overlapCellsInBox` over `[xMin, xMax)` equals `overlapCellsInBox` over `[loX, xMax)`. -/
theorem rect_head_zero (rects : List Rect) {xMin loX xMax yMin yMax : Int}
    (h1 : xMin ≤ loX) (h2 : loX ≤ xMax)
    (hzero : ∀ px py, xMin ≤ px → px < loX → yMin ≤ py → py < yMax →
      ¬ (1 < coverCount rects px py)) :
    overlapCellsInBox rects xMin xMax yMin yMax =
      overlapCellsInBox rects loX xMax yMin yMax := by
  unfold overlapCellsInBox; rw [intRange_split h1 h2, foldl_int_add_append]
  have hhead : (intRange xMin loX).foldl
      (fun acc px => acc + overlapColCount (fun py => decide (1 < coverCount rects px py)) yMin yMax)
      0 = 0 := by
    rw [foldl_int_add_const _ (intRange xMin loX) 0]; · simp
    · intro px hpx; rw [mem_intRange_iff] at hpx
      exact overlapColCount_const_false (fun py hy1 hy2 =>
        decide_eq_false (hzero px py hpx.1 hpx.2 hy1 hy2))
  rw [hhead, Int.zero_add]

private theorem overlapColCount_expand {P : Int → Bool} {yMin' yMin yMax yMax' : Int}
    (h1 : yMin' ≤ yMin) (h2 : yMin ≤ yMax) (h3 : yMax ≤ yMax')
    (hlow : ∀ py, yMin' ≤ py → py < yMin → P py = false)
    (hhigh : ∀ py, yMax ≤ py → py < yMax' → P py = false) :
    overlapColCount P yMin' yMax' = overlapColCount P yMin yMax := by
  unfold overlapColCount
  rw [count_intRange_split h1 (Int.le_trans h2 h3), count_intRange_split h2 h3]
  have hz1 := count_intRange_const_false P (lo := yMin') (hi := yMin) (fun py hpy => by
    rw [mem_intRange_iff] at hpy; exact hlow py hpy.1 hpy.2)
  have hz2 := count_intRange_const_false P (lo := yMax) (hi := yMax') (fun py hpy => by
    rw [mem_intRange_iff] at hpy; exact hhigh py hpy.1 hpy.2)
  rw [hz1, hz2]; omega

/-- Expanding a bounding box `[xMin, xMax) × [yMin, yMax)` of `rects` to any larger box
    `[xMin', xMax') × [yMin', yMax')` leaves `overlapCellsInBox` unchanged. -/
theorem overlapCellsInBox_expand (rects : List Rect)
    {xMin' xMin xMax xMax' yMin' yMin yMax yMax' : Int}
    (hx1 : xMin' ≤ xMin) (hx2 : xMin ≤ xMax) (hx3 : xMax ≤ xMax')
    (hy1 : yMin' ≤ yMin) (hy2 : yMin ≤ yMax) (hy3 : yMax ≤ yMax')
    (hbbox : ∀ r ∈ rects, xMin ≤ r.x ∧ r.x + r.w ≤ xMax ∧ yMin ≤ r.y ∧ r.y + r.h ≤ yMax) :
    overlapCellsInBox rects xMin' xMax' yMin' yMax' =
      overlapCellsInBox rects xMin xMax yMin yMax := by
  have hx_head : overlapCellsInBox rects xMin' xMax' yMin' yMax' =
      overlapCellsInBox rects xMin xMax' yMin' yMax' :=
    rect_head_zero rects hx1 (Int.le_trans hx2 hx3) (fun px py _ _ _ _ => by
      have hz := coverCount_eq_zero_outside rects xMin xMax yMin yMax px py hbbox (by omega)
      omega)
  have hx_tail : overlapCellsInBox rects xMin xMax' yMin' yMax' =
      overlapCellsInBox rects xMin xMax yMin' yMax' :=
    rect_tail_zero rects hx2 hx3 (fun px py _ _ _ _ => by
      have hz := coverCount_eq_zero_outside rects xMin xMax yMin yMax px py hbbox (by omega)
      omega)
  rw [hx_head, hx_tail]; unfold overlapCellsInBox
  apply foldl_int_add_congr; intro px _
  apply overlapColCount_expand hy1 hy2 hy3
  · intro py _ _
    have hz := coverCount_eq_zero_outside rects xMin xMax yMin yMax px py hbbox (by omega)
    exact decide_eq_false (by omega)
  · intro py _ _
    have hz := coverCount_eq_zero_outside rects xMin xMax yMin yMax px py hbbox (by omega)
    exact decide_eq_false (by omega)

/-- Any two valid bounding boxes of `rects` yield the exact same `overlapCellsInBox`. -/
theorem overlapCellsInBox_eq_of_bbox (rects : List Rect) {x0 x1 y0 y1 x0' x1' y0' y1' : Int}
    (hx : x0 ≤ x1) (hy : y0 ≤ y1)
    (hbbox : ∀ r ∈ rects, x0 ≤ r.x ∧ r.x + r.w ≤ x1 ∧ y0 ≤ r.y ∧ r.y + r.h ≤ y1)
    (hx' : x0' ≤ x1') (hy' : y0' ≤ y1')
    (hbbox' : ∀ r ∈ rects, x0' ≤ r.x ∧ r.x + r.w ≤ x1' ∧ y0' ≤ r.y ∧ r.y + r.h ≤ y1') :
    overlapCellsInBox rects x0 x1 y0 y1 = overlapCellsInBox rects x0' x1' y0' y1' := by
  have h1 : overlapCellsInBox rects (min x0 x0') (max x1 x1') (min y0 y0') (max y1 y1') =
      overlapCellsInBox rects x0 x1 y0 y1 :=
    overlapCellsInBox_expand rects (by omega) hx (by omega) (by omega) hy (by omega) hbbox
  have h2 : overlapCellsInBox rects (min x0 x0') (max x1 x1') (min y0 y0') (max y1 y1') =
      overlapCellsInBox rects x0' x1' y0' y1' :=
    overlapCellsInBox_expand rects (by omega) hx' (by omega) (by omega) hy' (by omega) hbbox'
  exact h1.symm.trans h2

/-- Canonical bounding box `(xMin, xMax, yMin, yMax)` containing `(0, 0)` and every valid
    rectangle in `rects`. -/
def rectsBBox : List Rect → Int × Int × Int × Int
  | [] => (0, 0, 0, 0)
  | r :: rs =>
    let (x0, x1, y0, y1) := rectsBBox rs
    (min r.x x0, max (r.x + max 0 r.w) x1, min r.y y0, max (r.y + max 0 r.h) y1)

theorem rectsBBox_bounds_zero (rects : List Rect) :
    let (x0, x1, y0, y1) := rectsBBox rects
    x0 ≤ 0 ∧ 0 ≤ x1 ∧ y0 ≤ 0 ∧ 0 ≤ y1 := by
  induction rects with
  | nil => simp [rectsBBox]
  | cons r rs ih =>
    dsimp only [rectsBBox]; rcases hbb : rectsBBox rs with ⟨x0, x1, y0, y1⟩
    rw [hbb] at ih; dsimp only at ih ⊢; omega

theorem rectsBBox_le (rects : List Rect) :
    let (x0, x1, y0, y1) := rectsBBox rects
    x0 ≤ x1 ∧ y0 ≤ y1 := by
  have h := rectsBBox_bounds_zero rects
  rcases hbb : rectsBBox rects with ⟨x0, x1, y0, y1⟩
  rw [hbb] at h; dsimp only at h ⊢; omega

theorem rectsBBox_contains (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r) :
    let (x0, x1, y0, y1) := rectsBBox rects
    ∀ r ∈ rects, x0 ≤ r.x ∧ r.x + r.w ≤ x1 ∧ y0 ≤ r.y ∧ r.y + r.h ≤ y1 := by
  induction rects with
  | nil => simp [rectsBBox]
  | cons r rs ih =>
    have hr : ValidRect r := hvalid r List.mem_cons_self
    have ih' := ih (fun r' hr' => hvalid r' (List.mem_cons_of_mem r hr'))
    dsimp only [rectsBBox]; rcases hbb : rectsBBox rs with ⟨x0, x1, y0, y1⟩
    rw [hbb] at ih'; dsimp only at ih' ⊢
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hmem
    · unfold ValidRect at hr; omega
    · have hsub := ih' r' hmem; omega

/-- Bounding-box-independent 2D overlap area: total number of integer lattice cells `(px, py)`
    covered by at least two rectangles in `rects`. -/
def overlapArea (rects : List Rect) : Int :=
  let (x0, x1, y0, y1) := rectsBBox rects
  overlapCellsInBox rects x0 x1 y0 y1

/-- Bounding-box independence theorem: for **any** bounding box `[xMin, xMax) × [yMin, yMax)`
    containing all rectangles in `rects` (with `∀ r ∈ rects, ValidRect r`),
    `overlapCellsInBox rects xMin xMax yMin yMax = overlapArea rects`. -/
theorem overlapCellsInBox_eq_overlapArea (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r)
    {xMin xMax yMin yMax : Int} (hx : xMin ≤ xMax) (hy : yMin ≤ yMax)
    (hbbox : ∀ r ∈ rects, xMin ≤ r.x ∧ r.x + r.w ≤ xMax ∧ yMin ≤ r.y ∧ r.y + r.h ≤ yMax) :
    overlapCellsInBox rects xMin xMax yMin yMax = overlapArea rects := by
  unfold overlapArea
  have hle := rectsBBox_le rects; have hcont := rectsBBox_contains rects hvalid
  rcases hbb : rectsBBox rects with ⟨x0, x1, y0, y1⟩
  rw [hbb] at hle hcont; dsimp only at hle hcont ⊢
  exact overlapCellsInBox_eq_of_bbox rects hx hy hbbox hle.1 hle.2 hcont

/-! ## 3. Sweep-Line Events & In-Place Insertion Sort (`SortOuterInv`, `SortInnerInv`) -/

/-- Sweep-line event `(x, (y, dh))` matching `LLBC.Ty.pair .int (.pair .int .int)`,
    where `ev.1 = x`, `ev.2.1 = y`, and `ev.2.2 = dh`. -/
abbrev Event : Type := Int × (Int × Int)

/-- Emit the `(start, end)` sweep-line events `(x, (y, h))` and `(x + w, (y, -h))` for `r`. -/
def mkRectEvents (r : Rect) : List Event :=
  [(r.x, (r.y, r.h)), (r.x + r.w, (r.y, -r.h))]

/-- Emit all sweep-line events for a list of rectangles `rects`. -/
def mkEvents (rects : List Rect) : List Event :=
  rects.flatMap mkRectEvents

@[simp] theorem mkEvents_nil : mkEvents [] = [] := rfl
@[simp] theorem mkEvents_cons (r : Rect) (rs : List Rect) :
    mkEvents (r :: rs) = mkRectEvents r ++ mkEvents rs := rfl

theorem mkEvents_append (rs1 rs2 : List Rect) :
    mkEvents (rs1 ++ rs2) = mkEvents rs1 ++ mkEvents rs2 := by
  simp [mkEvents, List.flatMap_append]

@[simp] theorem mkEvents_length (rects : List Rect) :
    (mkEvents rects).length = 2 * rects.length := by
  induction rects with
  | nil => rfl
  | cons r rs ih =>
    simp only [mkEvents_cons, mkRectEvents, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

/-- Loop invariant for building `evs = mkEvents rects` by pushing `(x, (y, h))` and
    `(x + w, (y, 0 - h))` for each rectangle `rects[idx]`. -/
def MkEventsLoopInv (rects : List Rect) (evs : List Event) (idx : Nat) : Prop :=
  idx ≤ rects.length ∧ evs = mkEvents (rects.take idx)

theorem mkEventsLoopInv_init (rects : List Rect) : MkEventsLoopInv rects [] 0 :=
  ⟨Nat.zero_le _, rfl⟩

theorem mkEventsLoopInv_step {rects : List Rect} {evs : List Event} {idx : Nat}
    (hinv : MkEventsLoopInv rects evs idx) (hlt : idx < rects.length) :
    let r := rects[idx]'hlt
    MkEventsLoopInv rects
      ((evs ++ [(r.x, (r.y, r.h))]) ++ [(r.x + r.w, (r.y, 0 - r.h))]) (idx + 1) := by
  rcases hinv with ⟨_, rfl⟩; dsimp only; refine ⟨by omega, ?_⟩
  have htake : rects.take (idx + 1) = rects.take idx ++ [rects[idx]'hlt] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
  have hsub : (0 : Int) - (rects[idx]'hlt).h = -(rects[idx]'hlt).h := by omega
  rw [htake, mkEvents_append, mkEvents_cons, mkEvents_nil, List.append_nil,
      List.append_assoc, hsub]; rfl

theorem mkEventsLoopInv_step_neg {rects : List Rect} {evs : List Event} {idx : Nat}
    (hinv : MkEventsLoopInv rects evs idx) (hlt : idx < rects.length) :
    let r := rects[idx]'hlt
    MkEventsLoopInv rects
      ((evs ++ [(r.x, (r.y, r.h))]) ++ [(r.x + r.w, (r.y, -r.h))]) (idx + 1) := by
  have h := mkEventsLoopInv_step hinv hlt
  have hsub : (0 : Int) - (rects[idx]'hlt).h = -(rects[idx]'hlt).h := by omega
  dsimp only at h ⊢; rwa [hsub] at h

theorem mkEventsLoopInv_exit {rects : List Rect} {evs : List Event} {idx : Nat}
    (hinv : MkEventsLoopInv rects evs idx) (hge : rects.length ≤ idx) :
    evs = mkEvents rects := by
  rcases hinv with ⟨hle, rfl⟩; have heq : idx = rects.length := by omega
  subst heq; simp

/-- `Int`-indexed event-construction loop invariant for LLBC `while idx < rects.len()`. -/
def MkEventsLoopInvInt (rects : List Rect) (evs : List Event) (idx : Int) : Prop :=
  0 ≤ idx ∧ MkEventsLoopInv rects evs idx.toNat

theorem mkEventsLoopInvInt_init (rects : List Rect) : MkEventsLoopInvInt rects [] 0 :=
  ⟨Int.le_refl 0, mkEventsLoopInv_init rects⟩

theorem mkEventsLoopInvInt_step {rects : List Rect} {evs : List Event} {idx : Int}
    (hinv : MkEventsLoopInvInt rects evs idx) (hlt : idx < (rects.length : Int)) :
    let r := rects[idx.toNat]'(by have := hinv.1; omega)
    MkEventsLoopInvInt rects
      ((evs ++ [(r.x, (r.y, r.h))]) ++ [(r.x + r.w, (r.y, 0 - r.h))]) (idx + 1) := by
  rcases hinv with ⟨h0, hnat⟩; dsimp only; refine ⟨by omega, ?_⟩
  rw [toNat_add_one h0]; exact mkEventsLoopInv_step hnat (by omega)

theorem mkEventsLoopInvInt_exit {rects : List Rect} {evs : List Event} {idx : Int}
    (hinv : MkEventsLoopInvInt rects evs idx) (hge : ¬ (idx < (rects.length : Int))) :
    evs = mkEvents rects :=
  mkEventsLoopInv_exit hinv.2 (by have := hinv.1; omega)

/-! ### In-Place Adjacent-Swap Insertion Sort on `List Event` -/

theorem list_set_comm {α : Type} (xs : List α) {i j : Nat} (hne : i ≠ j) (a b : α) :
    (xs.set i a).set j b = (xs.set j b).set i a := by
  apply List.ext_getElem (by simp); intro k _ _
  by_cases hkj : j = k
  · subst hkj; simp [List.getElem_set_ne hne]
  · by_cases hki : i = k
    · subst hki; simp [List.getElem_set_ne (Ne.symm hne)]
    · simp [List.getElem_set_ne hkj, List.getElem_set_ne hki]

theorem list_swap_adj_perm {α : Type} (xs : List α) {k : Nat} (hk : k + 1 < xs.length) :
    List.Perm xs ((xs.set k (xs[k + 1]'hk)).set (k + 1) (xs[k]'(by omega))) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases rest with
    | nil => simp at hk
    | cons y tl =>
      cases k with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.set_cons_zero,
          List.set_cons_succ]
        exact List.Perm.swap y x tl
      | succ k' =>
        have hk' : k' + 1 < (y :: tl).length := by simp only [List.length_cons] at hk ⊢; omega
        simp only [List.getElem_cons_succ, List.set_cons_succ]
        exact (ih hk').cons x

/-- Outer loop invariant for in-place insertion sort on `evs : List Event`:
    `evs` is a permutation of `evs₀` and `evs.take i` is sorted non-decreasingly by `.1`. -/
def SortOuterInv (evs₀ evs : List Event) (i : Nat) : Prop :=
  List.Perm evs₀ evs ∧ (evs.take i).Pairwise (fun a b => a.1 ≤ b.1)

/-- Inner loop invariant for in-place insertion sort on `evs : List Event`:
    while shifting the element originally at index `i` leftward (currently at `j ≤ i`),
    `evs` is a permutation of `evs₀` and all pairs `a < b ≤ i` with `b ≠ j` satisfy
    `evs[a].1 ≤ evs[b].1`. -/
def SortInnerInv (evs₀ evs : List Event) (i j : Nat) : Prop :=
  List.Perm evs₀ evs ∧ i < evs.length ∧ j ≤ i ∧
  ∀ a b (ha : a < evs.length) (hb : b < evs.length),
    a < b → b ≤ i → b ≠ j → (evs[a]'ha).1 ≤ (evs[b]'hb).1

theorem sortOuterInv_init_zero (evs₀ : List Event) : SortOuterInv evs₀ evs₀ 0 :=
  ⟨List.Perm.refl evs₀, by simp⟩

theorem sortOuterInv_init_one (evs₀ : List Event) : SortOuterInv evs₀ evs₀ 1 := by
  refine ⟨List.Perm.refl evs₀, ?_⟩; cases evs₀ <;> simp

theorem sortInnerInv_init {evs₀ evs : List Event} {i : Nat}
    (hout : SortOuterInv evs₀ evs i) (hi : i < evs.length) :
    SortInnerInv evs₀ evs i i := by
  rcases hout with ⟨hperm, hpw⟩
  refine ⟨hperm, hi, Nat.le_refl i, fun a b _ _ hab hbi hne => ?_⟩
  have hlen_take : (evs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpw_get := List.pairwise_iff_getElem.mp hpw a b
    (by rw [hlen_take]; omega) (by rw [hlen_take]; omega) hab
  simpa [List.getElem_take] using hpw_get

theorem sortInnerInv_step {evs₀ evs : List Event} {i j : Nat}
    (hin : SortInnerInv evs₀ evs i j) (hj : 0 < j) {ev_j ev_jm1 : Event}
    (hev_j : ev_j = evs[j]'(by have := hin.2.1; have := hin.2.2.1; omega))
    (hev_jm1 : ev_jm1 = evs[j - 1]'(by have := hin.2.1; have := hin.2.2.1; omega))
    (hlt : ev_j.1 < ev_jm1.1) :
    SortInnerInv evs₀ ((evs.set (j - 1) ev_j).set j ev_jm1) i (j - 1) := by
  rcases hin with ⟨hperm, hi, hji, hord⟩
  subst hev_j hev_jm1
  let evs' := (evs.set (j - 1) (evs[j]'(by omega))).set j (evs[j - 1]'(by omega))
  have hj_eq : j - 1 + 1 = j := by omega
  have hperm_swap : List.Perm evs evs' := by
    dsimp only [evs']; simpa [hj_eq] using list_swap_adj_perm evs (k := j - 1) (by omega)
  have hlen' : evs'.length = evs.length := by simp [evs']
  have hget' : ∀ k (hk' : k < evs'.length),
      evs'[k]'hk' =
        if k = j - 1 then evs[j]'(by omega)
        else if k = j then evs[j - 1]'(by omega)
        else evs[k]'(by omega) := by
    intro k hk'; dsimp only [evs']
    by_cases hkj : k = j
    · subst k; simp only [List.getElem_set_self, ↓reduceIte]
      split
      · omega
      · rfl
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hkjm1 : k = j - 1
      · subst k; simp
      · rw [List.getElem_set_ne (Ne.symm hkjm1)]; simp [hkjm1, hkj]
  refine ⟨hperm.trans hperm_swap, by rw [hlen']; exact hi, by omega, ?_⟩
  intro a b ha' hb' hab hbi hb_ne
  rw [hget' a ha', hget' b hb']
  have ha : a < evs.length := by omega
  have hb : b < evs.length := by omega
  by_cases hbj : b = j
  · subst hbj; have hbj1 : b ≠ b - 1 := by omega
    simp only [hbj1, ↓reduceIte]
    by_cases haj1 : a = b - 1
    · subst haj1; simp only [↓reduceIte]; omega
    · have haj : a ≠ b := by omega
      simp only [haj1, haj, ↓reduceIte]
      exact hord a (b - 1) ha (by omega) (by omega) (by omega) (by omega)
  · simp only [hb_ne, hbj, ↓reduceIte]
    by_cases haj1 : a = j - 1
    · subst haj1; simp only [↓reduceIte]; exact hord j b (by omega) hb (by omega) hbi hbj
    · by_cases haj : a = j
      · subst haj; simp only [haj1, ↓reduceIte]; exact hord (a - 1) b (by omega) hb (by omega) hbi hbj
      · simp only [haj1, haj, ↓reduceIte]; exact hord a b ha hb hab hbi hbj

theorem sortInnerInv_exit {evs₀ evs : List Event} {i j : Nat} (hin : SortInnerInv evs₀ evs i j)
    (hexit : j = 0 ∨ ∃ (hj : 0 < j),
      (evs[j - 1]'(by have := hin.2.1; have := hin.2.2.1; omega)).1 ≤
        (evs[j]'(by have := hin.2.1; have := hin.2.2.1; omega)).1) :
    SortOuterInv evs₀ evs (i + 1) := by
  rcases hin with ⟨hperm, hi, hji, hord⟩
  refine ⟨hperm, List.pairwise_iff_getElem.mpr ?_⟩
  have hlen_take : (evs.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  intro a b ha_t hb_t hab; rw [hlen_take] at ha_t hb_t; simp only [List.getElem_take]
  have ha : a < evs.length := by omega
  have hb : b < evs.length := by omega
  by_cases hbj : b = j
  · subst hbj; rcases hexit with rfl | ⟨_, hle_j⟩
    · omega
    · by_cases haj1 : a = b - 1
      · subst haj1; exact hle_j
      · exact Int.le_trans (hord a (b - 1) ha (by omega) (by omega) (by omega) (by omega)) hle_j
  · exact hord a b ha hb hab (by omega) hbj

theorem sortInnerInv_exit_zero {evs₀ evs : List Event} {i : Nat}
    (hin : SortInnerInv evs₀ evs i 0) : SortOuterInv evs₀ evs (i + 1) :=
  sortInnerInv_exit hin (Or.inl rfl)

theorem sortInnerInv_exit_ge {evs₀ evs : List Event} {i j : Nat}
    (hin : SortInnerInv evs₀ evs i j) (hj : 0 < j)
    (hge : ¬ ((evs[j]'(by have := hin.2.1; have := hin.2.2.1; omega)).1 <
              (evs[j - 1]'(by have := hin.2.1; have := hin.2.2.1; omega)).1)) :
    SortOuterInv evs₀ evs (i + 1) :=
  sortInnerInv_exit hin (Or.inr ⟨hj, Int.not_lt.mp hge⟩)

theorem sortOuterInv_exit {evs₀ evs : List Event} {i : Nat}
    (hout : SortOuterInv evs₀ evs i) (hge : evs.length ≤ i) :
    List.Perm evs₀ evs ∧ evs.Pairwise (fun a b => a.1 ≤ b.1) := by
  rcases hout with ⟨hperm, hpw⟩; rw [List.take_of_length_le hge] at hpw; exact ⟨hperm, hpw⟩

/-- `Int`-indexed outer/inner insertion-sort invariants for LLBC loops. -/
def SortOuterInvInt (evs₀ evs : List Event) (i : Int) : Prop :=
  0 ≤ i ∧ SortOuterInv evs₀ evs i.toNat
def SortInnerInvInt (evs₀ evs : List Event) (i j : Int) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ SortInnerInv evs₀ evs i.toNat j.toNat

theorem sortOuterInvInt_init_zero (evs₀ : List Event) : SortOuterInvInt evs₀ evs₀ 0 :=
  ⟨Int.le_refl 0, sortOuterInv_init_zero evs₀⟩
theorem sortOuterInvInt_init_one (evs₀ : List Event) : SortOuterInvInt evs₀ evs₀ 1 :=
  ⟨by decide, sortOuterInv_init_one evs₀⟩

theorem sortInnerInvInt_init {evs₀ evs : List Event} {i : Int}
    (hout : SortOuterInvInt evs₀ evs i) (hi : i < (evs.length : Int)) : SortInnerInvInt evs₀ evs i i :=
  ⟨hout.1, hout.1, sortInnerInv_init hout.2 (by have := hout.1; omega)⟩

theorem sortInnerInvInt_step {evs₀ evs : List Event} {i j : Int}
    (hin : SortInnerInvInt evs₀ evs i j) (hj : 0 < j) {ev_j ev_jm1 : Event}
    (hj_lt : j.toNat < evs.length := by have := hin.2.2.2.1; have := hin.2.2.2.2.1; omega)
    (hjm1_lt : (j - 1).toNat < evs.length := by have := hin.2.2.2.1; have := hin.2.2.2.2.1; omega)
    (hev_j : ev_j = evs[j.toNat]'hj_lt) (hev_jm1 : ev_jm1 = evs[(j - 1).toNat]'hjm1_lt)
    (hlt : ev_j.1 < ev_jm1.1) :
    SortInnerInvInt evs₀ ((evs.set (j - 1).toNat ev_j).set j.toNat ev_jm1) i (j - 1) := by
  rcases hin with ⟨hi0, _, hnat⟩; have hjm1 : (j - 1).toNat = j.toNat - 1 := by omega
  have hev_jm1' : ev_jm1 = evs[j.toNat - 1]'(by omega) := by simp only [← hjm1]; exact hev_jm1
  refine ⟨hi0, by omega, ?_⟩; rw [hjm1]; exact sortInnerInv_step hnat (by omega) hev_j hev_jm1' hlt

theorem sortInnerInvInt_exit_zero {evs₀ evs : List Event} {i j : Int}
    (hin : SortInnerInvInt evs₀ evs i j) (hj0 : ¬ (0 < j)) : SortOuterInvInt evs₀ evs (i + 1) := by
  rcases hin with ⟨hi0, _, hnat⟩; have hj_eq : j.toNat = 0 := by omega
  rw [hj_eq] at hnat; refine ⟨by omega, ?_⟩; rw [toNat_add_one hi0]; exact sortInnerInv_exit_zero hnat

theorem sortInnerInvInt_exit_ge {evs₀ evs : List Event} {i j : Int}
    (hin : SortInnerInvInt evs₀ evs i j) (hj : 0 < j)
    (hj_lt : j.toNat < evs.length := by have := hin.2.2.2.1; have := hin.2.2.2.2.1; omega)
    (hjm1_lt : (j - 1).toNat < evs.length := by have := hin.2.2.2.1; have := hin.2.2.2.2.1; omega)
    (hge : ¬ ((evs[j.toNat]'hj_lt).1 < (evs[(j - 1).toNat]'hjm1_lt).1)) :
    SortOuterInvInt evs₀ evs (i + 1) := by
  rcases hin with ⟨hi0, _, hnat⟩; have hjm1 : (j - 1).toNat = j.toNat - 1 := by omega
  have hge' : ¬ ((evs[j.toNat]'(by omega)).1 < (evs[j.toNat - 1]'(by omega)).1) := by
    simp only [← hjm1]; exact hge
  refine ⟨by omega, ?_⟩; rw [toNat_add_one hi0]; exact sortInnerInv_exit_ge hnat (by omega) hge'

theorem sortOuterInvInt_exit {evs₀ evs : List Event} {i : Int}
    (hout : SortOuterInvInt evs₀ evs i) (hge : ¬ (i < (evs.length : Int))) :
    List.Perm evs₀ evs ∧ evs.Pairwise (fun a b => a.1 ≤ b.1) :=
  sortOuterInv_exit hout.2 (by have := hout.1; omega)

/-! ## 4. Sorted-`Vec<Int × Int>` `BTreeMap` Invariants (`BTreeSorted`, `sumVals`, `diffEval`) -/

/-- Strictly increasing key invariant for a sorted-`Vec<Int × Int>` `BTreeMap`. -/
def BTreeSorted (entries : List (Int × Int)) : Prop :=
  entries.Pairwise (fun a b => a.1 < b.1)

/-- Sum of all values `.2` in an entry list. -/
def sumVals (entries : List (Int × Int)) : Int :=
  entries.foldl (fun acc p => acc + p.2) 0

/-- Difference-array evaluation at `py`: sum of values `.2` at keys `.1 ≤ py`. -/
def diffEval (entries : List (Int × Int)) (py : Int) : Int :=
  sumVals (entries.filter (fun p => decide (p.1 ≤ py)))

theorem sumVals_foldl_init (entries : List (Int × Int)) (init : Int) :
    entries.foldl (fun acc p => acc + p.2) init = init + sumVals entries :=
  foldl_int_add_init (fun p => p.2) entries init

@[simp] theorem sumVals_nil : sumVals [] = 0 := rfl

@[simp] theorem sumVals_cons (p : Int × Int) (ps : List (Int × Int)) :
    sumVals (p :: ps) = p.2 + sumVals ps := by
  unfold sumVals; simp only [List.foldl_cons]
  rw [foldl_int_add_init (fun q => q.2) ps (0 + p.2)]; omega

theorem sumVals_append (xs ys : List (Int × Int)) :
    sumVals (xs ++ ys) = sumVals xs + sumVals ys :=
  foldl_int_add_append (fun (p : Int × Int) => p.2) xs ys

@[simp] theorem diffEval_nil (py : Int) : diffEval [] py = 0 := rfl

theorem diffEval_append (xs ys : List (Int × Int)) (py : Int) :
    diffEval (xs ++ ys) py = diffEval xs py + diffEval ys py := by
  simp only [diffEval, List.filter_append, sumVals_append]

@[simp] theorem diffEval_cons (p : Int × Int) (ps : List (Int × Int)) (py : Int) :
    diffEval (p :: ps) py = (if p.1 ≤ py then p.2 else 0) + diffEval ps py := by
  rw [show p :: ps = [p] ++ ps from rfl, diffEval_append]; unfold diffEval
  by_cases h : p.1 ≤ py <;> simp [h]

theorem diffEval_eq_zero_of_gt (xs : List (Int × Int)) (py : Int)
    (h : ∀ p ∈ xs, py < p.1) : diffEval xs py = 0 := by
  have hf : xs.filter (fun p => decide (p.1 ≤ py)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; have := h p hp; simp only [decide_eq_true_eq]; omega
  simp [diffEval, hf]

theorem diffEval_eq_sumVals_of_le (xs : List (Int × Int)) (py : Int)
    (h : ∀ p ∈ xs, p.1 ≤ py) : diffEval xs py = sumVals xs := by
  have hf : xs.filter (fun p => decide (p.1 ≤ py)) = xs :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (h p hp))
  simp [diffEval, hf]

private theorem btreeSorted_append_insert {xs ys : List (Int × Int)} {k v : Int}
    (hxs : BTreeSorted xs) (hys : BTreeSorted ys)
    (hlt : ∀ p ∈ xs, p.1 < k) (hgt : ∀ p ∈ ys, k < p.1) :
    BTreeSorted (xs ++ (k, v) :: ys) := by
  unfold BTreeSorted at hxs hys ⊢; rw [List.pairwise_append]
  refine ⟨hxs, List.pairwise_cons.mpr ⟨hgt, hys⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hlt a ha
  · exact Int.lt_trans (hlt a ha) (hgt b hb')

private theorem btreeSorted_append_drop {xs ys : List (Int × Int)} {k : Int}
    (hxs : BTreeSorted xs) (hys : BTreeSorted ys)
    (hlt : ∀ p ∈ xs, p.1 < k) (hgt : ∀ p ∈ ys, k < p.1) :
    BTreeSorted (xs ++ ys) := by
  unfold BTreeSorted at hxs hys ⊢; rw [List.pairwise_append]
  exact ⟨hxs, hys, fun a ha b hb => Int.lt_trans (hlt a ha) (hgt b hb)⟩

/-! ### 4.1 `btree_find_pos`: Lower-Bound Position Search on `col : Vec<Int × Int>` -/

/-- Loop invariant for `btree_find_pos`: scanning `pos` from `0` while
    `pos < col.length && col[pos].1 < key`. -/
def BTreeFindPosInv (col : List (Int × Int)) (key : Int) (pos : Nat) : Prop :=
  pos ≤ col.length ∧ ∀ k, k < pos → (hk : k < col.length) → (col[k]'hk).1 < key

/-- Postcondition established when `btree_find_pos` exits. -/
def BTreeFindPosPost (col : List (Int × Int)) (key : Int) (pos : Nat) : Prop :=
  pos ≤ col.length ∧
  (∀ k, k < pos → (hk : k < col.length) → (col[k]'hk).1 < key) ∧
  (∀ (hlt : pos < col.length), key ≤ (col[pos]'hlt).1)

theorem btreeFindPosInv_init (col : List (Int × Int)) (key : Int) : BTreeFindPosInv col key 0 :=
  ⟨Nat.zero_le _, fun _ hk _ => by omega⟩

theorem btreeFindPosInv_step {col : List (Int × Int)} {key : Int} {pos : Nat}
    (hinv : BTreeFindPosInv col key pos) (hlt : pos < col.length) (hkey : (col[pos]'hlt).1 < key) :
    BTreeFindPosInv col key (pos + 1) := by
  rcases hinv with ⟨_, hprev⟩
  refine ⟨by omega, fun k hk hk_len => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt' | rfl
  · exact hprev k hlt' hk_len
  · exact hkey

theorem btreeFindPosInv_exit_end {col : List (Int × Int)} {key : Int} {pos : Nat}
    (hinv : BTreeFindPosInv col key pos) (hge : col.length ≤ pos) :
    BTreeFindPosPost col key pos :=
  ⟨hinv.1, hinv.2, fun _ => by omega⟩

theorem btreeFindPosInv_exit_ge {col : List (Int × Int)} {key : Int} {pos : Nat}
    (hinv : BTreeFindPosInv col key pos) (hlt : pos < col.length)
    (hge : ¬ ((col[pos]'hlt).1 < key)) :
    BTreeFindPosPost col key pos :=
  ⟨hinv.1, hinv.2, fun _ => Int.not_lt.mp hge⟩

theorem btreeFindPosInv_exit {col : List (Int × Int)} {key : Int} {pos : Nat}
    (hinv : BTreeFindPosInv col key pos)
    (hexit : col.length ≤ pos ∨ ∃ hlt : pos < col.length, ¬ ((col[pos]'hlt).1 < key)) :
    BTreeFindPosPost col key pos :=
  hexit.elim (btreeFindPosInv_exit_end hinv) (fun ⟨hlt, hge⟩ => btreeFindPosInv_exit_ge hinv hlt hge)

def BTreeFindPosInvInt (col : List (Int × Int)) (key pos : Int) : Prop :=
  0 ≤ pos ∧ BTreeFindPosInv col key pos.toNat
def BTreeFindPosPostInt (col : List (Int × Int)) (key pos : Int) : Prop :=
  0 ≤ pos ∧ BTreeFindPosPost col key pos.toNat

theorem btreeFindPosInvInt_init (col : List (Int × Int)) (key : Int) : BTreeFindPosInvInt col key 0 :=
  ⟨Int.le_refl 0, btreeFindPosInv_init col key⟩

theorem btreeFindPosInvInt_step {col : List (Int × Int)} {key pos : Int}
    (hinv : BTreeFindPosInvInt col key pos) (hlt : pos < (col.length : Int))
    (hkey : (col[pos.toNat]'(by have := hinv.1; omega)).1 < key) :
    BTreeFindPosInvInt col key (pos + 1) :=
  ⟨by have := hinv.1; omega, by
    rw [toNat_add_one hinv.1]; exact btreeFindPosInv_step hinv.2 (by have := hinv.1; omega) hkey⟩

theorem btreeFindPosInvInt_exit_end {col : List (Int × Int)} {key pos : Int}
    (hinv : BTreeFindPosInvInt col key pos) (hge : ¬ (pos < (col.length : Int))) :
    BTreeFindPosPostInt col key pos :=
  ⟨hinv.1, btreeFindPosInv_exit_end hinv.2 (by have := hinv.1; omega)⟩

theorem btreeFindPosInvInt_exit_ge {col : List (Int × Int)} {key pos : Int}
    (hinv : BTreeFindPosInvInt col key pos) (hlt : pos < (col.length : Int))
    (hge : ¬ ((col[pos.toNat]'(by have := hinv.1; omega)).1 < key)) :
    BTreeFindPosPostInt col key pos :=
  ⟨hinv.1, btreeFindPosInv_exit_ge hinv.2 (by have := hinv.1; omega) hge⟩

/-! ### 4.2 `btree_insert_zero_at`: Right-Shift Insertion of `(key, 0)` at `pos` -/

/-- Loop invariant for shifting `col` right after `vec_push(col, (key, 0))`:
    `k` runs from `buf.length - 1` (`= col.length`) down to `pos + 1` via
    `buf := buf.set k buf[k - 1]`, exiting at `k = pos`. -/
def BTreeShiftRightInv (col buf : List (Int × Int)) (pos k : Nat) : Prop :=
  pos ≤ k ∧ k ≤ col.length ∧ buf.length = col.length + 1 ∧
  (∀ idx, idx < k → (hb : idx < buf.length) → (hc : idx < col.length) →
    buf[idx]'hb = col[idx]'hc) ∧
  (∀ idx, k < idx → idx ≤ col.length → (hb : idx < buf.length) → (hc : idx - 1 < col.length) →
    buf[idx]'hb = col[idx - 1]'hc)

theorem btreeShiftRightInv_init (col : List (Int × Int)) (dummy : Int × Int)
    {pos : Nat} (hpos : pos ≤ col.length) :
    BTreeShiftRightInv col (col ++ [dummy]) pos col.length :=
  ⟨hpos, Nat.le_refl _, by simp, fun _ hidx _ _ => List.getElem_append_left hidx,
    fun _ _ _ _ _ => by omega⟩

theorem btreeShiftRightInv_step {col buf : List (Int × Int)} {pos k : Nat}
    (hinv : BTreeShiftRightInv col buf pos k) (hgt : pos < k) {prev : Int × Int}
    (hprev : prev = buf[k - 1]'(by have := hinv.2.1; have := hinv.2.2.1; omega)) :
    BTreeShiftRightInv col (buf.set k prev) pos (k - 1) := by
  rcases hinv with ⟨_, hkle, hlen, hleft, hright⟩; subst hprev
  refine ⟨by omega, by omega, by simp [hlen], ?_, ?_⟩
  · intro idx hidx _ hc; rw [List.getElem_set_ne (by omega)]
    exact hleft idx (by omega) (by omega) hc
  · intro idx hgt' hle' _ hc
    by_cases heq : k = idx
    · subst idx; simp only [List.getElem_set_self]; exact hleft (k - 1) (by omega) (by omega) hc
    · rw [List.getElem_set_ne heq]; exact hright idx (by omega) hle' (by omega) hc

theorem btreeShiftRightInv_exit_eq {col buf : List (Int × Int)} {pos k : Nat}
    (hinv : BTreeShiftRightInv col buf pos k) (hend : k ≤ pos) (val : Int × Int) :
    buf.set pos val = col.take pos ++ val :: col.drop pos := by
  rcases hinv with ⟨hpk, hkle, hlen, hleft, hright⟩
  have hk_eq : k = pos := by omega
  subst k
  have hrhs_len : (col.take pos ++ val :: col.drop pos).length = col.length + 1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  apply List.ext_getElem (by rw [List.length_set, hlen, hrhs_len]); intro idx h1 _
  have htake_len : (col.take pos).length = pos := List.length_take_of_le hkle
  by_cases hlt : idx < pos
  · rw [List.getElem_set_ne (by omega), hleft idx hlt (by omega) (by omega),
        List.getElem_append_left (by rw [htake_len]; exact hlt), List.getElem_take]
  · by_cases heq : pos = idx
    · subst idx
      rw [List.getElem_set_self, List.getElem_append_right (by rw [htake_len]; exact Nat.le_refl pos)]
      simp [htake_len]
    · rw [List.getElem_set_ne heq, hright idx (by omega) (by rw [List.length_set, hlen] at h1; omega)
            (by rw [List.length_set] at h1; exact h1) (by rw [List.length_set, hlen] at h1; omega),
          List.getElem_append_right (by rw [htake_len]; omega)]
      have hsub : idx - (col.take pos).length = (idx - pos - 1) + 1 := by rw [htake_len]; omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

/-- Turnkey specification of `btree_insert_zero_at`: inserting `(key, 0)` at `pos` when
    `pos = col.length ∨ key < col[pos].1` produces `col_mid` with `col_mid[pos] = (key, 0)`,
    preserving `BTreeSorted`, `sumVals`, and `diffEval`. -/
theorem btree_insert_zero_at_spec {col col_mid : List (Int × Int)} {key : Int} {pos : Nat}
    (hsort : BTreeSorted col) (hfind : BTreeFindPosPost col key pos)
    (hmiss : pos = col.length ∨ ∃ hlt : pos < col.length, key < (col[pos]'hlt).1)
    (hmid : col_mid = col.take pos ++ (key, 0) :: col.drop pos) :
    pos < col_mid.length ∧
    (∀ hlt : pos < col_mid.length, col_mid[pos]'hlt = (key, 0)) ∧
    BTreeSorted col_mid ∧ sumVals col_mid = sumVals col ∧
    (∀ p ∈ col_mid, p ∈ col ∨ p = (key, 0)) ∧
    (∀ py, diffEval col_mid py = diffEval col py) := by
  rcases hfind with ⟨hpos_le, hprev_lt, _⟩; subst hmid
  have hsplit : col = col.take pos ++ col.drop pos := (List.take_append_drop pos col).symm
  have htake_len : (col.take pos).length = pos := List.length_take_of_le hpos_le
  have hlen_mid : (col.take pos ++ (key, 0) :: col.drop pos).length = col.length + 1 := by
    simp only [List.length_append, htake_len, List.length_cons, List.length_drop]; omega
  have hsort_pair : BTreeSorted (col.take pos) ∧ BTreeSorted (col.drop pos) := by
    unfold BTreeSorted at hsort ⊢; rw [hsplit, List.pairwise_append] at hsort
    exact ⟨hsort.1, hsort.2.1⟩
  have hlt_take : ∀ p ∈ col.take pos, p.1 < key := by
    intro p hp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk_pos : k < pos := by rwa [htake_len] at hk
    simpa [List.getElem_take] using hprev_lt k hk_pos (by omega)
  have hgt_drop : ∀ p ∈ col.drop pos, key < p.1 := by
    intro p hp
    rcases hmiss with heq | ⟨hlt_pos, hkey_lt⟩
    · simp [heq] at hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp; simp only [List.getElem_drop]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hkey_lt
      · exact Int.lt_trans hkey_lt (List.pairwise_iff_getElem.mp hsort pos (pos + k) hlt_pos
          (by simp only [List.length_drop] at hk; omega) (by omega))
  refine ⟨by omega, ?_, btreeSorted_append_insert hsort_pair.1 hsort_pair.2 hlt_take hgt_drop,
    ?_, ?_, ?_⟩
  · intro _; rw [List.getElem_append_right (by rw [htake_len]; exact Nat.le_refl pos)]; simp [htake_len]
  · conv => rhs; rw [hsplit]
    simp only [sumVals_append, sumVals_cons]; omega
  · intro p hp; simp only [List.mem_append, List.mem_cons] at hp
    exact hp.elim (fun h1 => Or.inl (List.mem_of_mem_take h1))
      (fun h2 => h2.elim Or.inr (fun h3 => Or.inl (List.mem_of_mem_drop h3)))
  · intro py; conv => rhs; rw [hsplit]
    simp only [diffEval_append, diffEval_cons]; split <;> omega

theorem btree_ensure_key_hit_spec {col : List (Int × Int)} {key : Int} {pos : Nat}
    (hsort : BTreeSorted col) (hlt : pos < col.length) (heq : (col[pos]'hlt).1 = key) :
    pos < col.length ∧ (col[pos]'hlt).1 = key ∧ BTreeSorted col ∧
    sumVals col = sumVals col ∧ (∀ p ∈ col, p ∈ col ∨ p = (key, 0)) ∧
    (∀ py, diffEval col py = diffEval col py) :=
  ⟨hlt, heq, hsort, rfl, fun _ hp => Or.inl hp, fun _ => rfl⟩

/-! ### 4.3 `btree_entry_or_default` Backward Update (`col_mid.set pos (key, v')`) -/

private theorem list_set_eq_take_cons_drop {α : Type} (xs : List α) {pos : Nat}
    (hlt : pos < xs.length) (x : α) : xs.set pos x = xs.take pos ++ x :: xs.drop (pos + 1) := by
  have htake_len : (xs.take pos).length = pos := List.length_take_of_le (Nat.le_of_lt hlt)
  apply List.ext_getElem (by
    simp only [List.length_set, List.length_append, htake_len, List.length_cons, List.length_drop]
    omega)
  intro idx _ _
  by_cases hlt_idx : idx < pos
  · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by rw [htake_len]; exact hlt_idx), List.getElem_take]
  · by_cases heq_idx : pos = idx
    · subst idx
      rw [List.getElem_set_self, List.getElem_append_right (by rw [htake_len]; exact Nat.le_refl pos)]
      simp [htake_len]
    · rw [List.getElem_set_ne heq_idx, List.getElem_append_right (by rw [htake_len]; omega)]
      have hsub : idx - (xs.take pos).length = (idx - pos - 1) + 1 := by rw [htake_len]; omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

/-- Turnkey specification of updating `col_mid[pos]` from `(key, oldV)` to `(key, v')`:
    preserves `BTreeSorted`, updates `sumVals` by `v' - oldV`, and updates `diffEval`
    by `if key ≤ py then v' - oldV else 0`. -/
theorem btree_set_val_spec {col_mid : List (Int × Int)} {pos : Nat} {key v' : Int}
    (hsort : BTreeSorted col_mid) (hlt : pos < col_mid.length) (hkey : (col_mid[pos]'hlt).1 = key) :
    let col' := col_mid.set pos (key, v')
    col'.length = col_mid.length ∧ BTreeSorted col' ∧
    sumVals col' = sumVals col_mid + (v' - (col_mid[pos]'hlt).2) ∧
    (∀ p ∈ col', (∃ q ∈ col_mid, p.1 = q.1)) ∧
    (∀ py, diffEval col' py =
      diffEval col_mid py + (if key ≤ py then v' - (col_mid[pos]'hlt).2 else 0)) := by
  dsimp only
  let oldV := (col_mid[pos]'hlt).2
  have holdP : col_mid[pos]'hlt = (key, oldV) := Prod.ext hkey rfl
  have hsplit_mid : col_mid = col_mid.take pos ++ (key, oldV) :: col_mid.drop (pos + 1) := by
    conv => lhs; rw [← List.take_append_drop pos col_mid, List.drop_eq_getElem_cons hlt, holdP]
  have hsplit_new := list_set_eq_take_cons_drop col_mid hlt (key, v')
  have hkey_eq : ∀ idx (h1 : idx < (col_mid.set pos (key, v')).length),
      ((col_mid.set pos (key, v'))[idx]'h1).1 = (col_mid[idx]'(by simp at h1; exact h1)).1 := by
    intro idx _; by_cases heq : pos = idx
    · subst idx; simp [hkey]
    · simp [List.getElem_set_ne heq]
  have hsum_mid : sumVals col_mid =
      sumVals (col_mid.take pos) + oldV + sumVals (col_mid.drop (pos + 1)) := by
    conv => lhs; rw [hsplit_mid]
    simp only [sumVals_append, sumVals_cons]; omega
  have hdiff_mid : ∀ py, diffEval col_mid py =
      diffEval (col_mid.take pos) py + (if key ≤ py then oldV else 0) +
        diffEval (col_mid.drop (pos + 1)) py := by
    intro py; conv => lhs; rw [hsplit_mid]
    simp only [diffEval_append, diffEval_cons]; omega
  refine ⟨List.length_set, ?_, ?_, ?_, ?_⟩
  · unfold BTreeSorted at hsort ⊢; rw [List.pairwise_iff_getElem] at hsort ⊢
    intro a b ha hb hab; rw [hkey_eq a ha, hkey_eq b hb]
    exact hsort a b (by simp at ha; exact ha) (by simp at hb; exact hb) hab
  · change sumVals (col_mid.set pos (key, v')) = sumVals col_mid + (v' - oldV)
    rw [hsplit_new, hsum_mid]; simp only [sumVals_append, sumVals_cons]; omega
  · intro p hp; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨col_mid[idx]'(by simp at hidx; exact hidx), List.getElem_mem _, hkey_eq idx hidx⟩
  · intro py
    change diffEval (col_mid.set pos (key, v')) py =
      diffEval col_mid py + (if key ≤ py then v' - oldV else 0)
    rw [hsplit_new, hdiff_mid py]; simp only [diffEval_append, diffEval_cons]
    by_cases hpy : key ≤ py <;> (simp only [hpy, ↓reduceIte]; omega)

/-! ### 4.4 `btree_remove`: Left-Shift + `dropLast` (`vec_pop`) Removal at `pos` -/

/-- Loop invariant for shifting `col` left from `pos` (`pos < col.length`):
    `k` runs from `pos` while `k + 1 < col.length` via `buf := buf.set k buf[k + 1]`,
    exiting at `k + 1 = col.length`, after which `buf.dropLast` removes the duplicate tail. -/
def BTreeShiftLeftInv (col buf : List (Int × Int)) (pos k : Nat) : Prop :=
  pos ≤ k ∧ k < col.length ∧ buf.length = col.length ∧
  (∀ idx, idx < pos → (hb : idx < buf.length) → (hc : idx < col.length) →
    buf[idx]'hb = col[idx]'hc) ∧
  (∀ idx, pos ≤ idx → idx < k → (hb : idx < buf.length) → (hc : idx + 1 < col.length) →
    buf[idx]'hb = col[idx + 1]'hc) ∧
  (∀ idx, k < idx → (hb : idx < buf.length) → (hc : idx < col.length) →
    buf[idx]'hb = col[idx]'hc)

theorem btreeShiftLeftInv_init (col : List (Int × Int)) {pos : Nat} (hpos : pos < col.length) :
    BTreeShiftLeftInv col col pos pos :=
  ⟨Nat.le_refl pos, hpos, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega, fun _ _ _ _ => rfl⟩

theorem btreeShiftLeftInv_step {col buf : List (Int × Int)} {pos k : Nat}
    (hinv : BTreeShiftLeftInv col buf pos k) (hlt : k + 1 < col.length) {nextVal : Int × Int}
    (hnext : nextVal = buf[k + 1]'(by have := hinv.2.2.1; omega)) :
    BTreeShiftLeftInv col (buf.set k nextVal) pos (k + 1) := by
  rcases hinv with ⟨hpk, _, hlen, hpre, hmid, hpost⟩; subst hnext
  refine ⟨by omega, hlt, by simp [hlen], ?_, ?_, ?_⟩
  · intro idx hidx _ hc; rw [List.getElem_set_ne (by omega)]; exact hpre idx hidx (by omega) hc
  · intro idx hge hlt' _ hc
    by_cases heq : k = idx
    · subst idx; rw [List.getElem_set_self]; exact hpost (k + 1) (by omega) (by omega) hlt
    · rw [List.getElem_set_ne heq]; exact hmid idx hge (by omega) (by omega) hc
  · intro idx hgt _ hc; rw [List.getElem_set_ne (by omega)]; exact hpost idx (by omega) (by omega) hc

theorem btreeShiftLeftInv_exit_eq {col buf : List (Int × Int)} {pos k : Nat}
    (hinv : BTreeShiftLeftInv col buf pos k) (hend : col.length ≤ k + 1) :
    buf.dropLast = col.take pos ++ col.drop (pos + 1) := by
  rcases hinv with ⟨hpk, hkl, hlen, hpre, hmid, _⟩
  have htake_len : (col.take pos).length = pos := List.length_take_of_le (by omega)
  apply List.ext_getElem
  · simp only [List.length_dropLast, hlen, List.length_append, htake_len, List.length_drop]; omega
  · intro idx h1 _; rw [List.getElem_dropLast]; simp only [List.length_dropLast, hlen] at h1
    by_cases hlt : idx < pos
    · rw [hpre idx hlt (by omega) (by omega),
          List.getElem_append_left (by rw [htake_len]; exact hlt), List.getElem_take]
    · rw [hmid idx (by omega) (by omega) (by omega) (by omega),
          List.getElem_append_right (by rw [htake_len]; omega), List.getElem_drop]
      congr 1; rw [htake_len]; omega

/-- Turnkey specification of `btree_remove` when `pos < col.length` and `col[pos] = (key, oldVal)`:
    `col' = col.take pos ++ col.drop (pos + 1)` preserves `BTreeSorted`, subtracts `oldVal`
    from `sumVals`, and satisfies `diffEval col' py = diffEval col py - (if key ≤ py then oldVal else 0)`. -/
theorem btree_remove_at_spec {col col' : List (Int × Int)} {pos : Nat} {key oldVal : Int}
    (hsort : BTreeSorted col) (hlt : pos < col.length) (hkv : col[pos]'hlt = (key, oldVal))
    (hcol' : col' = col.take pos ++ col.drop (pos + 1)) :
    BTreeSorted col' ∧ sumVals col' = sumVals col - oldVal ∧
    (∀ p ∈ col', p ∈ col) ∧
    (∀ py, diffEval col' py = diffEval col py - (if key ≤ py then oldVal else 0)) := by
  subst hcol'
  have hsplit : col = col.take pos ++ (key, oldVal) :: col.drop (pos + 1) := by
    conv => lhs; rw [← List.take_append_drop pos col, List.drop_eq_getElem_cons hlt, hkv]
  have hsort_parts : BTreeSorted (col.take pos) ∧ BTreeSorted (col.drop (pos + 1)) ∧
      (∀ p ∈ col.take pos, p.1 < key) ∧ (∀ p ∈ col.drop (pos + 1), key < p.1) := by
    unfold BTreeSorted at hsort ⊢
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsort
    rcases hsort with ⟨h1, ⟨hgt, h2⟩, hcross⟩
    exact ⟨h1, h2, fun p hp => hcross p hp (key, oldVal) List.mem_cons_self, hgt⟩
  refine ⟨btreeSorted_append_drop hsort_parts.1 hsort_parts.2.1 hsort_parts.2.2.1 hsort_parts.2.2.2,
    ?_, ?_, ?_⟩
  · conv => rhs; rw [hsplit]
    simp only [sumVals_append, sumVals_cons]; omega
  · intro p hp; rw [hsplit]
    exact (List.mem_append.mp hp).elim (List.mem_append_left _)
      (fun hp2 => List.mem_append_right _ (List.mem_cons_of_mem _ hp2))
  · intro py; conv => rhs; rw [hsplit]
    simp only [diffEval_append, diffEval_cons]
    by_cases hpy : key ≤ py <;> (simp only [hpy, ↓reduceIte]; omega)

/-- Specialization of `btree_remove_at_spec` when `oldVal = 0` (`if *end == 0 { col.remove(...) }`):
    both `sumVals` and `diffEval` are completely unchanged! -/
theorem btree_remove_zero_spec {col col' : List (Int × Int)} {pos : Nat} {key : Int}
    (hsort : BTreeSorted col) (hlt : pos < col.length) (hkv : col[pos]'hlt = (key, 0))
    (hcol' : col' = col.take pos ++ col.drop (pos + 1)) :
    BTreeSorted col' ∧ sumVals col' = sumVals col ∧ (∀ p ∈ col', p ∈ col) ∧
    (∀ py, diffEval col' py = diffEval col py) := by
  obtain ⟨hs, hsum, hmem, hdiff⟩ := btree_remove_at_spec hsort hlt hkv hcol'
  refine ⟨hs, by omega, hmem, fun py => ?_⟩; rw [hdiff py]; split <;> omega

/-- Uniqueness of `btree_find_pos` when `key` is present at `pos₀` in a `BTreeSorted` vector. -/
theorem btreeFindPosPost_eq_of_key_eq {col : List (Int × Int)} {key : Int} {pos pos₀ : Nat}
    (hsort : BTreeSorted col) (hfind : BTreeFindPosPost col key pos)
    (hlt₀ : pos₀ < col.length) (hkey₀ : (col[pos₀]'hlt₀).1 = key) : pos = pos₀ := by
  rcases hfind with ⟨hpos_le, hprev, hge⟩
  by_cases h1 : pos₀ < pos
  · have := hprev pos₀ h1 hlt₀; omega
  · by_cases h2 : pos < pos₀
    · have hpos_lt : pos < col.length := by omega
      have := List.pairwise_iff_getElem.mp hsort pos pos₀ hpos_lt hlt₀ h2
      have := hge hpos_lt; omega
    · omega

/-- Postcondition of `BTreeMap` entry delta addition (`*col.entry(key).or_default() += delta`),
    with or without subsequent removal of a `0`-valued entry. -/
def BTreeAddDeltaPost (col col' : List (Int × Int)) (key delta : Int) : Prop :=
  BTreeSorted col' ∧ sumVals col' = sumVals col + delta ∧
  (∀ p ∈ col', (∃ q ∈ col, p.1 = q.1) ∨ p.1 = key) ∧
  (∀ py, diffEval col' py = diffEval col py + (if key ≤ py then delta else 0))

theorem btreeAddDeltaPost_of_hit {col : List (Int × Int)} {pos : Nat} {key delta : Int}
    (hsort : BTreeSorted col) (hlt : pos < col.length) (hkey : (col[pos]'hlt).1 = key) :
    BTreeAddDeltaPost col (col.set pos (key, (col[pos]'hlt).2 + delta)) key delta := by
  obtain ⟨_, hs, hsum, hmem, hdiff⟩ :=
    btree_set_val_spec hsort hlt hkey (v' := (col[pos]'hlt).2 + delta)
  refine ⟨hs, by omega, fun p hp => Or.inl (hmem p hp), fun py => ?_⟩
  rw [hdiff py]; split <;> omega

theorem btreeAddDeltaPost_of_miss {col col_mid : List (Int × Int)} {pos : Nat} {key delta : Int}
    (hsort : BTreeSorted col) (hfind : BTreeFindPosPost col key pos)
    (hmiss : pos = col.length ∨ ∃ hlt : pos < col.length, key < (col[pos]'hlt).1)
    (hmid : col_mid = col.take pos ++ (key, 0) :: col.drop pos) :
    ∃ hlt_mid : pos < col_mid.length,
      col_mid[pos]'hlt_mid = (key, 0) ∧
      BTreeAddDeltaPost col (col_mid.set pos (key, delta)) key delta ∧
      BTreeAddDeltaPost col (col_mid.set pos (key, 0 + delta)) key delta := by
  obtain ⟨hlt_mid, hget_mid, hs_mid, hsum_mid, hmem_mid, hdiff_mid⟩ :=
    btree_insert_zero_at_spec hsort hfind hmiss hmid
  have hkv := hget_mid hlt_mid
  have hkey_mid : (col_mid[pos]'hlt_mid).1 = key := by rw [hkv]
  have hval_mid : (col_mid[pos]'hlt_mid).2 = 0 := by rw [hkv]
  obtain ⟨_, hs', hsum', hmem', hdiff'⟩ := btree_set_val_spec hs_mid hlt_mid hkey_mid (v' := delta)
  have hpost : BTreeAddDeltaPost col (col_mid.set pos (key, delta)) key delta := by
    refine ⟨hs', by omega, ?_, fun py => ?_⟩
    · intro p hp; obtain ⟨q, hq, hpq⟩ := hmem' p hp
      exact (hmem_mid q hq).elim (fun hq_col => Or.inl ⟨q, hq_col, hpq⟩) (fun hq0 => by subst hq0; exact Or.inr hpq)
    · rw [hdiff' py, hdiff_mid py, hval_mid]; split <;> omega
  have h0 : (0 : Int) + delta = delta := by omega
  exact ⟨hlt_mid, hkv, hpost, by rwa [h0]⟩

theorem btreeAddDeltaPost_remove_zero {col col₁ col₂ : List (Int × Int)}
    {key delta : Int} {pos : Nat} {rkey : Int}
    (h1 : BTreeAddDeltaPost col col₁ key delta) (hlt : pos < col₁.length)
    (hkv : col₁[pos]'hlt = (rkey, 0)) (hcol₂ : col₂ = col₁.take pos ++ col₁.drop (pos + 1)) :
    BTreeAddDeltaPost col col₂ key delta := by
  rcases h1 with ⟨hs1, hsum1, hmem1, hdiff1⟩
  obtain ⟨hs2, hsum2, hmem2, hdiff2⟩ := btree_remove_zero_spec hs1 hlt hkv hcol₂
  exact ⟨hs2, hsum2.trans hsum1, fun p hp => hmem1 p (hmem2 p hp),
    fun py => (hdiff2 py).trans (hdiff1 py)⟩

/-! ### `Int`-Indexed Shift Invariants for `btree_insert_zero_at` & `btree_remove` -/

def BTreeShiftRightInvInt (col buf : List (Int × Int)) (pos k : Int) : Prop :=
  0 ≤ pos ∧ 0 ≤ k ∧ BTreeShiftRightInv col buf pos.toNat k.toNat
def BTreeShiftLeftInvInt (col buf : List (Int × Int)) (pos k : Int) : Prop :=
  0 ≤ pos ∧ 0 ≤ k ∧ BTreeShiftLeftInv col buf pos.toNat k.toNat

theorem btreeShiftRightInvInt_init (col : List (Int × Int)) (dummy : Int × Int)
    {pos : Int} (hpos0 : 0 ≤ pos) (hpos : pos ≤ (col.length : Int)) :
    BTreeShiftRightInvInt col (col ++ [dummy]) pos (col.length : Int) :=
  ⟨hpos0, by omega, by simpa using btreeShiftRightInv_init col dummy (pos := pos.toNat) (by omega)⟩

theorem btreeShiftRightInvInt_step {col buf : List (Int × Int)} {pos k : Int}
    (hinv : BTreeShiftRightInvInt col buf pos k) (hgt : pos < k) {prev : Int × Int}
    (hkm1_lt : (k - 1).toNat < buf.length := by
      have := hinv.1; have := hinv.2.2.2.1; have := hinv.2.2.2.2.1; omega)
    (hprev : prev = buf[(k - 1).toNat]'hkm1_lt) :
    BTreeShiftRightInvInt col (buf.set k.toNat prev) pos (k - 1) := by
  rcases hinv with ⟨hp0, _, hnat⟩; have hkm1 : (k - 1).toNat = k.toNat - 1 := by omega
  have hprev' : prev = buf[k.toNat - 1]'(by have := hnat.2.1; have := hnat.2.2.1; omega) := by
    simp only [← hkm1]; exact hprev
  refine ⟨hp0, by omega, ?_⟩; rw [hkm1]; exact btreeShiftRightInv_step hnat (by omega) hprev'

theorem btreeShiftRightInvInt_exit_eq {col buf : List (Int × Int)} {pos k : Int}
    (hinv : BTreeShiftRightInvInt col buf pos k) (hend : ¬ (pos < k)) (val : Int × Int) :
    buf.set pos.toNat val = col.take pos.toNat ++ val :: col.drop pos.toNat :=
  btreeShiftRightInv_exit_eq hinv.2.2 (by have := hinv.1; have := hinv.2.1; omega) val

theorem btreeShiftLeftInvInt_init (col : List (Int × Int)) {pos : Int}
    (hpos0 : 0 ≤ pos) (hpos : pos < (col.length : Int)) :
    BTreeShiftLeftInvInt col col pos pos :=
  ⟨hpos0, hpos0, btreeShiftLeftInv_init col (by omega)⟩

theorem btreeShiftLeftInvInt_step {col buf : List (Int × Int)} {pos k : Int}
    (hinv : BTreeShiftLeftInvInt col buf pos k) (hlt : k + 1 < (col.length : Int)) {nextVal : Int × Int}
    (hkp1_lt : (k + 1).toNat < buf.length := by have := hinv.2.1; have := hinv.2.2.2.2.1; omega)
    (hnext : nextVal = buf[(k + 1).toNat]'hkp1_lt) :
    BTreeShiftLeftInvInt col (buf.set k.toNat nextVal) pos (k + 1) := by
  rcases hinv with ⟨hp0, hk0, hnat⟩; have hkp1 : (k + 1).toNat = k.toNat + 1 := toNat_add_one hk0
  have hnext' : nextVal = buf[k.toNat + 1]'(by have := hnat.2.2.1; omega) := by
    simp only [← hkp1]; exact hnext
  refine ⟨hp0, by omega, ?_⟩; rw [hkp1]; exact btreeShiftLeftInv_step hnat (by omega) hnext'

theorem btreeShiftLeftInvInt_exit_eq {col buf : List (Int × Int)} {pos k : Int}
    (hinv : BTreeShiftLeftInvInt col buf pos k) (hend : ¬ (k + 1 < (col.length : Int))) :
    buf.dropLast = col.take pos.toNat ++ col.drop (pos.toNat + 1) :=
  btreeShiftLeftInv_exit_eq hinv.2.2 (by have := hinv.2.1; omega)

/-! ## 5. Sweep-Line Slice Overlap, Event Deltas, & `part1` Loop Invariants -/

/-- Recursive y-sweep accumulator matching `for (&y, &v) in col.iter()`:
    sums interval lengths `y - lastY` wherever running coverage `1 < sum`. -/
def overlapSliceAux (entries : List (Int × Int)) (sum lastY : Int) : Int :=
  match entries with
  | [] => 0
  | (y, v) :: rest => (if 1 < sum then y - lastY else 0) + overlapSliceAux rest (sum + v) y

/-- Total length of y-intervals with coverage `> 1` in a sorted difference-array map. -/
def overlapSliceLen (entries : List (Int × Int)) : Int :=
  overlapSliceAux entries 0 0

@[simp] theorem overlapSliceAux_nil (sum lastY : Int) : overlapSliceAux [] sum lastY = 0 := rfl

@[simp] theorem overlapSliceAux_cons (y v : Int) (rest : List (Int × Int)) (sum lastY : Int) :
    overlapSliceAux ((y, v) :: rest) sum lastY =
      (if 1 < sum then y - lastY else 0) + overlapSliceAux rest (sum + v) y := rfl

theorem overlapSliceAux_eq_overlapColCount (entries : List (Int × Int)) (lo hi sum lastY : Int)
    (hsort : BTreeSorted entries) (hle : lo ≤ hi)
    (hkeys : ∀ p ∈ entries, lo ≤ p.1 ∧ p.1 ≤ hi)
    (hbal : sum + sumVals entries = 0) (hlast : 1 < sum → lastY = lo) :
    overlapSliceAux entries sum lastY =
      overlapColCount (fun py => decide (1 < sum + diffEval entries py)) lo hi := by
  induction entries generalizing lo sum lastY with
  | nil =>
    simp only [sumVals_nil, Int.add_zero] at hbal; subst sum
    simp only [overlapSliceAux_nil, Int.zero_add, diffEval_nil]
    exact (overlapColCount_const_false (fun _ _ _ => by decide)).symm
  | cons kv rest ih =>
    rcases kv with ⟨y, v⟩
    have hy : lo ≤ y ∧ y ≤ hi := hkeys (y, v) List.mem_cons_self
    have hrest_keys : ∀ p ∈ rest, y ≤ p.1 ∧ p.1 ≤ hi := fun p hp => by
      have := List.rel_of_pairwise_cons hsort hp
      have := hkeys p (List.mem_cons_of_mem (y, v) hp); omega
    have hrest_bal : (sum + v) + sumVals rest = 0 := by simp only [sumVals_cons] at hbal; omega
    have hih := ih y (sum + v) y (List.Pairwise.tail hsort) hy.2 hrest_keys hrest_bal (fun _ => rfl)
    unfold overlapColCount at hih ⊢; rw [count_intRange_split hy.1 hy.2]
    have hleft_eval : ∀ py ∈ intRange lo y, diffEval ((y, v) :: rest) py = 0 := by
      intro py hpy; rw [mem_intRange_iff] at hpy; apply diffEval_eq_zero_of_gt
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact hpy.2
      · have := List.rel_of_pairwise_cons hsort hp'; omega
    have hleft_cnt :
        (((intRange lo y).filter (fun py => decide (1 < sum + diffEval ((y, v) :: rest) py))).length : Int) =
          if 1 < sum then y - lo else 0 := by
      rw [list_filter_congr_mem (Q := fun _ => decide (1 < sum))]
      · by_cases hs : 1 < sum
        · simp only [hs, ↓reduceIte]; exact count_intRange_const_true hy.1 _ (fun _ _ => rfl)
        · simp only [hs, ↓reduceIte]; exact count_intRange_const_false _ (fun _ _ => rfl)
      · intro py hpy; rw [hleft_eval py hpy, Int.add_zero]
    have hright_congr :
        (intRange y hi).filter (fun py => decide (1 < sum + diffEval ((y, v) :: rest) py)) =
          (intRange y hi).filter (fun py => decide (1 < (sum + v) + diffEval rest py)) := by
      apply list_filter_congr_mem; intro py hpy; rw [mem_intRange_iff] at hpy
      simp only [diffEval_cons, hpy.1, ↓reduceIte]
      have hassoc : sum + (v + diffEval rest py) = (sum + v) + diffEval rest py := by omega
      rw [hassoc]
    rw [hleft_cnt, hright_congr, ← hih, overlapSliceAux_cons]
    by_cases hs : 1 < sum <;> simp [hs, hlast]

/-- Key 1D y-sweep characterization: on a balanced (`sumVals entries = 0`), `BTreeSorted` column
    whose keys lie in `[yMin, yMax]`, `overlapSliceLen entries` equals the exact count of lattice
    rows `py ∈ [yMin, yMax)` with `1 < diffEval entries py`. -/
theorem overlapSliceLen_eq_overlapColCount (entries : List (Int × Int)) (yMin yMax : Int)
    (hsort : BTreeSorted entries) (hle : yMin ≤ yMax)
    (hkeys : ∀ p ∈ entries, yMin ≤ p.1 ∧ p.1 ≤ yMax) (hbal : sumVals entries = 0) :
    overlapSliceLen entries =
      overlapColCount (fun py => decide (1 < diffEval entries py)) yMin yMax := by
  simpa [overlapSliceLen, Int.zero_add] using
    overlapSliceAux_eq_overlapColCount entries yMin yMax 0 0 hsort hle hkeys
      (by omega) (fun h => by omega)

/-! ### Event Deltas, Prefix Sums, and Lattice Coverage Equivalence -/

/-- Coverage delta contributed by a single sweep-line event `ev = (x, (y, dh))` to row `py`. -/
def eventDelta (ev : Event) (py : Int) : Int :=
  if 0 < ev.2.2 then
    if ev.2.1 ≤ py ∧ py < ev.2.1 + ev.2.2 then 1 else 0
  else
    if ev.2.1 ≤ py ∧ py < ev.2.1 - ev.2.2 then -1 else 0

/-- Total coverage delta from a list of sweep-line events at row `py`. -/
def eventsSum (evs : List Event) (py : Int) : Int :=
  evs.foldl (fun acc ev => acc + eventDelta ev py) 0

@[simp] theorem eventsSum_nil (py : Int) : eventsSum [] py = 0 := rfl

@[simp] theorem eventsSum_cons (ev : Event) (evs : List Event) (py : Int) :
    eventsSum (ev :: evs) py = eventDelta ev py + eventsSum evs py := by
  unfold eventsSum; simp only [List.foldl_cons]
  rw [foldl_int_add_init (fun e => eventDelta e py) evs (0 + eventDelta ev py)]; omega

theorem eventsSum_append (xs ys : List Event) (py : Int) :
    eventsSum (xs ++ ys) py = eventsSum xs py + eventsSum ys py :=
  foldl_int_add_append (fun (e : Event) => eventDelta e py) xs ys

theorem eventsSum_perm {xs ys : List Event} (h : List.Perm xs ys) (py : Int) :
    eventsSum xs py = eventsSum ys py := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [eventsSum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem eventsSum_take_succ (evs : List Event) {j : Nat} (hj : j < evs.length) (py : Int) :
    eventsSum (evs.take (j + 1)) py = eventsSum (evs.take j) py + eventDelta (evs[j]'hj) py := by
  have htake : evs.take (j + 1) = evs.take j ++ [evs[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  rw [htake, eventsSum_append, eventsSum_cons, eventsSum_nil, Int.add_zero]

/-- Fundamental sweep-line identity: summing all events in `mkEvents rects` with `.1 ≤ x`
    yields `coverCount rects x py`. -/
theorem eventsSum_mkEvents_filter (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r)
    (x py : Int) :
    eventsSum ((mkEvents rects).filter (fun ev => decide (ev.1 ≤ x))) py =
      coverCount rects x py := by
  induction rects with
  | nil => rfl
  | cons r rs ih =>
    have hr : ValidRect r := hvalid r List.mem_cons_self
    simp only [mkEvents_cons, List.filter_append, eventsSum_append]
    rw [coverCount_cons, ih (fun r' hr' => hvalid r' (List.mem_cons_of_mem r hr'))]; congr 1
    unfold ValidRect at hr
    have hhpos : 0 < r.h := hr.2
    have hhneg : ¬ (0 < -r.h) := by omega
    unfold mkRectEvents; simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
    by_cases h1 : r.x ≤ x
    · by_cases h2 : r.x + r.w ≤ x
      · simp only [h1, h2, ↓reduceIte, eventsSum_cons, eventsSum_nil, Int.add_zero]
        have hnotcov : ¬ rectCovers r x py := by unfold rectCovers; omega
        simp only [hnotcov, ↓reduceIte, eventDelta, hhpos, hhneg]
        have hsub : r.y - -r.h = r.y + r.h := by omega
        rw [hsub]; by_cases hy : r.y ≤ py ∧ py < r.y + r.h <;> simp [hy]
      · simp only [h1, h2, ↓reduceIte, eventsSum_cons, eventsSum_nil, Int.add_zero]
        simp only [eventDelta, rectCovers, hhpos, ↓reduceIte]
        by_cases hy : r.y ≤ py ∧ py < r.y + r.h
        · simp [h1, show x < r.x + r.w by omega, hy]
        · simp [hy]
    · have h2 : ¬ (r.x + r.w ≤ x) := by omega
      have hnotcov : ¬ rectCovers r x py := by unfold rectCovers; omega
      simp [h1, h2, hnotcov]

/-- On an `x`-sorted event list `evs`, any prefix `evs.take j` split between `≤ x` and `> x`
    coincides with `evs.filter (fun ev => decide (ev.1 ≤ x))`. -/
theorem take_eq_filter_of_sorted (evs : List Event) (hsort : evs.Pairwise (fun a b => a.1 ≤ b.1))
    (j : Nat) (hj : j ≤ evs.length) (x : Int)
    (hle : ∀ k, k < j → (hk : k < evs.length) → (evs[k]'hk).1 ≤ x)
    (hgt : ∀ (hjlt : j < evs.length), x < (evs[j]'hjlt).1) :
    evs.take j = evs.filter (fun ev => decide (ev.1 ≤ x)) := by
  induction j generalizing evs with
  | zero =>
    simp only [List.take_zero]; symm; rw [List.filter_eq_nil_iff]
    intro ev hev; simp only [decide_eq_true_eq]
    cases evs with
    | nil => simp at hev
    | cons e rest =>
      have h0 : x < e.1 := hgt (by simp)
      rcases List.mem_cons.mp hev with rfl | hmem
      · omega
      · have := List.rel_of_pairwise_cons hsort hmem; omega
  | succ j' ih =>
    cases evs with
    | nil => simp at hj
    | cons e rest =>
      have hj' : j' ≤ rest.length := by simp at hj; omega
      have he : e.1 ≤ x := hle 0 (Nat.zero_lt_succ j') (by simp)
      simp only [List.take_succ_cons, List.filter_cons, decide_eq_true_eq, he, ↓reduceIte]
      congr 1
      exact ih rest hsort.tail hj'
        (fun k hk hk_len => hle (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk_len))
        (fun hjlt => hgt (Nat.succ_lt_succ hjlt))

/-- Between consecutive event columns (`loX` and `hiX`), `coverCount rects px py` is constant
    for all `px ∈ [loX, hiX)`. -/
theorem coverCount_const_between (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r)
    (evs : List Event) (hperm : List.Perm (mkEvents rects) evs)
    (hsort : evs.Pairwise (fun a b => a.1 ≤ b.1))
    (i : Nat) (hi : i ≤ evs.length) (loX hiX py : Int)
    (hprev : ∀ k, k < i → (hk : k < evs.length) → (evs[k]'hk).1 ≤ loX)
    (hnext : ∀ (hilt : i < evs.length), hiX ≤ (evs[i]'hilt).1)
    (px : Int) (hpx : loX ≤ px ∧ px < hiX) :
    coverCount rects px py = coverCount rects loX py := by
  rw [← eventsSum_mkEvents_filter rects hvalid px py,
      ← eventsSum_mkEvents_filter rects hvalid loX py,
      eventsSum_perm (List.Perm.filter _ hperm), eventsSum_perm (List.Perm.filter _ hperm)]
  have heq1 : evs.filter (fun ev => decide (ev.1 ≤ px)) = evs.take i :=
    (take_eq_filter_of_sorted evs hsort i hi px
      (fun k hk hk_len => Int.le_trans (hprev k hk hk_len) hpx.1)
      (fun hilt => Int.lt_of_lt_of_le hpx.2 (hnext hilt))).symm
  have heq2 : evs.filter (fun ev => decide (ev.1 ≤ loX)) = evs.take i :=
    (take_eq_filter_of_sorted evs hsort i hi loX hprev
      (fun hilt => Int.lt_of_lt_of_le (Int.lt_of_le_of_lt hpx.1 hpx.2) (hnext hilt))).symm
  rw [heq1, heq2]

/-- Bounding-box-free key invariant for `col`: every key in `col` is `r.y` or `r.y + r.h`
    for some rectangle `r ∈ rects`. -/
def ColKeysFromRects (rects : List Rect) (col : List (Int × Int)) : Prop :=
  ∀ p ∈ col, ∃ r ∈ rects, p.1 = r.y ∨ p.1 = r.y + r.h

theorem colKeysFromRects_nil (rects : List Rect) : ColKeysFromRects rects [] :=
  fun _ hp => False.elim (List.not_mem_nil hp)

theorem colKeysFromRects_in_bbox {rects : List Rect} {col : List (Int × Int)}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hkeys : ColKeysFromRects rects col)
    {yMin yMax : Int} (hy_bbox : ∀ r ∈ rects, yMin ≤ r.y ∧ r.y + r.h ≤ yMax) :
    ∀ p ∈ col, yMin ≤ p.1 ∧ p.1 ≤ yMax := by
  intro p hp; obtain ⟨r, hr_mem, hpy⟩ := hkeys p hp
  have hr_val := hvalid r hr_mem; have hr_bb := hy_bbox r hr_mem
  unfold ValidRect at hr_val; rcases hpy with h1 | h2 <;> omega

theorem mem_mkEvents_cases {rects : List Rect} {ev : Event} (hev : ev ∈ mkEvents rects) :
    ∃ r ∈ rects, ev = (r.x, (r.y, r.h)) ∨ ev = (r.x + r.w, (r.y, -r.h)) := by
  unfold mkEvents at hev; rw [List.mem_flatMap] at hev
  obtain ⟨r, hr, hev_r⟩ := hev; unfold mkRectEvents at hev_r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_r
  exact ⟨r, hr, hev_r⟩

theorem event_x_in_bbox {rects : List Rect} (hvalid : ∀ r ∈ rects, ValidRect r)
    {xMin xMax yMin yMax : Int}
    (hbbox : ∀ r ∈ rects, xMin ≤ r.x ∧ r.x + r.w ≤ xMax ∧ yMin ≤ r.y ∧ r.y + r.h ≤ yMax)
    {ev : Event} (hev : ev ∈ mkEvents rects) : xMin ≤ ev.1 ∧ ev.1 ≤ xMax := by
  obtain ⟨r, hr_mem, hcases⟩ := mem_mkEvents_cases hev
  have hr_val := hvalid r hr_mem; have hr_bb := hbbox r hr_mem
  unfold ValidRect at hr_val; rcases hcases with rfl | rfl <;> (dsimp only; omega)

theorem event_pos_branch_diff_eq {col col₁ col₂ : List (Int × Int)} {x y h : Int}
    (hpos : 0 < h) (h1 : BTreeAddDeltaPost col col₁ y 1)
    (h2 : BTreeAddDeltaPost col₁ col₂ (y + h) (-1)) :
    BTreeSorted col₂ ∧ sumVals col₂ = sumVals col ∧
    (∀ py, diffEval col₂ py = diffEval col py + eventDelta (x, (y, h)) py) := by
  rcases h1 with ⟨_, hsum1, _, hdiff1⟩; rcases h2 with ⟨hs2, hsum2, _, hdiff2⟩
  refine ⟨hs2, by omega, fun py => ?_⟩
  rw [hdiff2 py, hdiff1 py]; unfold eventDelta; dsimp only; simp only [hpos, ↓reduceIte]
  by_cases hy1 : y ≤ py <;> by_cases hy2 : y + h ≤ py <;>
    by_cases hy3 : y ≤ py ∧ py < y + h <;> simp [hy1, hy2, hy3] <;> omega

theorem event_neg_branch_diff_eq {col col₁ col₂ : List (Int × Int)} {x y h : Int}
    (hneg : ¬ (0 < h)) (h1 : BTreeAddDeltaPost col col₁ y (-1))
    (h2 : BTreeAddDeltaPost col₁ col₂ (y - h) 1) :
    BTreeSorted col₂ ∧ sumVals col₂ = sumVals col ∧
    (∀ py, diffEval col₂ py = diffEval col py + eventDelta (x, (y, h)) py) := by
  rcases h1 with ⟨_, hsum1, _, hdiff1⟩; rcases h2 with ⟨hs2, hsum2, _, hdiff2⟩
  refine ⟨hs2, by omega, fun py => ?_⟩
  rw [hdiff2 py, hdiff1 py]; unfold eventDelta; dsimp only; simp only [hneg, ↓reduceIte]
  by_cases hy1 : y ≤ py <;> by_cases hy2 : y - h ≤ py <;>
    by_cases hy3 : y ≤ py ∧ py < y - h <;> simp [hy1, hy2, hy3] <;> omega

theorem colKeysFromRects_of_event_pos {rects : List Rect} {col col₁ col₂ : List (Int × Int)}
    {x y h : Int} (hvalid : ∀ r ∈ rects, ValidRect r) (hkeys : ColKeysFromRects rects col)
    (hev : (x, (y, h)) ∈ mkEvents rects) (hpos : 0 < h)
    (h1 : BTreeAddDeltaPost col col₁ y 1) (h2 : BTreeAddDeltaPost col₁ col₂ (y + h) (-1)) :
    ColKeysFromRects rects col₂ := by
  obtain ⟨r, hr_mem, hcases⟩ := mem_mkEvents_cases hev
  have hr_val := hvalid r hr_mem; unfold ValidRect at hr_val
  have hyh : y = r.y ∧ h = r.h := hcases.elim
    (fun heq => by injection heq with _ hp; injection hp with hy hh; exact ⟨hy, hh⟩)
    (fun heq => by injection heq with _ hp; injection hp with _ hh; omega)
  intro p hp
  refine (h2.2.2.1 p hp).elim (fun ⟨q, hq, hpq⟩ => (h1.2.2.1 q hq).elim
    (fun ⟨q0, hq0, hqq0⟩ => let ⟨r', hr', hk'⟩ := hkeys q0 hq0; ⟨r', hr', by rw [hpq, hqq0]; exact hk'⟩)
    (fun hqeq => ⟨r, hr_mem, Or.inl (by rw [hpq, hqeq, hyh.1])⟩))
    (fun hpeq => ⟨r, hr_mem, Or.inr (by rw [hpeq, hyh.1, hyh.2])⟩)

theorem colKeysFromRects_of_event_neg {rects : List Rect} {col col₁ col₂ : List (Int × Int)}
    {x y h : Int} (hvalid : ∀ r ∈ rects, ValidRect r) (hkeys : ColKeysFromRects rects col)
    (hev : (x, (y, h)) ∈ mkEvents rects) (hneg : ¬ (0 < h))
    (h1 : BTreeAddDeltaPost col col₁ y (-1)) (h2 : BTreeAddDeltaPost col₁ col₂ (y - h) 1) :
    ColKeysFromRects rects col₂ := by
  obtain ⟨r, hr_mem, hcases⟩ := mem_mkEvents_cases hev
  have hr_val := hvalid r hr_mem; unfold ValidRect at hr_val
  have hyh : y = r.y ∧ y - h = r.y + r.h := hcases.elim
    (fun heq => by injection heq with _ hp; injection hp with _ hh; omega)
    (fun heq => by injection heq with _ hp; injection hp with hy hh; exact ⟨hy, by omega⟩)
  intro p hp
  refine (h2.2.2.1 p hp).elim (fun ⟨q, hq, hpq⟩ => (h1.2.2.1 q hq).elim
    (fun ⟨q0, hq0, hqq0⟩ => let ⟨r', hr', hk'⟩ := hkeys q0 hq0; ⟨r', hr', by rw [hpq, hqq0]; exact hk'⟩)
    (fun hqeq => ⟨r, hr_mem, Or.inl (by rw [hpq, hqeq, hyh.1])⟩))
    (fun hpeq => ⟨r, hr_mem, Or.inr (by rw [hpeq, hyh.2])⟩)

/-! ### 5.1 Inner Event Loop Invariant (`Part1ColEventsInv`) -/

/-- Loop invariant for the inner column-event loop
    `while j < events.len() { let (nextx, (y, h)) = events[j]; if nextx != x { break; } ... j += 1; }`. -/
def Part1ColEventsInv (rects : List Rect) (events : List Event) (x : Int) (i : Nat)
    (col : List (Int × Int)) (j : Nat) : Prop :=
  i ≤ j ∧ j ≤ events.length ∧ BTreeSorted col ∧ ColKeysFromRects rects col ∧ sumVals col = 0 ∧
  (∀ py, diffEval col py = eventsSum (events.take j) py) ∧
  (∀ k, k < j → (hk : k < events.length) → (events[k]'hk).1 ≤ x)

/-- Postcondition established when the inner column-event loop exits. -/
def Part1ColEventsPost (rects : List Rect) (events : List Event) (x : Int) (i : Nat)
    (col : List (Int × Int)) (j : Nat) : Prop :=
  i < j ∧ j ≤ events.length ∧ BTreeSorted col ∧ ColKeysFromRects rects col ∧ sumVals col = 0 ∧
  (∀ py, diffEval col py = eventsSum (events.take j) py) ∧
  (∀ k, k < j → (hk : k < events.length) → (events[k]'hk).1 ≤ x) ∧
  (∀ (hjlt : j < events.length), x < (events[j]'hjlt).1)

theorem part1ColEventsInv_init {rects : List Rect} {events : List Event} {x : Int}
    {i : Nat} {col : List (Int × Int)} (hi : i ≤ events.length)
    (hsort : BTreeSorted col) (hkeys : ColKeysFromRects rects col) (hbal : sumVals col = 0)
    (hdiff : ∀ py, diffEval col py = eventsSum (events.take i) py)
    (hprev : ∀ k, k < i → (hk : k < events.length) → (events[k]'hk).1 ≤ x) :
    Part1ColEventsInv rects events x i col i :=
  ⟨Nat.le_refl i, hi, hsort, hkeys, hbal, hdiff, hprev⟩

theorem part1ColEventsInv_step_pos {rects : List Rect} {events : List Event}
    {x y h : Int} {i j : Nat} {col col₁ col₂ : List (Int × Int)}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1ColEventsInv rects events x i col j) (hj : j < events.length)
    (hev : events[j]'hj = (x, (y, h))) (hpos : 0 < h)
    (h1 : BTreeAddDeltaPost col col₁ y 1) (h2 : BTreeAddDeltaPost col₁ col₂ (y + h) (-1)) :
    Part1ColEventsInv rects events x i col₂ (j + 1) := by
  rcases hinv with ⟨hij, _, _, hkeys, hbal, hdiff, hprev⟩
  obtain ⟨hs2, hsum2, hdiff2⟩ := event_pos_branch_diff_eq (x := x) hpos h1 h2
  have hev_mem : (x, (y, h)) ∈ mkEvents rects := hperm.symm.subset (hev ▸ List.getElem_mem hj)
  refine ⟨by omega, by omega, hs2, colKeysFromRects_of_event_pos hvalid hkeys hev_mem hpos h1 h2,
    by omega, fun py => by rw [hdiff2 py, hdiff py, eventsSum_take_succ events hj py, hev], ?_⟩
  intro k hk hk_len
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · exact hprev k hlt hk_len
  · rw [hev]; exact Int.le_refl x

theorem part1ColEventsInv_step_neg {rects : List Rect} {events : List Event}
    {x y h : Int} {i j : Nat} {col col₁ col₂ : List (Int × Int)}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1ColEventsInv rects events x i col j) (hj : j < events.length)
    (hev : events[j]'hj = (x, (y, h))) (hneg : ¬ (0 < h))
    (h1 : BTreeAddDeltaPost col col₁ y (-1)) (h2 : BTreeAddDeltaPost col₁ col₂ (y - h) 1) :
    Part1ColEventsInv rects events x i col₂ (j + 1) := by
  rcases hinv with ⟨hij, _, _, hkeys, hbal, hdiff, hprev⟩
  obtain ⟨hs2, hsum2, hdiff2⟩ := event_neg_branch_diff_eq (x := x) hneg h1 h2
  have hev_mem : (x, (y, h)) ∈ mkEvents rects := hperm.symm.subset (hev ▸ List.getElem_mem hj)
  refine ⟨by omega, by omega, hs2, colKeysFromRects_of_event_neg hvalid hkeys hev_mem hneg h1 h2,
    by omega, fun py => by rw [hdiff2 py, hdiff py, eventsSum_take_succ events hj py, hev], ?_⟩
  intro k hk hk_len
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · exact hprev k hlt hk_len
  · rw [hev]; exact Int.le_refl x

theorem part1ColEventsInv_exit_end {rects : List Rect} {events : List Event}
    {x : Int} {i j : Nat} {col : List (Int × Int)} (hi_lt : i < events.length)
    (hinv : Part1ColEventsInv rects events x i col j) (hge : events.length ≤ j) :
    Part1ColEventsPost rects events x i col j := by
  rcases hinv with ⟨hij, hjle, hs, hk, hb, hd, hp⟩
  exact ⟨by omega, hjle, hs, hk, hb, hd, hp, fun _ => by omega⟩

theorem part1ColEventsInv_exit_ne {rects : List Rect} {events : List Event}
    {x : Int} {i j : Nat} {col : List (Int × Int)}
    (hsort_ev : events.Pairwise (fun a b => a.1 ≤ b.1))
    (hi_lt : i < events.length) (hx_eq : x = (events[i]'hi_lt).1)
    (hinv : Part1ColEventsInv rects events x i col j)
    (hj_lt : j < events.length) (hne : (events[j]'hj_lt).1 ≠ x) :
    Part1ColEventsPost rects events x i col j := by
  rcases hinv with ⟨hij, hjle, hs, hk, hb, hd, hp⟩
  have hij_lt : i < j := (Nat.eq_or_lt_of_le hij).elim
    (fun h => by subst h; exact False.elim (hne hx_eq.symm)) id
  have hpw := List.pairwise_iff_getElem.mp hsort_ev i j hi_lt hj_lt hij_lt
  exact ⟨hij_lt, hjle, hs, hk, hb, hd, hp, fun _ => by omega⟩

/-! ### 5.2 Inner Column Scan Invariant (`Part1ColIterInv`) -/

/-- Loop invariant for the inner column scan
    `let mut k = 0; while k < col.len() { let (y, v) = col[k]; if sum > 1 { overlapping += y - last_y; } sum += v; last_y = y; k += 1; }`. -/
def Part1ColIterInv (col : List (Int × Int)) (overlapping sum last_y : Int) (k : Nat) : Prop :=
  k ≤ col.length ∧ overlapping + overlapSliceAux (col.drop k) sum last_y = overlapSliceLen col

theorem part1ColIterInv_init (col : List (Int × Int)) : Part1ColIterInv col 0 0 0 0 :=
  ⟨Nat.zero_le _, by simp [overlapSliceLen]⟩

theorem part1ColIterInv_step_gt {col : List (Int × Int)} {overlapping sum last_y y v : Int}
    {k : Nat} (hinv : Part1ColIterInv col overlapping sum last_y k)
    (hk : k < col.length) (hkv : col[k]'hk = (y, v)) (hgt : 1 < sum) :
    Part1ColIterInv col (overlapping + (y - last_y)) (sum + v) y (k + 1) := by
  rcases hinv with ⟨_, heq⟩; refine ⟨by omega, ?_⟩
  rw [List.drop_eq_getElem_cons hk, hkv, overlapSliceAux_cons] at heq
  simp only [hgt, ↓reduceIte] at heq; omega

theorem part1ColIterInv_step_le {col : List (Int × Int)} {overlapping sum last_y y v : Int}
    {k : Nat} (hinv : Part1ColIterInv col overlapping sum last_y k)
    (hk : k < col.length) (hkv : col[k]'hk = (y, v)) (hle : ¬ (1 < sum)) :
    Part1ColIterInv col overlapping (sum + v) y (k + 1) := by
  rcases hinv with ⟨_, heq⟩; refine ⟨by omega, ?_⟩
  rw [List.drop_eq_getElem_cons hk, hkv, overlapSliceAux_cons] at heq
  simp only [hle, ↓reduceIte] at heq; omega

theorem part1ColIterInv_step {col : List (Int × Int)} {overlapping sum last_y y v : Int}
    {k : Nat} (hinv : Part1ColIterInv col overlapping sum last_y k)
    (hk : k < col.length) (hkv : col[k]'hk = (y, v)) :
    Part1ColIterInv col
      (if 1 < sum then overlapping + (y - last_y) else overlapping) (sum + v) y (k + 1) := by
  by_cases hgt : 1 < sum
  · simp only [hgt, ↓reduceIte]; exact part1ColIterInv_step_gt hinv hk hkv hgt
  · simp only [hgt, ↓reduceIte]; exact part1ColIterInv_step_le hinv hk hkv hgt

theorem part1ColIterInv_exit {col : List (Int × Int)} {overlapping sum last_y : Int} {k : Nat}
    (hinv : Part1ColIterInv col overlapping sum last_y k) (hge : col.length ≤ k) :
    overlapping = overlapSliceLen col := by
  rcases hinv with ⟨hle, heq⟩; have hk_eq : k = col.length := by omega
  subst hk_eq; simpa using heq

/-! ### 5.3 Outer `x`-Sweep Loop Invariant (`Part1OuterInv`) -/

/-- Turnkey outer `x`-sweep loop invariant for `part1`:
    maintains exact 2D overlap accumulation `total = overlapCellsInBox rects x0 loX y0 y1`
    over the canonical bounding box `(x0, x1, y0, y1) := rectsBBox rects`, without requiring
    any external ghost bounding-box parameters. -/
def Part1OuterInv (rects : List Rect) (events : List Event) (col : List (Int × Int))
    (last_x overlapping total : Int) (i : Nat) : Prop :=
  let (x0, x1, y0, y1) := rectsBBox rects
  let loX : Int := if i = 0 then x0 else last_x
  i ≤ events.length ∧ x0 ≤ loX ∧ loX ≤ x1 ∧
  BTreeSorted col ∧ ColKeysFromRects rects col ∧ sumVals col = 0 ∧
  (∀ py, diffEval col py = eventsSum (events.take i) py) ∧
  (∀ k, k < i → (hk : k < events.length) → (events[k]'hk).1 ≤ loX) ∧
  (0 < i → ∀ (hlt : i < events.length), loX < (events[i]'hlt).1) ∧
  (i = 0 → overlapping = 0) ∧
  overlapping = overlapColCount (fun py => decide (1 < diffEval col py)) y0 y1 ∧
  total = overlapCellsInBox rects x0 loX y0 y1

theorem part1OuterInv_init (rects : List Rect) (events : List Event) (last_x : Int := 0) :
    Part1OuterInv rects events [] last_x 0 0 0 := by
  unfold Part1OuterInv; have hle := rectsBBox_le rects
  rcases hbb : rectsBBox rects with ⟨x0, x1, y0, y1⟩
  rw [hbb] at hle; dsimp only at hle ⊢
  simp only [↓reduceIte, diffEval_nil, List.take_zero, eventsSum_nil]
  exact ⟨Nat.zero_le _, Int.le_refl x0, hle.1, List.Pairwise.nil, colKeysFromRects_nil rects,
    rfl, fun _ => trivial, fun _ hk _ => by omega, fun h => by omega, fun _ => trivial,
    (overlapColCount_const_false (fun _ _ _ => rfl)).symm, by simp⟩

theorem part1OuterInv_enter_colEvents {rects : List Rect} {events : List Event}
    {col : List (Int × Int)} {last_x overlapping total x : Int} {i : Nat}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1OuterInv rects events col last_x overlapping total i)
    (hi : i < events.length) (hx : x = (events[i]'hi).1) :
    Part1ColEventsInv rects events x i col i := by
  unfold Part1OuterInv at hinv; have hcont := rectsBBox_contains rects hvalid
  rcases hbb : rectsBBox rects with ⟨x0, x1, y0, y1⟩
  rw [hbb] at hinv hcont; dsimp only at hinv hcont
  rcases hinv with ⟨hi_le, _, _, hsort, hkeys, hbal, hdiff, hprev, hnext, _, _, _⟩
  have hx_bb := event_x_in_bbox hvalid hcont (hperm.symm.subset (List.getElem_mem hi))
  have hlo_le_x : (if i = 0 then x0 else last_x) ≤ x := by
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]; rw [hx]; exact hx_bb.1
    · simp only [h0, ↓reduceIte]; have := hnext (Nat.pos_of_ne_zero h0) hi; omega
  exact part1ColEventsInv_init hi_le hsort hkeys hbal hdiff
    (fun k hk hk_len => Int.le_trans (hprev k hk hk_len) hlo_le_x)

theorem part1OuterInv_step {rects : List Rect} {events : List Event}
    {col col' : List (Int × Int)} {last_x overlapping total x overlapping' : Int} {i j : Nat}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hsort_ev : events.Pairwise (fun a b => a.1 ≤ b.1))
    (hinv : Part1OuterInv rects events col last_x overlapping total i)
    (hi : i < events.length) (hx : x = (events[i]'hi).1)
    (hcol_post : Part1ColEventsPost rects events x i col' j)
    (hov' : overlapping' = overlapSliceLen col') :
    i < j ∧
    Part1OuterInv rects events col' x overlapping' (total + overlapping * (x - last_x)) j := by
  unfold Part1OuterInv at hinv ⊢
  have hle_bb := rectsBBox_le rects; have hcont := rectsBBox_contains rects hvalid
  rcases hbb : rectsBBox rects with ⟨x0, x1, y0, y1⟩
  rw [hbb] at hinv hle_bb hcont; dsimp only at hinv hle_bb hcont ⊢
  rcases hinv with ⟨hi_le, hlo_min, _, hsort, _, _, hdiff, hprev, hnext, hi0, hov, htot⟩
  rcases hcol_post with ⟨hij_lt, hj_le, hsort', hkeys', hbal', hdiff', hprev', hnext'⟩
  have hx_bb := event_x_in_bbox hvalid hcont (hperm.symm.subset (List.getElem_mem hi))
  rw [← hx] at hx_bb
  let loX : Int := if i = 0 then x0 else last_x
  have hlo_le_x : loX ≤ x := by
    by_cases h0 : i = 0
    · simp only [loX, h0, ↓reduceIte]; exact hx_bb.1
    · simp only [loX, h0, ↓reduceIte]; have := hnext (Nat.pos_of_ne_zero h0) hi; omega
  have htot' : total + overlapping * (x - last_x) = overlapCellsInBox rects x0 x y0 y1 := by
    by_cases h0 : i = 0
    · have htot0 : total = 0 := by rw [htot]; simp [h0]
      rw [hi0 h0, htot0, Int.zero_mul, Int.add_zero]; symm
      rw [← overlapCellsInBox_empty_x rects (Int.le_refl x0) y0 y1]
      apply rect_tail_zero rects (Int.le_refl x0) hx_bb.1
      intro px py _ hpx_lt _ _
      have hfilt : events.filter (fun ev => decide (ev.1 ≤ px)) = [] := by
        rw [List.filter_eq_nil_iff]; intro ev hev
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
        have h0_lt : 0 < events.length := by omega
        have hle0 : (events[0]'h0_lt).1 ≤ (events[k]'hk).1 :=
          (Nat.eq_zero_or_pos k).elim (fun h => by subst h; exact Int.le_refl _)
            (List.pairwise_iff_getElem.mp hsort_ev 0 k h0_lt hk)
        have hx0 : x = (events[0]'h0_lt).1 := by subst h0; exact hx
        simp only [decide_eq_true_eq]; omega
      have hcc : coverCount rects px py = 0 := by
        rw [← eventsSum_mkEvents_filter rects hvalid px py,
            eventsSum_perm (List.Perm.filter _ hperm) py, hfilt, eventsSum_nil]
      omega
    · have hstep := rect_step rects (yMin := y0) (yMax := y1) hlo_min hlo_le_x
        (fun py => decide (1 < diffEval col py))
        (fun px py hpx1 hpx2 _ _ => by
          have hconst := coverCount_const_between rects hvalid events hperm hsort_ev
            i hi_le loX x py hprev (fun _ => by rw [← hx]; exact Int.le_refl x) px ⟨hpx1, hpx2⟩
          have htake := take_eq_filter_of_sorted events hsort_ev i hi_le loX hprev
            (fun hilt => hnext (Nat.pos_of_ne_zero h0) hilt)
          have hde : diffEval col py = coverCount rects loX py := by
            rw [hdiff py, htake, ← eventsSum_perm (List.Perm.filter _ hperm) py,
                eventsSum_mkEvents_filter rects hvalid loX py]
          rw [hconst, hde])
      rw [hstep, ← htot, ← hov]; simp [h0]
  have hj_ne : j ≠ 0 := by omega
  have hcol'_keys_bb : ∀ p ∈ col', y0 ≤ p.1 ∧ p.1 ≤ y1 :=
    colKeysFromRects_in_bbox hvalid hkeys' (fun r hr => ⟨(hcont r hr).2.2.1, (hcont r hr).2.2.2⟩)
  have hov'_eq : overlapping' = overlapColCount (fun py => decide (1 < diffEval col' py)) y0 y1 := by
    rw [hov']; exact overlapSliceLen_eq_overlapColCount col' y0 y1 hsort' hle_bb.2 hcol'_keys_bb hbal'
  simp only [hj_ne, ↓reduceIte]
  exact ⟨hij_lt, hj_le, hx_bb.1, hx_bb.2, hsort', hkeys', hbal', hdiff', hprev',
    fun _ => hnext', False.elim, hov'_eq, htot'⟩

/-- Outer loop exit theorem: when `events.length ≤ i`, `total = overlapArea rects`! -/
theorem part1OuterInv_exit {rects : List Rect} {events : List Event}
    {col : List (Int × Int)} {last_x overlapping total : Int} {i : Nat}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1OuterInv rects events col last_x overlapping total i)
    (hge : events.length ≤ i) : total = overlapArea rects := by
  unfold Part1OuterInv at hinv; unfold overlapArea
  rcases hbb : rectsBBox rects with ⟨x0, x1, y0, y1⟩
  rw [hbb] at hinv; dsimp only at hinv ⊢
  rcases hinv with ⟨hi_le, hlo_min, hlo_max, _, _, _, _, hprev, _, _, _, htot⟩
  by_cases h0 : i = 0
  · have hmk0 : (mkEvents rects).length = 0 := by rw [hperm.length_eq]; omega
    rw [mkEvents_length] at hmk0
    have hrects_nil : rects = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrects_nil; simp only [rectsBBox] at hbb
    injection hbb with hx0 hx1; injection hx1 with hx1' _; subst hx0 hx1'
    simpa [h0] using htot
  · simp only [h0, ↓reduceIte] at hlo_min hlo_max hprev htot
    have hall_ev : ∀ ev ∈ mkEvents rects, ev.1 ≤ last_x := fun ev hev => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hperm.subset hev)
      exact hprev k (by omega) hk
    have hzero : ∀ px py, last_x ≤ px → px < x1 → y0 ≤ py → py < y1 →
        ¬ (1 < coverCount rects px py) := by
      intro px py hpx _ _ _
      have hcc0 : coverCount rects px py = 0 := by
        apply coverCount_eq_zero_of_all_not_covers; intro r hr hcov
        have hev_end : (r.x + r.w, (r.y, -r.h)) ∈ mkEvents rects :=
          List.mem_flatMap.mpr ⟨r, hr, by simp [mkRectEvents]⟩
        have := hall_ev _ hev_end; unfold rectCovers at hcov; omega
      omega
    rw [htot, rect_tail_zero rects hlo_min hlo_max hzero]

/-- Outer loop exit theorem for **any** bounding box `[xMin, xMax) × [yMin, yMax)` of `rects`:
    at `events.length ≤ i`, `total = overlapCellsInBox rects xMin xMax yMin yMax`. -/
theorem part1OuterInv_exit_bbox {rects : List Rect} {events : List Event}
    {col : List (Int × Int)} {last_x overlapping total : Int} {i : Nat}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1OuterInv rects events col last_x overlapping total i)
    (hge : events.length ≤ i) {xMin xMax yMin yMax : Int}
    (hx : xMin ≤ xMax) (hy : yMin ≤ yMax)
    (hbbox : ∀ r ∈ rects, xMin ≤ r.x ∧ r.x + r.w ≤ xMax ∧ yMin ≤ r.y ∧ r.y + r.h ≤ yMax) :
    total = overlapCellsInBox rects xMin xMax yMin yMax := by
  rw [part1OuterInv_exit hvalid hperm hinv hge,
      overlapCellsInBox_eq_overlapArea rects hvalid hx hy hbbox]

/-! ### `Int`-Indexed Sweep-Line Loop Invariants for LLBC -/

def Part1ColEventsInvInt (rects : List Rect) (events : List Event) (x i : Int)
    (col : List (Int × Int)) (j : Int) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ Part1ColEventsInv rects events x i.toNat col j.toNat
def Part1ColEventsPostInt (rects : List Rect) (events : List Event) (x i : Int)
    (col : List (Int × Int)) (j : Int) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ Part1ColEventsPost rects events x i.toNat col j.toNat
def Part1ColIterInvInt (col : List (Int × Int)) (overlapping sum last_y k : Int) : Prop :=
  0 ≤ k ∧ Part1ColIterInv col overlapping sum last_y k.toNat
def Part1OuterInvInt (rects : List Rect) (events : List Event) (col : List (Int × Int))
    (last_x overlapping total i : Int) : Prop :=
  0 ≤ i ∧ Part1OuterInv rects events col last_x overlapping total i.toNat

theorem part1ColIterInvInt_init (col : List (Int × Int)) : Part1ColIterInvInt col 0 0 0 0 :=
  ⟨Int.le_refl 0, part1ColIterInv_init col⟩

theorem part1ColIterInvInt_step_gt {col : List (Int × Int)} {overlapping sum last_y y v k : Int}
    (hinv : Part1ColIterInvInt col overlapping sum last_y k) (_hk : k < (col.length : Int))
    (hk_nat : k.toNat < col.length := by have := hinv.1; omega)
    (hkv : col[k.toNat]'hk_nat = (y, v)) (hgt : 1 < sum) :
    Part1ColIterInvInt col (overlapping + (y - last_y)) (sum + v) y (k + 1) :=
  ⟨by have := hinv.1; omega, by
    rw [toNat_add_one hinv.1]; exact part1ColIterInv_step_gt hinv.2 hk_nat hkv hgt⟩

theorem part1ColIterInvInt_step_le {col : List (Int × Int)} {overlapping sum last_y y v k : Int}
    (hinv : Part1ColIterInvInt col overlapping sum last_y k) (_hk : k < (col.length : Int))
    (hk_nat : k.toNat < col.length := by have := hinv.1; omega)
    (hkv : col[k.toNat]'hk_nat = (y, v)) (hle : ¬ (1 < sum)) :
    Part1ColIterInvInt col overlapping (sum + v) y (k + 1) :=
  ⟨by have := hinv.1; omega, by
    rw [toNat_add_one hinv.1]; exact part1ColIterInv_step_le hinv.2 hk_nat hkv hle⟩

theorem part1ColIterInvInt_exit {col : List (Int × Int)} {overlapping sum last_y k : Int}
    (hinv : Part1ColIterInvInt col overlapping sum last_y k) (hge : ¬ (k < (col.length : Int))) :
    overlapping = overlapSliceLen col :=
  part1ColIterInv_exit hinv.2 (by have := hinv.1; omega)

theorem part1OuterInvInt_init (rects : List Rect) (events : List Event) (last_x : Int := 0) :
    Part1OuterInvInt rects events [] last_x 0 0 0 :=
  ⟨Int.le_refl 0, part1OuterInv_init rects events last_x⟩

theorem part1OuterInvInt_enter_colEvents {rects : List Rect} {events : List Event}
    {col : List (Int × Int)} {last_x overlapping total x i : Int}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1OuterInvInt rects events col last_x overlapping total i)
    (_hi : i < (events.length : Int)) (hi_nat : i.toNat < events.length := by have := hinv.1; omega)
    (hx : x = (events[i.toNat]'hi_nat).1) : Part1ColEventsInvInt rects events x i col i :=
  ⟨hinv.1, hinv.1, part1OuterInv_enter_colEvents hvalid hperm hinv.2 hi_nat hx⟩

theorem part1ColEventsInvInt_step_pos {rects : List Rect} {events : List Event}
    {x y h i j : Int} {col col₁ col₂ : List (Int × Int)}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1ColEventsInvInt rects events x i col j) (_hj : j < (events.length : Int))
    (hj_nat : j.toNat < events.length := by have := hinv.2.1; omega)
    (hev : events[j.toNat]'hj_nat = (x, (y, h))) (hpos : 0 < h)
    (h1 : BTreeAddDeltaPost col col₁ y 1) (h2 : BTreeAddDeltaPost col₁ col₂ (y + h) (-1)) :
    Part1ColEventsInvInt rects events x i col₂ (j + 1) :=
  ⟨hinv.1, by have := hinv.2.1; omega, by
    rw [toNat_add_one hinv.2.1]
    exact part1ColEventsInv_step_pos hvalid hperm hinv.2.2 hj_nat hev hpos h1 h2⟩

theorem part1ColEventsInvInt_step_neg {rects : List Rect} {events : List Event}
    {x y h i j : Int} {col col₁ col₂ : List (Int × Int)}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1ColEventsInvInt rects events x i col j) (_hj : j < (events.length : Int))
    (hj_nat : j.toNat < events.length := by have := hinv.2.1; omega)
    (hev : events[j.toNat]'hj_nat = (x, (y, h))) (hneg : ¬ (0 < h))
    (h1 : BTreeAddDeltaPost col col₁ y (-1)) (h2 : BTreeAddDeltaPost col₁ col₂ (y - h) 1) :
    Part1ColEventsInvInt rects events x i col₂ (j + 1) :=
  ⟨hinv.1, by have := hinv.2.1; omega, by
    rw [toNat_add_one hinv.2.1]
    exact part1ColEventsInv_step_neg hvalid hperm hinv.2.2 hj_nat hev hneg h1 h2⟩

theorem part1ColEventsInvInt_exit_end {rects : List Rect} {events : List Event}
    {x i j : Int} {col : List (Int × Int)} (hi : i < (events.length : Int))
    (hinv : Part1ColEventsInvInt rects events x i col j) (hge : ¬ (j < (events.length : Int))) :
    Part1ColEventsPostInt rects events x i col j :=
  ⟨hinv.1, hinv.2.1, part1ColEventsInv_exit_end (by have := hinv.1; omega) hinv.2.2
    (by have := hinv.2.1; omega)⟩

theorem part1ColEventsInvInt_exit_ne {rects : List Rect} {events : List Event}
    {x i j : Int} {col : List (Int × Int)} (hsort_ev : events.Pairwise (fun a b => a.1 ≤ b.1))
    (hinv : Part1ColEventsInvInt rects events x i col j) (_hi : i < (events.length : Int))
    (hi_nat : i.toNat < events.length := by have := hinv.1; omega)
    (hx_eq : x = (events[i.toNat]'hi_nat).1) (_hj : j < (events.length : Int))
    (hj_nat : j.toNat < events.length := by have := hinv.2.1; omega)
    (hne : (events[j.toNat]'hj_nat).1 ≠ x) : Part1ColEventsPostInt rects events x i col j :=
  ⟨hinv.1, hinv.2.1, part1ColEventsInv_exit_ne hsort_ev hi_nat hx_eq hinv.2.2 hj_nat hne⟩

theorem part1OuterInvInt_step {rects : List Rect} {events : List Event}
    {col col' : List (Int × Int)} {last_x overlapping total x overlapping' i j : Int}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hsort_ev : events.Pairwise (fun a b => a.1 ≤ b.1))
    (hinv : Part1OuterInvInt rects events col last_x overlapping total i)
    (_hi : i < (events.length : Int)) (hi_nat : i.toNat < events.length := by have := hinv.1; omega)
    (hx : x = (events[i.toNat]'hi_nat).1) (hcol_post : Part1ColEventsPostInt rects events x i col' j)
    (hov' : overlapping' = overlapSliceLen col') :
    i < j ∧ Part1OuterInvInt rects events col' x overlapping' (total + overlapping * (x - last_x)) j :=
  let ⟨_, hout'⟩ := part1OuterInv_step hvalid hperm hsort_ev hinv.2 hi_nat hx hcol_post.2.2 hov'
  ⟨by have := hinv.1; have := hcol_post.2.1; omega, hcol_post.2.1, hout'⟩

theorem part1OuterInvInt_exit {rects : List Rect} {events : List Event}
    {col : List (Int × Int)} {last_x overlapping total i : Int}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1OuterInvInt rects events col last_x overlapping total i)
    (hge : ¬ (i < (events.length : Int))) : total = overlapArea rects :=
  part1OuterInv_exit hvalid hperm hinv.2 (by have := hinv.1; omega)

theorem part1OuterInvInt_exit_bbox {rects : List Rect} {events : List Event}
    {col : List (Int × Int)} {last_x overlapping total i : Int}
    (hvalid : ∀ r ∈ rects, ValidRect r) (hperm : List.Perm (mkEvents rects) events)
    (hinv : Part1OuterInvInt rects events col last_x overlapping total i)
    (hge : ¬ (i < (events.length : Int))) {xMin xMax yMin yMax : Int}
    (hx : xMin ≤ xMax) (hy : yMin ≤ yMax)
    (hbbox : ∀ r ∈ rects, xMin ≤ r.x ∧ r.x + r.w ≤ xMax ∧ yMin ≤ r.y ∧ r.y + r.h ≤ yMax) :
    total = overlapCellsInBox rects xMin xMax yMin yMax :=
  part1OuterInv_exit_bbox hvalid hperm hinv.2 (by have := hinv.1; omega) hx hy hbbox

/-! ## 6. Canonical Advent of Code 2018 Day 03 Part 1 Worked Example (`exampleRects → 4`) -/

/-- Sweep-line events emitted for the AoC 2018 Day 03 worked example `exampleRects`:
    `#1 @ 1,3: 4x4`, `#2 @ 3,1: 4x4`, `#3 @ 5,5: 2x2`. -/
def exampleEvents : List Event := mkEvents exampleRects

/-- The overlap area of `exampleRects` is `4` (the `2 × 2` square `[3, 5) × [3, 5)`
    shared by `#1 @ 1,3: 4x4` and `#2 @ 3,1: 4x4`). -/
theorem overlapArea_exampleRects : overlapArea exampleRects = 4 := by decide

/-- Evaluating `overlapCellsInBox` on the `8 × 8` problem-statement grid `[0, 8) × [0, 8)`
    also equals `4`. -/
theorem overlapCellsInBox_exampleRects_8x8 : overlapCellsInBox exampleRects 0 8 0 8 = 4 := by decide

end LeanDev.LLBC.Aoc2018Day03
