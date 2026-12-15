/-
  Pure Mathematical Specification & Loop-Invariant Helpers for
  Advent of Code 2018 Day 03 Part 2 (All-Pairs Axis-Aligned Rectangle Disjointness Search).
-/

namespace LeanDev.LLBC.Aoc2018Day03

/-! ## 1. Rectangle Type, Projections, and Validity -/

/-- Axis-aligned integer rectangle `(x, (y, (w, h)))` covering `[x, x + w) × [y, y + h)`,
    matching right-nested `LLBC.Ty.pair .int (.pair .int (.pair .int .int))`. -/
abbrev Rect : Type := Int × (Int × (Int × Int))

/-- Left `x`-coordinate of rectangle `r`. -/
@[inline] def Rect.x (r : Rect) : Int := r.1

/-- Top `y`-coordinate of rectangle `r`. -/
@[inline] def Rect.y (r : Rect) : Int := r.2.1

/-- Width `w` of rectangle `r`. -/
@[inline] def Rect.w (r : Rect) : Int := r.2.2.1

/-- Height `h` of rectangle `r`. -/
@[inline] def Rect.h (r : Rect) : Int := r.2.2.2

/-- Construct a `Rect` from `(x, y, w, h)`. -/
@[inline] def Rect.ofXYWH (x y w h : Int) : Rect := (x, (y, (w, h)))

@[simp] theorem Rect.x_mk (x y w h : Int) : Rect.x (x, (y, (w, h))) = x := rfl
@[simp] theorem Rect.y_mk (x y w h : Int) : Rect.y (x, (y, (w, h))) = y := rfl
@[simp] theorem Rect.w_mk (x y w h : Int) : Rect.w (x, (y, (w, h))) = w := rfl
@[simp] theorem Rect.h_mk (x y w h : Int) : Rect.h (x, (y, (w, h))) = h := rfl

@[simp] theorem Rect.eta (r : Rect) : (Rect.x r, (Rect.y r, (Rect.w r, Rect.h r))) = r := rfl

/-- A valid rectangle has strictly positive width and height (`0 < w` and `0 < h`). -/
def ValidRect (r : Rect) : Prop := 0 < r.w ∧ 0 < r.h

instance instDecidableValidRect (r : Rect) : Decidable (ValidRect r) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem validRect_iff (r : Rect) : ValidRect r ↔ 0 < r.2.2.1 ∧ 0 < r.2.2.2 :=
  Iff.rfl

@[simp] theorem validRect_mk (x y w h : Int) : ValidRect (x, (y, (w, h))) ↔ 0 < w ∧ 0 < h :=
  Iff.rfl

theorem ValidRect.w_pos {r : Rect} (hr : ValidRect r) : 0 < r.w := hr.1
theorem ValidRect.h_pos {r : Rect} (hr : ValidRect r) : 0 < r.h := hr.2

/-! ## 2. Lattice Coverage, Disjointness, and Separating-Axis Theorem -/

/-- Integer lattice cell `(px, py)` is covered by rectangle `r`. -/
def rectCovers (r : Rect) (px py : Int) : Prop :=
  r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h

instance instDecidableRectCovers (r : Rect) (px py : Int) : Decidable (rectCovers r px py) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Every valid rectangle covers its origin corner `(r.x, r.y)`. -/
theorem rectCovers_origin {r : Rect} (hr : ValidRect r) : rectCovers r r.x r.y := by
  unfold ValidRect at hr
  unfold rectCovers
  omega

/-- Two rectangles are disjoint iff no integer lattice point `(px, py)` is covered by both. -/
def rectsDisjoint (a b : Rect) : Prop :=
  ∀ px py : Int, ¬ (rectCovers a px py ∧ rectCovers b px py)

theorem rectsDisjoint_symm {a b : Rect} (h : rectsDisjoint a b) : rectsDisjoint b a :=
  fun px py ⟨hb, ha⟩ => h px py ⟨ha, hb⟩

theorem rectsDisjoint_comm (a b : Rect) : rectsDisjoint a b ↔ rectsDisjoint b a :=
  ⟨rectsDisjoint_symm, rectsDisjoint_symm⟩

/-- Negation of `rectsDisjoint`: two rectangles are non-disjoint iff they share a lattice cell. -/
theorem not_rectsDisjoint_iff (a b : Rect) :
    ¬ rectsDisjoint a b ↔ ∃ px py : Int, rectCovers a px py ∧ rectCovers b px py := by
  constructor
  · intro hnot
    refine Classical.byContradiction fun hno => hnot fun px py hcov => hno ⟨px, py, hcov⟩
  · rintro ⟨px, py, hcov⟩ hdisj
    exact hdisj px py hcov

/-- No valid rectangle is disjoint from itself. -/
theorem not_rectsDisjoint_self {r : Rect} (hr : ValidRect r) : ¬ rectsDisjoint r r :=
  fun hdisj => hdisj r.x r.y ⟨rectCovers_origin hr, rectCovers_origin hr⟩

/-- Decidable separating-axis test matching Rust's
    `b.0 >= a.0 + a.2 || a.0 >= b.0 + b.2 || b.1 >= a.1 + a.3 || a.1 >= b.1 + b.3`. -/
def sepAxisBool (a b : Rect) : Bool :=
  decide (a.x + a.w ≤ b.x) || decide (b.x + b.w ≤ a.x) ||
  decide (a.y + a.h ≤ b.y) || decide (b.y + b.h ≤ a.y)

theorem sepAxisBool_symm (a b : Rect) : sepAxisBool a b = sepAxisBool b a := by
  unfold sepAxisBool
  by_cases h1 : a.x + a.w ≤ b.x <;>
  by_cases h2 : b.x + b.w ≤ a.x <;>
  by_cases h3 : a.y + a.h ≤ b.y <;>
  by_cases h4 : b.y + b.h ≤ a.y <;>
  simp [h1, h2, h3, h4]

theorem sepAxisBool_eq_true_iff_or (a b : Rect) :
    sepAxisBool a b = true ↔
      (a.x + a.w ≤ b.x ∨ b.x + b.w ≤ a.x ∨ a.y + a.h ≤ b.y ∨ b.y + b.h ≤ a.y) := by
  simp [sepAxisBool, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

theorem sepAxisBool_eq_false_iff_and (a b : Rect) :
    sepAxisBool a b = false ↔
      (b.x < a.x + a.w ∧ a.x < b.x + b.w ∧ b.y < a.y + a.h ∧ a.y < b.y + b.h) := by
  simp only [sepAxisBool, Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_le]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- Any separating axis implies lattice disjointness (even without positivity assumptions). -/
theorem rectsDisjoint_of_sepAxis {a b : Rect}
    (hsep : a.x + a.w ≤ b.x ∨ b.x + b.w ≤ a.x ∨ a.y + a.h ≤ b.y ∨ b.y + b.h ≤ a.y) :
    rectsDisjoint a b := by
  intro px py ⟨ha, hb⟩
  unfold rectCovers at ha hb
  rcases hsep with h | h | h | h <;> omega

/-- Separating-Axis Theorem (propositional form): two valid axis-aligned integer rectangles
    are disjoint on the integer lattice iff at least one of the four separating-axis
    inequalities holds. -/
theorem rectsDisjoint_iff (a b : Rect) (ha : ValidRect a) (hb : ValidRect b) :
    rectsDisjoint a b ↔
      (a.x + a.w ≤ b.x ∨ b.x + b.w ≤ a.x ∨ a.y + a.h ≤ b.y ∨ b.y + b.h ≤ a.y) := by
  constructor
  · intro hdisj
    refine Classical.byContradiction fun hnot => ?_
    unfold ValidRect at ha hb
    let px : Int := if a.x ≤ b.x then b.x else a.x
    let py : Int := if a.y ≤ b.y then b.y else a.y
    apply hdisj px py
    unfold rectCovers
    dsimp only [px, py]
    split <;> split <;> omega
  · exact rectsDisjoint_of_sepAxis

/-- Separating-Axis Theorem (Boolean `true` form): for valid rectangles `a` and `b`,
    `sepAxisBool a b = true` iff `rectsDisjoint a b`. -/
theorem sepAxisBool_eq_true_iff (a b : Rect) (ha : ValidRect a) (hb : ValidRect b) :
    sepAxisBool a b = true ↔ rectsDisjoint a b := by
  rw [sepAxisBool_eq_true_iff_or, rectsDisjoint_iff a b ha hb]

/-- Separating-Axis Theorem (Boolean `false` witness form): for valid rectangles `a` and `b`,
    `sepAxisBool a b = false` iff there exists an integer lattice cell `(px, py)` covered by both. -/
theorem sepAxisBool_eq_false_iff (a b : Rect) (ha : ValidRect a) (hb : ValidRect b) :
    sepAxisBool a b = false ↔ ∃ px py : Int, rectCovers a px py ∧ rectCovers b px py := by
  constructor
  · intro hfalse
    rw [sepAxisBool_eq_false_iff_and] at hfalse
    unfold ValidRect at ha hb
    refine ⟨if a.x ≤ b.x then b.x else a.x, if a.y ≤ b.y then b.y else a.y, ?_⟩
    unfold rectCovers
    split <;> split <;> omega
  · rintro ⟨px, py, hcov⟩
    cases hbool : sepAxisBool a b with
    | false => rfl
    | true =>
      have hdisj := (sepAxisBool_eq_true_iff a b ha hb).mp hbool
      exact False.elim (hdisj px py hcov)

/-- Boolean `false` negation form: for valid rectangles, `sepAxisBool a b = false ↔ ¬ rectsDisjoint a b`. -/
theorem sepAxisBool_eq_false_iff_not_disjoint (a b : Rect) (ha : ValidRect a) (hb : ValidRect b) :
    sepAxisBool a b = false ↔ ¬ rectsDisjoint a b := by
  rw [sepAxisBool_eq_false_iff a b ha hb, not_rectsDisjoint_iff]

/-- Unconditional direction: `sepAxisBool a b = true` always implies `rectsDisjoint a b`. -/
theorem rectsDisjoint_of_sepAxisBool_eq_true {a b : Rect} (h : sepAxisBool a b = true) :
    rectsDisjoint a b :=
  rectsDisjoint_of_sepAxis ((sepAxisBool_eq_true_iff_or a b).mp h)

/-- Short-circuit helpers matching LLBC `ifthen` lowering of `||` over the 4 separating axes. -/
theorem sepAxisBool_eq_true_of_axis1 {a b : Rect} (h : a.x + a.w ≤ b.x) :
    sepAxisBool a b = true :=
  (sepAxisBool_eq_true_iff_or a b).mpr (.inl h)

theorem sepAxisBool_eq_true_of_axis2 {a b : Rect} (h : b.x + b.w ≤ a.x) :
    sepAxisBool a b = true :=
  (sepAxisBool_eq_true_iff_or a b).mpr (.inr (.inl h))

theorem sepAxisBool_eq_true_of_axis3 {a b : Rect} (h : a.y + a.h ≤ b.y) :
    sepAxisBool a b = true :=
  (sepAxisBool_eq_true_iff_or a b).mpr (.inr (.inr (.inl h)))

theorem sepAxisBool_eq_true_of_axis4 {a b : Rect} (h : b.y + b.h ≤ a.y) :
    sepAxisBool a b = true :=
  (sepAxisBool_eq_true_iff_or a b).mpr (.inr (.inr (.inr h)))

theorem sepAxisBool_eq_false_of_not_axes {a b : Rect}
    (h1 : ¬ a.x + a.w ≤ b.x) (h2 : ¬ b.x + b.w ≤ a.x)
    (h3 : ¬ a.y + a.h ≤ b.y) (h4 : ¬ b.y + b.h ≤ a.y) :
    sepAxisBool a b = false := by
  rw [sepAxisBool_eq_false_iff_and]
  omega

theorem sepAxisBool_ite_eq (a b : Rect) :
    (if decide (a.1 + a.2.2.1 ≤ b.1) then true
     else if decide (b.1 + b.2.2.1 ≤ a.1) then true
     else if decide (a.2.1 + a.2.2.2 ≤ b.2.1) then true
     else decide (b.2.1 + b.2.2.2 ≤ a.2.1)) = sepAxisBool a b := by
  unfold sepAxisBool Rect.x Rect.y Rect.w Rect.h
  cases decide (a.1 + a.2.2.1 ≤ b.1) <;>
  cases decide (b.1 + b.2.2.1 ≤ a.1) <;>
  cases decide (a.2.1 + a.2.2.2 ≤ b.2.1) <;>
  cases decide (b.2.1 + b.2.2.2 ≤ a.2.1) <;>
  rfl

/-! ## 3. Claim-Disjointness Predicate & Executable `part2Spec` -/

/-- Claim `i` (`0`-based) is in bounds and disjoint from every other claim `j ≠ i` in `rects`. -/
def IsNonOverlappingClaim (rects : List Rect) (i : Nat) : Prop :=
  ∃ (_ : i < rects.length), ∀ j (_ : j < rects.length), j ≠ i → rectsDisjoint rects[i] rects[j]

theorem IsNonOverlappingClaim.lt_length {rects : List Rect} {i : Nat}
    (h : IsNonOverlappingClaim rects i) : i < rects.length :=
  h.1

theorem IsNonOverlappingClaim.disjoint {rects : List Rect} {i : Nat}
    (h : IsNonOverlappingClaim rects i) {j : Nat} (hj : j < rects.length) (hne : j ≠ i) :
    rectsDisjoint (rects[i]'h.1) (rects[j]'hj) :=
  h.2 j hj hne

theorem isNonOverlappingClaim_iff_of_lt {rects : List Rect} {i : Nat} (hi : i < rects.length) :
    IsNonOverlappingClaim rects i ↔
      ∀ j (hj : j < rects.length), j ≠ i → rectsDisjoint (rects[i]'hi) (rects[j]'hj) :=
  ⟨fun ⟨_, h⟩ j hj hne => h j hj hne, fun h => ⟨hi, fun j hj hne => h j hj hne⟩⟩

theorem not_isNonOverlappingClaim_of_ge {rects : List Rect} {i : Nat} (hge : rects.length ≤ i) :
    ¬ IsNonOverlappingClaim rects i :=
  fun ⟨hi, _⟩ => Nat.not_lt.mpr hge hi

theorem isNonOverlappingClaim_iff_getElem! (rects : List Rect) (i : Nat) :
    IsNonOverlappingClaim rects i ↔
      (i < rects.length ∧ ∀ j < rects.length, j ≠ i → rectsDisjoint rects[i]! rects[j]!) := by
  constructor
  · rintro ⟨hi, hdisj⟩
    refine ⟨hi, fun j hj hne => ?_⟩
    rw [getElem!_pos rects i hi, getElem!_pos rects j hj]
    exact hdisj j hj hne
  · rintro ⟨hi, hdisj⟩
    refine ⟨hi, fun j hj hne => ?_⟩
    have h := hdisj j hj hne
    rwa [getElem!_pos rects i hi, getElem!_pos rects j hj] at h

/-- Structural-fuel inner loop of `part2`: tests whether `a` (at index `i`) satisfies
    `sepAxisBool a rects[j]` for every `j ∈ [j₀, j₀ + fuel) ∩ [0, rects.length)` with `j ≠ i`. -/
def part2InnerAux (rects : List Rect) (i : Nat) (a : Rect) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, j =>
    if hj : j < rects.length then
      if i == j then
        part2InnerAux rects i a fuel (j + 1)
      else if sepAxisBool a rects[j] then
        part2InnerAux rects i a fuel (j + 1)
      else
        false
    else
      true

/-- Executable inner-loop test starting at `j`: returns `true` iff `sepAxisBool a rects[k] = true`
    for all `k` with `j ≤ k < rects.length` and `k ≠ i`. -/
def part2InnerBool (rects : List Rect) (i : Nat) (a : Rect) (j : Nat) : Bool :=
  part2InnerAux rects i a (rects.length - j) j

/-- Executable boolean test for `IsNonOverlappingClaim rects i` (exact when `∀ r ∈ rects, ValidRect r`). -/
def isNonOverlappingClaimBool (rects : List Rect) (i : Nat) : Bool :=
  if hi : i < rects.length then
    part2InnerBool rects i rects[i] 0
  else
    false

/-- Structural-fuel outer loop of `part2`: scans `i` upwards and returns `.inr ((i : Int) + 1)`
    for the first index `i` where `part2InnerBool rects i rects[i] 0 = true`, or `.inl ()`. -/
def part2OuterAux (rects : List Rect) : Nat → Nat → Unit ⊕ Int
  | 0, _ => .inl ()
  | fuel + 1, i =>
    if hi : i < rects.length then
      if part2InnerBool rects i rects[i] 0 then
        .inr ((i : Int) + 1)
      else
        part2OuterAux rects fuel (i + 1)
    else
      .inl ()

/-- Executable outer-loop search starting at index `i`. -/
def part2OuterLoop (rects : List Rect) (i : Nat) : Unit ⊕ Int :=
  part2OuterAux rects (rects.length - i) i

/-- Pure specification of Advent of Code 2018 Day 03 Part 2, returning `Unit ⊕ Int`
    (matching `LLBC` `Option<Int>` encoded as `.sum .unit .int` where `.inl () = None` and
    `.inr id = Some id`): returns `.inr ((i : Int) + 1)` for the minimum `0`-based index
    `i < rects.length` satisfying `IsNonOverlappingClaim rects i`, or `.inl ()` if none exists. -/
def part2Spec (rects : List Rect) : Unit ⊕ Int :=
  part2OuterLoop rects 0

/-! ## 4. Unfolding & Correctness of `part2InnerBool`, `part2OuterLoop`, and `part2Spec` -/

theorem part2InnerBool_of_ge (rects : List Rect) (i : Nat) (a : Rect) {j : Nat}
    (hge : rects.length ≤ j) :
    part2InnerBool rects i a j = true := by
  have hsub : rects.length - j = 0 := Nat.sub_eq_zero_of_le hge
  simp [part2InnerBool, hsub, part2InnerAux]

theorem part2InnerBool_step (rects : List Rect) (i : Nat) (a : Rect) {j : Nat}
    (hj : j < rects.length) :
    part2InnerBool rects i a j =
      (if i == j then
        part2InnerBool rects i a (j + 1)
      else if sepAxisBool a rects[j] then
        part2InnerBool rects i a (j + 1)
      else
        false) := by
  have hfuel : rects.length - j = (rects.length - (j + 1)) + 1 := by omega
  unfold part2InnerBool
  conv => lhs; rw [hfuel]
  simp only [part2InnerAux, hj, ↓reduceDIte]

private theorem part2InnerAux_eq_true_iff (rects : List Rect) (i : Nat) (a : Rect) :
    ∀ (fuel j : Nat), rects.length ≤ j + fuel →
      (part2InnerAux rects i a fuel j = true ↔
        ∀ k (hk : k < rects.length), j ≤ k → k ≠ i → sepAxisBool a (rects[k]'hk) = true)
  | 0, j, hcov => by
    simp only [part2InnerAux, true_iff]
    intro k hk hjk _
    omega
  | fuel + 1, j, hcov => by
    by_cases hj : j < rects.length
    · have ih := part2InnerAux_eq_true_iff rects i a fuel (j + 1) (by omega)
      simp only [part2InnerAux, hj, ↓reduceDIte]
      by_cases hij : i == j
      · have heq : i = j := beq_iff_eq.mp hij
        simp only [hij, ↓reduceIte, ih]
        constructor
        · intro h k hk hjk hne
          rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
          · exact False.elim (hne heq.symm)
          · exact h k hk hlt hne
        · intro h k hk hjk hne
          exact h k hk (by omega) hne
      · have hne_ij : j ≠ i := fun h => hij (beq_iff_eq.mpr h.symm)
        simp only [hij, Bool.false_eq_true, ↓reduceIte]
        by_cases hsep : sepAxisBool a rects[j] = true
        · simp only [hsep, ↓reduceIte, ih]
          constructor
          · intro h k hk hjk hne
            rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
            · exact hsep
            · exact h k hk hlt hne
          · intro h k hk hjk hne
            exact h k hk (by omega) hne
        · have hsep_f : sepAxisBool a rects[j] = false := Bool.eq_false_iff.mpr hsep
          simp only [hsep_f, Bool.false_eq_true, ↓reduceIte, false_iff]
          intro hall
          exact hsep (hall j hj (Nat.le_refl j) hne_ij)
    · simp only [part2InnerAux, hj, ↓reduceDIte, true_iff]
      intro k hk hjk _
      omega

theorem part2InnerBool_eq_true_iff_sepAxis (rects : List Rect) (i : Nat) (a : Rect) (j : Nat) :
    part2InnerBool rects i a j = true ↔
      ∀ k (hk : k < rects.length), j ≤ k → k ≠ i → sepAxisBool a (rects[k]'hk) = true :=
  part2InnerAux_eq_true_iff rects i a (rects.length - j) j (by omega)

theorem part2InnerBool_eq_true_iff (rects : List Rect)
    (hvalid : ∀ r ∈ rects, ValidRect r) {i : Nat} (hi : i < rects.length) (j : Nat) :
    part2InnerBool rects i (rects[i]'hi) j = true ↔
      ∀ k (hk : k < rects.length), j ≤ k → k ≠ i → rectsDisjoint (rects[i]'hi) (rects[k]'hk) := by
  rw [part2InnerBool_eq_true_iff_sepAxis]
  have hai : ValidRect (rects[i]'hi) := hvalid _ (List.getElem_mem hi)
  constructor
  · intro h k hk hjk hne
    have hbk : ValidRect (rects[k]'hk) := hvalid _ (List.getElem_mem hk)
    exact (sepAxisBool_eq_true_iff _ _ hai hbk).mp (h k hk hjk hne)
  · intro h k hk hjk hne
    have hbk : ValidRect (rects[k]'hk) := hvalid _ (List.getElem_mem hk)
    exact (sepAxisBool_eq_true_iff _ _ hai hbk).mpr (h k hk hjk hne)

theorem isNonOverlappingClaimBool_eq_true_iff (rects : List Rect)
    (hvalid : ∀ r ∈ rects, ValidRect r) (i : Nat) :
    isNonOverlappingClaimBool rects i = true ↔ IsNonOverlappingClaim rects i := by
  unfold isNonOverlappingClaimBool
  by_cases hi : i < rects.length
  · simp only [hi, ↓reduceDIte, part2InnerBool_eq_true_iff rects hvalid hi 0,
      Nat.zero_le, true_imp_iff, isNonOverlappingClaim_iff_of_lt hi]
  · simp only [hi, ↓reduceDIte, Bool.false_eq_true, false_iff]
    exact fun ⟨hlt, _⟩ => hi hlt

theorem isNonOverlappingClaimBool_eq_false_iff (rects : List Rect)
    (hvalid : ∀ r ∈ rects, ValidRect r) (i : Nat) :
    isNonOverlappingClaimBool rects i = false ↔ ¬ IsNonOverlappingClaim rects i := by
  rw [← Bool.not_eq_true, isNonOverlappingClaimBool_eq_true_iff rects hvalid i]

theorem part2OuterLoop_of_ge (rects : List Rect) {i : Nat} (hge : rects.length ≤ i) :
    part2OuterLoop rects i = .inl () := by
  have hsub : rects.length - i = 0 := Nat.sub_eq_zero_of_le hge
  simp [part2OuterLoop, hsub, part2OuterAux]

theorem part2OuterLoop_step (rects : List Rect) {i : Nat} (hi : i < rects.length) :
    part2OuterLoop rects i =
      (if part2InnerBool rects i rects[i] 0 then
        .inr ((i : Int) + 1)
      else
        part2OuterLoop rects (i + 1)) := by
  have hfuel : rects.length - i = (rects.length - (i + 1)) + 1 := by omega
  unfold part2OuterLoop
  conv => lhs; rw [hfuel]
  simp only [part2OuterAux, hi, ↓reduceDIte]

private theorem part2OuterAux_spec (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r) :
    ∀ (fuel i₀ : Nat), rects.length ≤ i₀ + fuel →
      ((part2OuterAux rects fuel i₀ = .inl () ↔
          ∀ i, i₀ ≤ i → i < rects.length → ¬ IsNonOverlappingClaim rects i) ∧
       (∀ id : Int, part2OuterAux rects fuel i₀ = .inr id ↔
          ∃ i : Nat, i₀ ≤ i ∧ id = (i : Int) + 1 ∧ IsNonOverlappingClaim rects i ∧
            ∀ i', i₀ ≤ i' → i' < i → ¬ IsNonOverlappingClaim rects i'))
  | 0, i₀, hcov => by
    simp only [part2OuterAux, true_iff, reduceCtorEq, false_iff, not_exists]
    refine ⟨fun i hi₀ hlt => by omega, fun id i ⟨hi₀, _, ⟨hlt, _⟩, _⟩ => by omega⟩
  | fuel + 1, i₀, hcov => by
    by_cases hi₀ : i₀ < rects.length
    · have ih := part2OuterAux_spec rects hvalid fuel (i₀ + 1) (by omega)
      have hinner_iff :
          part2InnerBool rects i₀ (rects[i₀]'hi₀) 0 = true ↔ IsNonOverlappingClaim rects i₀ := by
        rw [part2InnerBool_eq_true_iff rects hvalid hi₀ 0, isNonOverlappingClaim_iff_of_lt hi₀]
        simp
      simp only [part2OuterAux, hi₀, ↓reduceDIte]
      by_cases hinner : part2InnerBool rects i₀ (rects[i₀]'hi₀) 0 = true
      · have hclaim₀ : IsNonOverlappingClaim rects i₀ := hinner_iff.mp hinner
        simp only [hinner, ↓reduceIte, reduceCtorEq, false_iff, Sum.inr.injEq]
        refine ⟨?_, fun id => ?_⟩
        · intro hall
          exact hall i₀ (Nat.le_refl i₀) hi₀ hclaim₀
        · constructor
          · intro hid
            refine ⟨i₀, Nat.le_refl i₀, hid.symm, hclaim₀, fun i' hi' hlt => by omega⟩
          · rintro ⟨i, hi_ge, rfl, _, hmin⟩
            rcases Nat.eq_or_lt_of_le hi_ge with rfl | hlt
            · rfl
            · exact False.elim (hmin i₀ (Nat.le_refl i₀) hlt hclaim₀)
      · have hinner_f : part2InnerBool rects i₀ (rects[i₀]'hi₀) 0 = false :=
          Bool.eq_false_iff.mpr hinner
        have hnot₀ : ¬ IsNonOverlappingClaim rects i₀ := fun hc => hinner (hinner_iff.mpr hc)
        simp only [hinner_f, Bool.false_eq_true, ↓reduceIte, ih.1, ih.2]
        refine ⟨?_, fun id => ?_⟩
        · constructor
          · intro h i hi_ge hlt
            rcases Nat.eq_or_lt_of_le hi_ge with rfl | hgt
            · exact hnot₀
            · exact h i hgt hlt
          · intro h i hi_ge hlt
            exact h i (by omega) hlt
        · constructor
          · rintro ⟨i, hi_ge, rfl, hclaim, hmin⟩
            refine ⟨i, by omega, rfl, hclaim, fun i' hi' hlt => ?_⟩
            rcases Nat.eq_or_lt_of_le hi' with rfl | hgt
            · exact hnot₀
            · exact hmin i' hgt hlt
          · rintro ⟨i, hi_ge, rfl, hclaim, hmin⟩
            rcases Nat.eq_or_lt_of_le hi_ge with rfl | hgt
            · exact False.elim (hnot₀ hclaim)
            · refine ⟨i, hgt, rfl, hclaim, fun i' hi' hlt => hmin i' (by omega) hlt⟩
    · simp only [part2OuterAux, hi₀, ↓reduceDIte, true_iff, reduceCtorEq, false_iff, not_exists]
      refine ⟨fun i hi_ge hlt => by omega, fun id i ⟨hi_ge, _, ⟨hlt, _⟩, _⟩ => by omega⟩

theorem part2OuterLoop_eq_inl_iff (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r)
    (i₀ : Nat) :
    part2OuterLoop rects i₀ = .inl () ↔
      ∀ i, i₀ ≤ i → i < rects.length → ¬ IsNonOverlappingClaim rects i :=
  (part2OuterAux_spec rects hvalid (rects.length - i₀) i₀ (by omega)).1

theorem part2OuterLoop_eq_inr_iff (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r)
    (i₀ : Nat) (id : Int) :
    part2OuterLoop rects i₀ = .inr id ↔
      ∃ i : Nat, i₀ ≤ i ∧ id = (i : Int) + 1 ∧ IsNonOverlappingClaim rects i ∧
        ∀ i', i₀ ≤ i' → i' < i → ¬ IsNonOverlappingClaim rects i' :=
  (part2OuterAux_spec rects hvalid (rects.length - i₀) i₀ (by omega)).2 id

/-- Characterization of `part2Spec rects = .inl ()` (`None`): no claim is non-overlapping. -/
theorem part2Spec_eq_inl_iff (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r) :
    part2Spec rects = .inl () ↔ ∀ i < rects.length, ¬ IsNonOverlappingClaim rects i := by
  simpa [part2Spec] using part2OuterLoop_eq_inl_iff rects hvalid 0

/-- Characterization of `part2Spec rects = .inr id` (`Some id`): `id = i + 1` for the unique
    minimum `0`-based claim index `i` satisfying `IsNonOverlappingClaim rects i`. -/
theorem part2Spec_eq_inr_iff (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r) (id : Int) :
    part2Spec rects = .inr id ↔
      ∃ i : Nat, id = (i : Int) + 1 ∧ IsNonOverlappingClaim rects i ∧
        ∀ i' < i, ¬ IsNonOverlappingClaim rects i' := by
  simpa [part2Spec] using part2OuterLoop_eq_inr_iff rects hvalid 0 id

/-- Full semantic characterization theorem for `part2Spec`. -/
theorem part2Spec_spec (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r) :
    (part2Spec rects = .inl () ↔ ∀ i < rects.length, ¬ IsNonOverlappingClaim rects i) ∧
    (∀ id : Int, part2Spec rects = .inr id ↔
      ∃ i : Nat, id = (i : Int) + 1 ∧ IsNonOverlappingClaim rects i ∧
        ∀ i' < i, ¬ IsNonOverlappingClaim rects i') :=
  ⟨part2Spec_eq_inl_iff rects hvalid, part2Spec_eq_inr_iff rects hvalid⟩

/-- Pattern-match form of `part2Spec_spec`. -/
theorem part2Spec_match_spec (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r) :
    match part2Spec rects with
    | .inl () => ∀ i < rects.length, ¬ IsNonOverlappingClaim rects i
    | .inr id =>
      ∃ i : Nat, id = (i : Int) + 1 ∧ IsNonOverlappingClaim rects i ∧
        ∀ i' < i, ¬ IsNonOverlappingClaim rects i' := by
  cases h : part2Spec rects with
  | inl u =>
    cases u
    exact (part2Spec_eq_inl_iff rects hvalid).mp h
  | inr id =>
    exact (part2Spec_eq_inr_iff rects hvalid id).mp h

/-! ## 5. Inner-Loop & Outer-Loop Invariant Step Lemmas -/

/-- Inner-loop invariant at `j = 0`: vacuously holds. -/
theorem innerLoop_inv_zero (rects : List Rect) {i : Nat} (hi : i < rects.length) :
    ∀ j' (_ : j' < 0), j' ≠ i → rectsDisjoint rects[i] rects[j'] := by
  intro j' hj'
  omega

/-- Inner-loop self-skip step (`if i == j { continue }`): preserves the prefix disjointness
    invariant from `j` to `j + 1`. -/
theorem innerLoop_step_eq (rects : List Rect) {i j : Nat}
    (hi : i < rects.length) (hj : j < rects.length)
    (hinv : ∀ j' (_ : j' < j), j' ≠ i → rectsDisjoint rects[i] rects[j'])
    (heq : j = i) :
    ∀ j' (_ : j' < j + 1), j' ≠ i → rectsDisjoint rects[i] rects[j'] := by
  intro j' hj' hne
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
  · exact hinv j' hlt hne
  · exact False.elim (hne heq)

/-- Inner-loop disjoint step (propositional): advancing from `j` to `j + 1` after establishing
    `rectsDisjoint rects[i] rects[j]`. -/
theorem innerLoop_step_disjoint (rects : List Rect) {i j : Nat}
    (hi : i < rects.length) (hj : j < rects.length)
    (hinv : ∀ j' (_ : j' < j), j' ≠ i → rectsDisjoint rects[i] rects[j'])
    (hdisj : rectsDisjoint rects[i] rects[j]) :
    ∀ j' (_ : j' < j + 1), j' ≠ i → rectsDisjoint rects[i] rects[j'] := by
  intro j' hj' hne
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
  · exact hinv j' hlt hne
  · exact hdisj

/-- Inner-loop separating-axis `true` step: advancing from `j` to `j + 1` when
    `sepAxisBool rects[i] rects[j] = true`. -/
theorem innerLoop_step_sepAxis_true (rects : List Rect) {i j : Nat}
    (hi : i < rects.length) (hj : j < rects.length)
    (hinv : ∀ j' (_ : j' < j), j' ≠ i → rectsDisjoint rects[i] rects[j'])
    (hsep : sepAxisBool rects[i] rects[j] = true) :
    ∀ j' (_ : j' < j + 1), j' ≠ i → rectsDisjoint rects[i] rects[j'] :=
  innerLoop_step_disjoint rects hi hj hinv (rectsDisjoint_of_sepAxisBool_eq_true hsep)

/-- Inner-loop early `break` step (`sepAxisBool rects[i] rects[j] = false` with `j ≠ i`):
    refutes `IsNonOverlappingClaim rects i`. -/
theorem innerLoop_break_not_claim (rects : List Rect)
    (hvalid : ∀ r ∈ rects, ValidRect r) {i j : Nat}
    (hi : i < rects.length) (hj : j < rects.length) (hne : j ≠ i)
    (hsep : sepAxisBool rects[i] rects[j] = false) :
    ¬ IsNonOverlappingClaim rects i := by
  intro ⟨_, hdisj⟩
  have hai : ValidRect rects[i] := hvalid _ (List.getElem_mem hi)
  have hbk : ValidRect rects[j] := hvalid _ (List.getElem_mem hj)
  have hnot : ¬ rectsDisjoint rects[i] rects[j] :=
    (sepAxisBool_eq_false_iff_not_disjoint _ _ hai hbk).mp hsep
  exact hnot (hdisj j hj hne)

/-- Inner-loop completion (`j = rects.length` without breaking): establishes
    `IsNonOverlappingClaim rects i`. -/
theorem innerLoop_done_claim (rects : List Rect) {i : Nat} (hi : i < rects.length)
    (hinv : ∀ j' (_ : j' < rects.length), j' ≠ i → rectsDisjoint rects[i] rects[j']) :
    IsNonOverlappingClaim rects i :=
  ⟨hi, fun j hj hne => hinv j hj hne⟩

/-- Outer-loop invariant at `i = 0`: vacuously holds. -/
theorem outerLoop_inv_zero (rects : List Rect) :
    ∀ i' < 0, ¬ IsNonOverlappingClaim rects i' := by
  intro i' hi'
  omega

/-- Outer-loop advance step (`good = false`): extends `∀ i' < i, ¬ IsNonOverlappingClaim rects i'`
    to `i + 1`. -/
theorem outerLoop_step_not_claim (rects : List Rect) {i : Nat}
    (hinv : ∀ i' < i, ¬ IsNonOverlappingClaim rects i')
    (hnot : ¬ IsNonOverlappingClaim rects i) :
    ∀ i' < i + 1, ¬ IsNonOverlappingClaim rects i' := by
  intro i' hi'
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | rfl
  · exact hinv i' hlt
  · exact hnot

/-- Outer-loop early `return Some(i + 1)` step (`good = true`): proves that `.inr ((i : Int) + 1)`
    equals `part2Spec rects`. -/
theorem outerLoop_found_eq_part2Spec (rects : List Rect)
    (hvalid : ∀ r ∈ rects, ValidRect r) {i : Nat}
    (hinv : ∀ i' < i, ¬ IsNonOverlappingClaim rects i')
    (hclaim : IsNonOverlappingClaim rects i) :
    part2Spec rects = .inr ((i : Int) + 1) :=
  (part2Spec_eq_inr_iff rects hvalid ((i : Int) + 1)).mpr ⟨i, rfl, hclaim, hinv⟩

/-- Outer-loop completion `return None` (`i = rects.length`): proves that `.inl ()`
    equals `part2Spec rects`. -/
theorem outerLoop_done_eq_part2Spec (rects : List Rect)
    (hvalid : ∀ r ∈ rects, ValidRect r)
    (hinv : ∀ i' < rects.length, ¬ IsNonOverlappingClaim rects i') :
    part2Spec rects = .inl () :=
  (part2Spec_eq_inl_iff rects hvalid).mpr hinv

/-! ## 6. `Int`-Indexed Bridge Lemmas for LLBC Vector/Slice Loops -/

theorem int_toNat_lt_of_lt {n : Nat} {idx : Int} (h0 : 0 ≤ idx) (hlt : idx < (n : Int)) :
    idx.toNat < n := by
  omega

theorem getElem?_toNat_eq_some {α : Type} (xs : List α) {idx : Int}
    (h0 : 0 ≤ idx) (hlt : idx < (xs.length : Int)) :
    xs[idx.toNat]? = some (xs[idx.toNat]'(by omega)) :=
  List.getElem?_eq_getElem (by omega)

theorem toNat_add_one {idx : Int} (h0 : 0 ≤ idx) :
    (idx + 1).toNat = idx.toNat + 1 := by
  omega

theorem natCast_toNat_eq {idx : Int} (h0 : 0 ≤ idx) :
    ((idx.toNat : Nat) : Int) = idx := by
  omega

theorem toNat_ne_of_ne {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j) (hne : i ≠ j) :
    i.toNat ≠ j.toNat := by
  omega

/-! ## 7. Canonical Advent of Code 2018 Day 03 Worked Example -/

/-- Worked example from the AoC 2018 Day 03 problem description:
    - `#1 @ 1,3: 4x4`
    - `#2 @ 3,1: 4x4`
    - `#3 @ 5,5: 2x2` -/
def exampleRects : List Rect :=
  [(1, (3, (4, 4))), (3, (1, (4, 4))), (5, (5, (2, 2)))]

theorem exampleRects_valid : ∀ r ∈ exampleRects, ValidRect r := by decide

theorem exampleRects_overlap_0_1 :
    rectCovers (1, (3, (4, 4))) 3 3 ∧ rectCovers (3, (1, (4, 4))) 3 3 := by decide

theorem part2Spec_exampleRects : part2Spec exampleRects = .inr 3 := by decide

theorem exampleRects_claim2_unique_min :
    IsNonOverlappingClaim exampleRects 2 ∧ ∀ i' < 2, ¬ IsNonOverlappingClaim exampleRects i' := by
  obtain ⟨i, hid, hclaim, hmin⟩ :=
    (part2Spec_eq_inr_iff exampleRects exampleRects_valid 3).mp part2Spec_exampleRects
  have hi : i = 2 := by omega
  subst hi
  exact ⟨hclaim, hmin⟩

end LeanDev.LLBC.Aoc2018Day03
