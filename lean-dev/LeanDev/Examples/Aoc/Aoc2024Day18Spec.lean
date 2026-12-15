/-
  Pure Mathematical 4-Neighbor Grid Shortest-Path BFS Specification,
  BFS Queue-Monotonicity Loop-Invariant Lemmas, and `first_blocking`
  Binary-Search Cutoff Theorems for Advent of Code 2024 Day 18 (`bfs` & `first_blocking`).

  Mirrors `Aoc2024Day18/Spec.lean` and `Proof.lean` over `LLBC`'s `Int` and tuple
  representations, parameterized by grid side length `side : Nat` (`1 ≤ side`,
  specializing immediately to `side = 71` for full AoC and `side = 7` for the
  official 25-byte AoC worked example).
-/

namespace LeanDev.LLBC.Aoc2024Day18

/-! ## Section 1: Parametric `side × side` Grid, Types, & Reachability Specification -/

/-- 2D integer grid coordinate `(x, y)` matching `LLBC.Ty.pair .int .int`. -/
abbrev Coord : Type := Int × Int

/-- BFS frontier queue entry `(x, (y, steps))` matching right-nested
    `LLBC.Ty.pair .int (.pair .int .int)`. -/
abbrev BfsNode : Type := Int × (Int × Int)

@[inline] def BfsNode.x (n : BfsNode) : Int := n.1
@[inline] def BfsNode.y (n : BfsNode) : Int := n.2.1
@[inline] def BfsNode.steps (n : BfsNode) : Int := n.2.2
@[inline] def BfsNode.mkNode (x y steps : Int) : BfsNode := (x, (y, steps))

@[simp] theorem BfsNode.x_mk (x y steps : Int) : BfsNode.x (x, (y, steps)) = x := rfl
@[simp] theorem BfsNode.y_mk (x y steps : Int) : BfsNode.y (x, (y, steps)) = y := rfl
@[simp] theorem BfsNode.steps_mk (x y steps : Int) : BfsNode.steps (x, (y, steps)) = steps := rfl
@[simp] theorem BfsNode.eta (n : BfsNode) : (n.x, (n.y, n.steps)) = n := rfl

/-- Coordinates `(x, y)` lie inside the `side × side` grid `[0, side) × [0, side)`. -/
def InBounds (side : Nat) (x y : Nat) : Prop := x < side ∧ y < side

instance instDecidableInBounds (side x y : Nat) : Decidable (InBounds side x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem inBounds_zero_zero {side : Nat} (hside : 1 ≤ side) : InBounds side 0 0 := ⟨by omega, by omega⟩
theorem inBounds_target {side : Nat} (hside : 1 ≤ side) : InBounds side (side - 1) (side - 1) :=
  ⟨by omega, by omega⟩
theorem InBounds.side_pos {side x y : Nat} (h : InBounds side x y) : 1 ≤ side := by
  have := h.1; omega

/-- Row-major linear index `y * side + x` of an in-bounds coordinate is `< side * side`. -/
theorem grid_index_lt {side x y : Nat} (h : InBounds side x y) :
    y * side + x < side * side := by
  have hy1 : (y + 1) * side ≤ side * side := Nat.mul_le_mul_right side (Nat.succ_le_of_lt h.2)
  have hmul : (y + 1) * side = y * side + side := Nat.succ_mul y side
  have hx : x < side := h.1
  omega

/-- Row-major linear index `y * side + x` is injective on `InBounds side`. -/
theorem grid_index_inj {side x₁ y₁ x₂ y₂ : Nat}
    (h₁ : InBounds side x₁ y₁) (h₂ : InBounds side x₂ y₂)
    (heq : y₁ * side + x₁ = y₂ * side + x₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hs : 0 < side := by have := h₁.1; omega
  have hmod₁ : (y₁ * side + x₁) % side = x₁ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1]
  have hmod₂ : (y₂ * side + x₂) % side = x₂ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1]
  have hx : x₁ = x₂ := by rw [← hmod₁, heq, hmod₂]
  subst hx
  have hmul : y₁ * side = y₂ * side := Nat.add_right_cancel heq
  have hy : y₁ = y₂ := by
    have hd₁ : y₁ * side / side = y₁ := Nat.mul_div_cancel y₁ hs
    have hd₂ : y₂ * side / side = y₂ := Nat.mul_div_cancel y₂ hs
    rw [← hd₁, hmul, hd₂]
  exact ⟨rfl, hy⟩

/-- Row-major linear index `y * side + x = 0` iff `x = 0 ∧ y = 0` for in-bounds cells. -/
theorem grid_index_eq_zero_iff {side x y : Nat} (h : InBounds side x y) :
    y * side + x = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro heq
    have h0 : InBounds side 0 0 := ⟨by have := h.1; omega, by have := h.1; omega⟩
    exact grid_index_inj h h0 (by simpa using heq)
  · rintro ⟨rfl, rfl⟩
    simp

/-- `Int`-indexed row-major linear index bounds for `[0, side) × [0, side)`. -/
theorem int_grid_index_bounds {side : Nat} {x y : Int}
    (hx0 : 0 ≤ x) (hx1 : x < (side : Int))
    (hy0 : 0 ≤ y) (hy1 : y < (side : Int)) :
    0 ≤ y * (side : Int) + x ∧ y * (side : Int) + x < ((side * side : Nat) : Int) ∧
    (y * (side : Int) + x).toNat = y.toNat * side + x.toNat := by
  have hib : InBounds side x.toNat y.toNat := ⟨by omega, by omega⟩
  have hlt := grid_index_lt hib
  have hx_eq : ((x.toNat : Nat) : Int) = x := Int.toNat_of_nonneg hx0
  have hy_eq : ((y.toNat : Nat) : Int) = y := Int.toNat_of_nonneg hy0
  have hidx_eq : ((y.toNat * side + x.toNat : Nat) : Int) = y * (side : Int) + x := by
    rw [Int.natCast_add, Int.natCast_mul, hy_eq, hx_eq]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hidx_eq]; exact Int.ofNat_lt.mpr hlt
  · rw [← hidx_eq]; exact Int.toNat_natCast _

/-- All byte coordinates in `bytes` lie inside `[0, side) × [0, side)`. -/
def ValidBytes (side : Nat) (bytes : List Coord) : Prop :=
  ∀ p ∈ bytes, 0 ≤ p.1 ∧ p.1 < (side : Int) ∧ 0 ≤ p.2 ∧ p.2 < (side : Int)

/-- Executable Boolean checker for `ValidBytes side bytes`. -/
def checkValidBytes (side : Nat) (bytes : List Coord) : Bool :=
  bytes.all fun p =>
    decide (0 ≤ p.1) && decide (p.1 < (side : Int)) &&
    decide (0 ≤ p.2) && decide (p.2 < (side : Int))

theorem checkValidBytes_eq_true_iff (side : Nat) (bytes : List Coord) :
    checkValidBytes side bytes = true ↔ ValidBytes side bytes := by
  unfold checkValidBytes ValidBytes
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have hp' := h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
    exact ⟨hp'.1.1.1, hp'.1.1.2, hp'.1.2, hp'.2⟩
  · intro h p hp
    obtain ⟨h1, h2, h3, h4⟩ := h p hp
    simp [h1, h2, h3, h4]

instance instDecidableValidBytes (side : Nat) (bytes : List Coord) :
    Decidable (ValidBytes side bytes) :=
  decidable_of_iff (checkValidBytes side bytes = true) (checkValidBytes_eq_true_iff side bytes)

theorem ValidBytes.take {side : Nat} {bytes : List Coord} (hv : ValidBytes side bytes) (k : Nat) :
    ValidBytes side (bytes.take k) :=
  fun p hp => hv p (List.mem_of_mem_take hp)

/-- Whether cell `(x, y)` is blocked by any of the first `k` fallen bytes. -/
def blocked (bytes : List Coord) (k : Nat) (x y : Nat) : Bool :=
  (bytes.take k).any fun p => p.1 == (x : Int) && p.2 == (y : Int)

/-- Zero fallen bytes leave every cell unblocked. -/
@[simp] theorem blocked_zero (bytes : List Coord) (x y : Nat) : blocked bytes 0 x y = false := by
  simp [blocked]

/-- Adding byte `k` blocks cell `(x, y)` iff it was already blocked or `bytes[k]` lands on `(x, y)`. -/
theorem blocked_succ (bytes : List Coord) {k : Nat} (hk : k < bytes.length) (x y : Nat) :
    blocked bytes (k + 1) x y =
      (blocked bytes k x y || (bytes[k].1 == (x : Int) && bytes[k].2 == (y : Int))) := by
  induction k generalizing bytes with
  | zero => cases bytes with | nil => simp at hk | cons _ _ => simp [blocked]
  | succ k ih =>
    cases bytes with
    | nil => simp at hk
    | cons _ tl =>
      have ih' := ih tl (by simpa using hk)
      simp only [blocked, List.take_succ_cons, List.any_cons, List.getElem_cons_succ] at ih' ⊢
      rw [ih', Bool.or_assoc]

/-- Clamping `k ≥ bytes.length` does not change `blocked`. -/
theorem blocked_of_ge_length (bytes : List Coord) {k : Nat} (hk : bytes.length ≤ k) (x y : Nat) :
    blocked bytes k x y = blocked bytes bytes.length x y := by
  simp [blocked, List.take_of_length_le hk]

/-- Characterization of `blocked bytes k x y = true` via list membership in `bytes.take k`. -/
theorem blocked_eq_true_iff {bytes : List Coord} {k x y : Nat} :
    blocked bytes k x y = true ↔ ((x : Int), (y : Int)) ∈ bytes.take k := by
  simp only [blocked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, hp, rfl, rfl⟩ => hp, fun hp => ⟨((x : Int), (y : Int)), hp, rfl, rfl⟩⟩

/-- Characterization of `blocked bytes k x y = false` via non-membership in `bytes.take k`. -/
theorem blocked_eq_false_iff {bytes : List Coord} {k x y : Nat} :
    blocked bytes k x y = false ↔ ((x : Int), (y : Int)) ∉ bytes.take k := by
  rw [← Bool.not_eq_true, blocked_eq_true_iff]

/-- Blocking is monotone in the byte prefix length `k`. -/
theorem blocked_mono {bytes : List Coord} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {x y : Nat} (h : blocked bytes k₁ x y = true) : blocked bytes k₂ x y = true := by
  rw [blocked_eq_true_iff] at h ⊢
  exact (List.take_sublist_take_left hk).mem h

/-- Unblocked cells remain unblocked for smaller byte prefixes. -/
theorem blocked_false_mono {bytes : List Coord} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {x y : Nat} (h : blocked bytes k₂ x y = false) : blocked bytes k₁ x y = false := by
  cases hb : blocked bytes k₁ x y with
  | false => rfl
  | true => rw [blocked_mono hk hb] at h; cases h

/-- Obstacle modifier clearing `(0, 0)` (capturing Rust `bfs`'s unconditional
    `queue.push_back((0, 0, 0)); grid[0] = true;` even when `(0, 0)` appeared in `bytes`). -/
def unblockOrigin (obs : Nat → Nat → Bool) (x y : Nat) : Bool :=
  if x = 0 ∧ y = 0 then false else obs x y

@[simp] theorem unblockOrigin_zero_zero (obs : Nat → Nat → Bool) : unblockOrigin obs 0 0 = false := rfl

theorem unblockOrigin_of_ne (obs : Nat → Nat → Bool) {x y : Nat} (hne : ¬ (x = 0 ∧ y = 0)) :
    unblockOrigin obs x y = obs x y := by simp [unblockOrigin, hne]

/-- When `obs 0 0 = false` (the standard AoC precondition), `unblockOrigin obs = obs`. -/
theorem unblockOrigin_eq_self {obs : Nat → Nat → Bool} (h00 : obs 0 0 = false) :
    unblockOrigin obs = obs := by
  funext x y; unfold unblockOrigin; split
  · rename_i hxy; rw [hxy.1, hxy.2, h00]
  · rfl

/-- 4-neighbor Manhattan adjacency on `Nat` grid coordinates. -/
def Adj (x1 y1 x2 y2 : Nat) : Prop :=
  (x2 = x1 + 1 ∧ y2 = y1) ∨
  (x2 = x1 ∧ y2 = y1 + 1) ∨
  (x1 = x2 + 1 ∧ y2 = y1) ∨
  (x2 = x1 ∧ y1 = y2 + 1)

theorem Adj.symm {x1 y1 x2 y2 : Nat} (h : Adj x1 y1 x2 y2) : Adj x2 y2 x1 y1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)

/-- `(x, y)` is reachable from `(0, 0)` in `d` 4-neighbor steps within the `side × side` grid
    avoiding obstacles `obs`. -/
inductive ReachableIn (side : Nat) (obs : Nat → Nat → Bool) : Nat → Nat → Nat → Prop where
  | zero : InBounds side 0 0 → !obs 0 0 → ReachableIn side obs 0 0 0
  | step {x y nx ny d : Nat} :
      ReachableIn side obs x y d →
      Adj x y nx ny →
      InBounds side nx ny →
      !obs nx ny →
      ReachableIn side obs nx ny (d + 1)

/-- Constructor helper for `ReachableIn.zero` from `1 ≤ side` and `obs 0 0 = false`. -/
theorem ReachableIn.zero_of_side_pos {side : Nat} {obs : Nat → Nat → Bool}
    (hside : 1 ≤ side) (h00 : obs 0 0 = false) :
    ReachableIn side obs 0 0 0 :=
  ReachableIn.zero (inBounds_zero_zero hside) (by simp [h00])

/-- Every reachable cell lies within the `side × side` grid bounds. -/
theorem ReachableIn.inBounds {side : Nat} {obs : Nat → Nat → Bool} {x y d : Nat}
    (h : ReachableIn side obs x y d) : InBounds side x y := by
  cases h <;> assumption

/-- Any reachable cell witnesses `1 ≤ side`. -/
theorem ReachableIn.side_pos {side : Nat} {obs : Nat → Nat → Bool} {x y d : Nat}
    (h : ReachableIn side obs x y d) : 1 ≤ side :=
  h.inBounds.side_pos

/-- Every reachable cell is free of obstacles. -/
theorem ReachableIn.not_obs {side : Nat} {obs : Nat → Nat → Bool} {x y d : Nat}
    (h : ReachableIn side obs x y d) : obs x y = false := by
  cases h with
  | zero _ h0 => simpa using h0
  | step _ _ _ hobs => simpa using hobs

/-- Every reachable path starts from an unblocked origin `obs 0 0 = false`. -/
theorem ReachableIn.origin_not_obs {side : Nat} {obs : Nat → Nat → Bool} {x y d : Nat}
    (h : ReachableIn side obs x y d) : obs 0 0 = false := by
  induction h with
  | zero _ h0 => simpa using h0
  | step _ _ _ _ ih => exact ih

/-- Reachability is anti-monotone in obstacles: fewer obstacles preserve all paths. -/
theorem ReachableIn.mono {side : Nat} {obs₁ obs₂ : Nat → Nat → Bool}
    (h : ∀ x y, obs₁ x y = true → obs₂ x y = true)
    {x y d : Nat} (hr : ReachableIn side obs₂ x y d) :
    ReachableIn side obs₁ x y d := by
  induction hr with
  | zero hib h0 =>
    refine ReachableIn.zero hib ?_
    cases hb : obs₁ 0 0 with
    | false => rfl
    | true =>
      have := h 0 0 hb
      simp [this] at h0
  | step _ hadj hib hobs ih =>
    refine ReachableIn.step ih hadj hib ?_
    cases hb : obs₁ _ _ with
    | false => rfl
    | true =>
      have := h _ _ hb
      simp [this] at hobs

/-- Anti-monotonicity of reachability as the number of fallen bytes `k` increases:
    if `(x, y)` is reachable after `k₂` bytes, it was reachable after `k₁ ≤ k₂` bytes. -/
theorem ReachableIn.mono_blocked {side : Nat} {bytes : List Coord} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {x y d : Nat}
    (hr : ReachableIn side (blocked bytes k₂) x y d) :
    ReachableIn side (blocked bytes k₁) x y d :=
  hr.mono (fun _ _ h => blocked_mono hk h)

/-- With zero obstacles (`obs = fun _ _ => false`), every in-bounds cell `(x, y)` is reachable
    in `x + y` steps along the top edge then down column `x`. -/
theorem reachableIn_no_obs {side : Nat} {obs : Nat → Nat → Bool}
    (hfree : ∀ x y, InBounds side x y → obs x y = false)
    {x y : Nat} (hib : InBounds side x y) :
    ReachableIn side obs x y (x + y) := by
  induction y with
  | zero =>
    induction x with
    | zero =>
      simpa using ReachableIn.zero hib (by simp [hfree 0 0 hib])
    | succ x ihx =>
      have hib_prev : InBounds side x 0 := ⟨by have := hib.1; omega, hib.2⟩
      have hr_prev : ReachableIn side obs x 0 x := by simpa using ihx hib_prev
      have hstep := ReachableIn.step hr_prev (Or.inl ⟨rfl, rfl⟩) hib (by simp [hfree _ _ hib])
      simpa using hstep
  | succ y ihy =>
    have hib_prev : InBounds side x y := ⟨hib.1, by have := hib.2; omega⟩
    have hr_prev := ihy hib_prev
    exact ReachableIn.step hr_prev (Or.inr (Or.inl ⟨rfl, rfl⟩)) hib (by simp [hfree _ _ hib])

/-- At `k = 0` fallen bytes, `(side - 1, side - 1)` is always reachable in `2 * (side - 1)` steps. -/
theorem reachableIn_blocked_zero {side : Nat} (bytes : List Coord) (hside : 1 ≤ side) :
    ReachableIn side (blocked bytes 0) (side - 1) (side - 1) (2 * (side - 1)) := by
  have hr := reachableIn_no_obs (side := side) (obs := blocked bytes 0)
    (fun x y _ => blocked_zero bytes x y) (inBounds_target hside)
  have hsum : (side - 1) + (side - 1) = 2 * (side - 1) := by omega
  rwa [hsum] at hr

/-- `d` is the shortest-path distance from `(0, 0)` to `(tx, ty)` avoiding `obs`. -/
def IsShortestDist (side : Nat) (obs : Nat → Nat → Bool) (tx ty d : Nat) : Prop :=
  ReachableIn side obs tx ty d ∧ ∀ d', ReachableIn side obs tx ty d' → d ≤ d'

/-- `(tx, ty)` is unreachable from `(0, 0)` avoiding `obs`. -/
def Unreachable (side : Nat) (obs : Nat → Nat → Bool) (tx ty : Nat) : Prop :=
  ∀ d, ¬ ReachableIn side obs tx ty d

/-- Equivalence between the `d ≤ d'` and `∀ d' < d, ¬ ReachableIn` formulations of `IsShortestDist`. -/
theorem isShortestDist_iff_not_lt (side : Nat) (obs : Nat → Nat → Bool) (tx ty d : Nat) :
    IsShortestDist side obs tx ty d ↔
      ReachableIn side obs tx ty d ∧ ∀ d' < d, ¬ ReachableIn side obs tx ty d' := by
  unfold IsShortestDist
  constructor
  · rintro ⟨hr, hmin⟩
    refine ⟨hr, fun d' hd' hr' => ?_⟩
    have := hmin d' hr'
    omega
  · rintro ⟨hr, hno⟩
    refine ⟨hr, fun d' hr' => ?_⟩
    by_cases hlt : d' < d
    · exact False.elim (hno d' hlt hr')
    · omega

theorem IsShortestDist.le_of_reachable {side : Nat} {obs : Nat → Nat → Bool}
    {tx ty d d' : Nat}
    (hs : IsShortestDist side obs tx ty d) (hr : ReachableIn side obs tx ty d') :
    d ≤ d' :=
  hs.2 d' hr

theorem IsShortestDist.not_reachable_lt {side : Nat} {obs : Nat → Nat → Bool}
    {tx ty d d' : Nat}
    (hs : IsShortestDist side obs tx ty d) (hlt : d' < d) :
    ¬ ReachableIn side obs tx ty d' := by
  intro hr
  have := hs.2 d' hr
  omega

/-- Shortest-path distance to `(tx, ty)` is unique. -/
theorem IsShortestDist.unique {side : Nat} {obs : Nat → Nat → Bool}
    {tx ty d₁ d₂ : Nat}
    (h₁ : IsShortestDist side obs tx ty d₁)
    (h₂ : IsShortestDist side obs tx ty d₂) :
    d₁ = d₂ :=
  Nat.le_antisymm (h₁.2 d₂ h₂.1) (h₂.2 d₁ h₁.1)

theorem IsShortestDist.inBounds {side : Nat} {obs : Nat → Nat → Bool} {tx ty d : Nat}
    (hs : IsShortestDist side obs tx ty d) : InBounds side tx ty :=
  hs.1.inBounds

theorem IsShortestDist.not_obs {side : Nat} {obs : Nat → Nat → Bool} {tx ty d : Nat}
    (hs : IsShortestDist side obs tx ty d) : obs tx ty = false :=
  hs.1.not_obs

theorem IsShortestDist.zero_zero {side : Nat} {obs : Nat → Nat → Bool}
    (hside : 1 ≤ side) (h00 : obs 0 0 = false) :
    IsShortestDist side obs 0 0 0 :=
  ⟨ReachableIn.zero_of_side_pos hside h00, fun _ _ => Nat.zero_le _⟩

/-- Unreachability is monotone under adding obstacles. -/
theorem Unreachable.mono {side : Nat} {obs₁ obs₂ : Nat → Nat → Bool}
    (h : ∀ x y, obs₁ x y = true → obs₂ x y = true)
    {tx ty : Nat} (hu : Unreachable side obs₁ tx ty) :
    Unreachable side obs₂ tx ty :=
  fun d hr => hu d (hr.mono h)

/-- Unreachability is preserved as more bytes fall (`k₁ ≤ k₂`). -/
theorem Unreachable.mono_blocked {side : Nat} {bytes : List Coord} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {tx ty : Nat}
    (hu : Unreachable side (blocked bytes k₁) tx ty) :
    Unreachable side (blocked bytes k₂) tx ty :=
  fun d hr => hu d (hr.mono_blocked hk)

theorem not_unreachable_of_reachableIn {side : Nat} {obs : Nat → Nat → Bool}
    {tx ty d : Nat} (hr : ReachableIn side obs tx ty d) :
    ¬ Unreachable side obs tx ty :=
  fun hu => hu d hr

theorem unreachable_of_origin_blocked {side : Nat} {obs : Nat → Nat → Bool}
    (h00 : obs 0 0 = true) (tx ty : Nat) :
    Unreachable side obs tx ty := by
  intro d hr
  have := hr.origin_not_obs
  rw [h00] at this
  cases this

/-- A cell at shortest distance `d + 1` has an adjacent predecessor at shortest distance `d`. -/
theorem IsShortestDist.pred {side : Nat} {obs : Nat → Nat → Bool} {x y d : Nat}
    (hs : IsShortestDist side obs x y (d + 1)) :
    ∃ px py, ReachableIn side obs px py d ∧ Adj px py x y ∧ IsShortestDist side obs px py d := by
  match hs.1 with
  | .step hr hadj _ _ =>
    refine ⟨_, _, hr, hadj, hr, ?_⟩
    intro d' hr'
    have hstep := ReachableIn.step hr' hadj hs.inBounds (by simp [hs.not_obs])
    have hle := hs.2 (d' + 1) hstep
    omega

/-! ### Self-contained Pigeonhole Bound `IsShortestDist.lt_grid_size` (`d < side * side`) -/

private def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: removeFirst a ys

private theorem removeFirst_length_add_one {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (removeFirst a l).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
    unfold removeFirst
    by_cases hya : y = a
    · simp [hya]
    · simp only [hya, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hya rfl)
      · have ih := removeFirst_length_add_one hmem
        omega

private theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ removeFirst a l
  | [], h => h
  | y :: ys, h => by
    unfold removeFirst
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hne hya)
      · exact hmem
    · simp only [hya, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (mem_removeFirst_of_ne hne hmem)

private theorem pairwise_ne_length_le {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· ≠ ·) → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l₂, hp, hsub => by
    obtain ⟨hne_head, hp_xs⟩ := List.pairwise_cons.mp hp
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub_xs : ∀ x ∈ xs, x ∈ removeFirst a l₂ := fun x hx =>
      mem_removeFirst_of_ne (fun hxa => hne_head x hx hxa.symm) (hsub x (List.mem_cons_of_mem a hx))
    have ih := pairwise_ne_length_le hp_xs hsub_xs
    have hlen := removeFirst_length_add_one ha_mem
    simp only [List.length_cons]
    omega

private theorem shortest_path_cells {side : Nat} (obs : Nat → Nat → Bool) :
    ∀ d x y, IsShortestDist side obs x y d →
      ∃ l : List Nat,
        l.length = d + 1 ∧
        l.Pairwise (· ≠ ·) ∧
        (∀ c ∈ l, c < side * side) ∧
        (∀ c ∈ l, ∃ px py i,
          InBounds side px py ∧ c = py * side + px ∧ i ≤ d ∧ IsShortestDist side obs px py i)
  | 0, x, y, hs => by
    cases hs.1 with
    | zero hib _ =>
      refine ⟨[0], by simp, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        simpa using grid_index_lt hib
      · intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨0, 0, 0, hib, by simp, Nat.le_refl 0, hs⟩
  | d + 1, x, y, hs => by
    obtain ⟨px, py, _, _, hpred⟩ := hs.pred
    obtain ⟨l, hlen, hnodup, hlt, hmem⟩ := shortest_path_cells obs d px py hpred
    have hib := hs.inBounds
    let c' := y * side + x
    have hc'_lt : c' < side * side := grid_index_lt hib
    have hc'_ne : ∀ c ∈ l, c' ≠ c := by
      intro c hc hceq
      obtain ⟨cx, cy, i, hcib, hci_eq, hi, hci⟩ := hmem c hc
      have hxy := grid_index_inj hib hcib (hceq.trans hci_eq)
      rw [← hxy.1, ← hxy.2] at hci
      have hd_eq := hs.unique hci
      omega
    refine ⟨c' :: l, by simp [hlen], List.pairwise_cons.mpr ⟨hc'_ne, hnodup⟩, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hc'_lt
      · exact hlt c hc
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨x, y, d + 1, hib, rfl, Nat.le_refl _, hs⟩
      · obtain ⟨cx, cy, i, hcib, hceq, hi, hci⟩ := hmem c hc
        exact ⟨cx, cy, i, hcib, hceq, by omega, hci⟩

/-- Every shortest-path distance on the `side × side` grid is strictly less than `side * side`. -/
theorem IsShortestDist.lt_grid_size {side : Nat} {obs : Nat → Nat → Bool} {x y d : Nat}
    (hs : IsShortestDist side obs x y d) : d < side * side := by
  obtain ⟨l, hlen, hnodup, hlt, _⟩ := shortest_path_cells obs d x y hs
  have hle := pairwise_ne_length_le hnodup (l₂ := List.range (side * side))
    (fun c hc => List.mem_range.mpr (hlt c hc))
  simp only [List.length_range] at hle
  omega

/-! ### `71×71` (Full AoC) Specializations -/

abbrev gridSide71 : Nat := 71
abbrev targetCoord71 : Nat := 70
abbrev InBounds71 : Nat → Nat → Prop := InBounds 71
abbrev ValidBytes71 : List Coord → Prop := ValidBytes 71
abbrev ReachableIn71 : (Nat → Nat → Bool) → Nat → Nat → Nat → Prop := ReachableIn 71
abbrev IsShortestDist71 : (Nat → Nat → Bool) → Nat → Nat → Nat → Prop := IsShortestDist 71
abbrev Unreachable71 : (Nat → Nat → Bool) → Nat → Nat → Prop := Unreachable 71

/-! ## Section 2: Pure Grid-Initialization Invariants (`fill(false)`, Obstacles, Origin) -/

theorem getElem!_list_set_self {α : Type} [Inhabited α] (l : List α) (i : Nat) (v : α)
    (hi : i < l.length) : (l.set i v)[i]! = v := by
  have hi' : i < (l.set i v).length := by simpa using hi
  rw [getElem!_pos _ i hi', List.getElem_set_self hi']

theorem getElem!_list_set_ne {α : Type} [Inhabited α] (l : List α) (i j : Nat) (v : α)
    (hj : j < l.length) (hne : i ≠ j) : (l.set i v)[j]! = l[j]! := by
  have hj' : j < (l.set i v).length := by simpa using hj
  rw [getElem!_pos _ j hj', List.getElem_set_ne hne hj', ← getElem!_pos l j hj]

theorem list_set_getElem!_self {α : Type} [Inhabited α] (l : List α) (i : Nat)
    (hi : i < l.length) : l.set i l[i]! = l := by
  rw [getElem!_pos l i hi, List.set_getElem_self hi]

theorem getElem!_set_true_preserve {l : List Bool} {si j : Nat}
    (hsi : si < l.length) (hj : j < l.length) (h : l[j]! = true) :
    (l.set si true)[j]! = true := by
  by_cases heq : j = si
  · rw [heq, getElem!_list_set_self l si true hsi]
  · rw [getElem!_list_set_ne l si j true hj (Ne.symm heq)]; exact h

theorem count_false_le_length : ∀ (l : List Bool), l.count false ≤ l.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    have ih := count_false_le_length bs
    cases b <;> simp <;> omega

theorem count_false_set_true :
    ∀ {l : List Bool} {i : Nat}, i < l.length → l[i]! = false →
      (l.set i true).count false + 1 = l.count false ∧ 1 ≤ l.count false
  | [], _, hi, _ => by simp at hi
  | b :: bs, 0, _, hfalse => by
    have hb : b = false := by simpa using hfalse
    subst hb
    simp
  | b :: bs, j + 1, hi, hfalse => by
    have hj : j < bs.length := by simpa using hi
    have hbj : bs[j]! = false := by
      rw [getElem!_pos (b :: bs) (j + 1) hi] at hfalse
      rw [getElem!_pos bs j hj]
      simpa using hfalse
    obtain ⟨heq, hpos⟩ := count_false_set_true hj hbj
    cases b with
    | false =>
      simp only [List.set_cons_succ, List.count_cons, beq_self_eq_true, ↓reduceIte]
      omega
    | true =>
      have htf : (true == false) = false := rfl
      simp only [List.set_cons_succ, List.count_cons, htf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- Loop invariant for filling `grid : List Bool` of length `side * side` with `false`
    over `0 .. side * side`. -/
structure GridFillInv (side idx : Nat) (grid : List Bool) : Prop where
  idx_le : idx ≤ side * side
  grid_len : grid.length = side * side
  prefix_false : ∀ k < idx, grid[k]! = false

theorem gridFillInv_init {side : Nat} {grid : List Bool}
    (hlen : grid.length = side * side) :
    GridFillInv side 0 grid :=
  { idx_le := Nat.zero_le _
    grid_len := hlen
    prefix_false := fun _ hk => by omega }

theorem gridFillInv_step {side idx : Nat} {grid : List Bool}
    (hinv : GridFillInv side idx grid) (hlt : idx < side * side) :
    GridFillInv side (idx + 1) (grid.set idx false) := by
  have hidx_len : idx < grid.length := by rw [hinv.grid_len]; exact hlt
  refine
    { idx_le := by omega
      grid_len := by simp [hinv.grid_len]
      prefix_false := fun k hk => ?_ }
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk_lt | hkeq
  · rw [getElem!_list_set_ne grid idx k false (by rw [hinv.grid_len]; omega) (by omega)]
    exact hinv.prefix_false k hk_lt
  · rw [hkeq]
    exact getElem!_list_set_self grid idx false hidx_len

theorem gridFillInv_exit_eq_replicate {side : Nat} {grid : List Bool}
    (hinv : GridFillInv side (side * side) grid) :
    grid = List.replicate (side * side) false := by
  refine List.ext_getElem (by simp [hinv.grid_len]) fun k hk₁ hk₂ => ?_
  have hget := hinv.prefix_false k (by simpa [hinv.grid_len] using hk₁)
  rw [getElem!_pos grid k hk₁] at hget
  simp [hget]

/-- Loop invariant for marking the first `i` obstacle bytes `bytes[0..i]` in `grid`:
    every in-bounds cell `(x, y)` satisfies `grid[y * side + x]! = blocked bytes i x y`. -/
structure GridObstacleInv (side : Nat) (bytes : List Coord) (i : Nat) (grid : List Bool) : Prop where
  grid_len : grid.length = side * side
  i_le_len : i ≤ bytes.length
  cell_eq : ∀ x y, InBounds side x y → grid[y * side + x]! = blocked bytes i x y

/-- Freshly `false`-replicated grid satisfies `GridObstacleInv` at `i = 0`. -/
theorem gridObstacleInv_replicate_false (side : Nat) (bytes : List Coord) :
    GridObstacleInv side bytes 0 (List.replicate (side * side) false) := by
  refine
    { grid_len := List.length_replicate ..
      i_le_len := Nat.zero_le _
      cell_eq := fun x y hxy => ?_ }
  have hlt : y * side + x < (List.replicate (side * side) false).length := by
    rw [List.length_replicate]
    exact grid_index_lt hxy
  rw [getElem!_pos (List.replicate (side * side) false) (y * side + x) hlt]
  simp [blocked_zero]

/-- Finishing `GridFillInv` at `idx = side * side` establishes `GridObstacleInv` at `i = 0`. -/
theorem gridObstacleInv_of_gridFillInv {side : Nat} (bytes : List Coord) {grid : List Bool}
    (hinv : GridFillInv side (side * side) grid) :
    GridObstacleInv side bytes 0 grid := by
  rw [gridFillInv_exit_eq_replicate hinv]
  exact gridObstacleInv_replicate_false side bytes

/-- Single step of the obstacle-marking loop `grid[bytes[i].1 * side + bytes[i].0] = true`. -/
theorem gridObstacleInv_step {side : Nat} {bytes : List Coord} {i : Nat} {grid : List Bool}
    (hinv : GridObstacleInv side bytes i grid)
    (hi : i < bytes.length)
    (hp : 0 ≤ bytes[i].1 ∧ bytes[i].1 < (side : Int) ∧
          0 ≤ bytes[i].2 ∧ bytes[i].2 < (side : Int)) :
    GridObstacleInv side bytes (i + 1)
      (grid.set (bytes[i].2.toNat * side + bytes[i].1.toNat) true) := by
  let px := bytes[i].1
  let py := bytes[i].2
  let si := py.toNat * side + px.toNat
  have hp_ib : InBounds side px.toNat py.toNat := ⟨by omega, by omega⟩
  have hsi_lt : si < grid.length := by
    rw [hinv.grid_len]
    exact grid_index_lt hp_ib
  have hpx_int : ((px.toNat : Nat) : Int) = px := Int.toNat_of_nonneg hp.1
  have hpy_int : ((py.toNat : Nat) : Int) = py := Int.toNat_of_nonneg hp.2.2.1
  refine
    { grid_len := by simp [hinv.grid_len]
      i_le_len := by omega
      cell_eq := fun x y hxy => ?_ }
  have hyx_lt : y * side + x < grid.length := by
    rw [hinv.grid_len]
    exact grid_index_lt hxy
  rw [blocked_succ bytes hi x y]
  by_cases heq : y * side + x = si
  · have hxy_eq := grid_index_inj hxy hp_ib heq
    rw [heq, getElem!_list_set_self grid si true hsi_lt]
    have hbx : (px == (x : Int)) = true := by
      rw [beq_iff_eq, hxy_eq.1, hpx_int]
    have hby : (py == (y : Int)) = true := by
      rw [beq_iff_eq, hxy_eq.2, hpy_int]
    simp [px, py, hbx, hby]
  · rw [getElem!_list_set_ne grid si (y * side + x) true hyx_lt (Ne.symm heq),
        hinv.cell_eq x y hxy]
    have hne_bool : (px == (x : Int) && py == (y : Int)) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      by_cases hx_eq : px = (x : Int)
      · right
        intro hy_eq
        apply heq
        have hx_nat : x = px.toNat := by omega
        have hy_nat : y = py.toNat := by omega
        simp [si, hx_nat, hy_nat]
      · exact Or.inl hx_eq
    change _ = (_ || (px == (x : Int) && py == (y : Int)))
    rw [hne_bool, Bool.or_false]

/-- Turnkey obstacle-loop step under `ValidBytes side bytes` and `Int` linear index. -/
theorem gridObstacleInv_step_validBytes {side : Nat} {bytes : List Coord} {i : Nat}
    {grid : List Bool}
    (hinv : GridObstacleInv side bytes i grid)
    (hvalid : ValidBytes side bytes)
    (hi : i < bytes.length) :
    GridObstacleInv side bytes (i + 1)
      (grid.set ((bytes[i].2 * (side : Int) + bytes[i].1).toNat) true) := by
  have hp := hvalid bytes[i] (List.getElem_mem hi)
  have hidx := (int_grid_index_bounds (side := side) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2.2
  rw [hidx]
  exact gridObstacleInv_step hinv hi hp

/-- Executable empty `side × side` `false` grid. -/
def initEmptyGrid (side : Nat) : List Bool :=
  List.replicate (side * side) false

/-- Executable obstacle-marking loop over `rem` bytes starting at index `i`. -/
def markObstaclesLoop (side : Nat) (bytes : List Coord) : Nat → Nat → List Bool → List Bool
  | _, 0, grid => grid
  | i, rem + 1, grid =>
    match bytes[i]? with
    | some (px, py) =>
      let idx := py.toNat * side + px.toNat
      markObstaclesLoop side bytes (i + 1) rem (grid.set idx true)
    | none => grid

/-- Executable obstacle grid after marking the first `max_bytes` coordinates from `bytes`. -/
def markObstacles (side max_bytes : Nat) (bytes : List Coord) : List Bool :=
  markObstaclesLoop side bytes 0 max_bytes (initEmptyGrid side)

theorem markObstaclesLoop_gridObstacleInv {side : Nat} {bytes : List Coord}
    (hvalid : ValidBytes side bytes) :
    ∀ rem i grid,
      i + rem ≤ bytes.length →
      GridObstacleInv side bytes i grid →
      GridObstacleInv side bytes (i + rem) (markObstaclesLoop side bytes i rem grid)
  | 0, i, grid, _, hinv => by simpa [markObstaclesLoop] using hinv
  | rem + 1, i, grid, hle, hinv => by
    have hi : i < bytes.length := by omega
    have hget : bytes[i]? = some bytes[i] := List.getElem?_eq_getElem hi
    have hp := hvalid bytes[i] (List.getElem_mem hi)
    have hstep := gridObstacleInv_step hinv hi hp
    unfold markObstaclesLoop
    rw [hget]
    have heq : i + (rem + 1) = (i + 1) + rem := by omega
    rw [heq]
    exact markObstaclesLoop_gridObstacleInv hvalid rem (i + 1) _ (by omega) hstep

/-- `markObstacles side max_bytes bytes` satisfies `GridObstacleInv` at `max_bytes`. -/
theorem markObstacles_gridObstacleInv {side max_bytes : Nat} {bytes : List Coord}
    (hmax : max_bytes ≤ bytes.length) (hvalid : ValidBytes side bytes) :
    GridObstacleInv side bytes max_bytes (markObstacles side max_bytes bytes) := by
  simpa [markObstacles, initEmptyGrid] using
    markObstaclesLoop_gridObstacleInv hvalid max_bytes 0 (initEmptyGrid side)
      (by simpa using hmax) (gridObstacleInv_replicate_false side bytes)

/-! ## Section 3: BFS Queue Monotonicity, Completeness, & Turnkey Loop Invariants -/

/-- The 4 cardinal step vectors `[(1, 0), (0, 1), (-1, 0), (0, -1)]` matching `2024/day18/src/main.rs`. -/
def bfsDirs : List Coord :=
  [(1, 0), (0, 1), (-1, 0), (0, -1)]

@[simp] theorem bfsDirs_length : bfsDirs.length = 4 := rfl

theorem bfsDirs_getElem (d : Nat) (hd : d < 4) :
    (d = 0 ∧ bfsDirs[d]! = (1, 0)) ∨
    (d = 1 ∧ bfsDirs[d]! = (0, 1)) ∨
    (d = 2 ∧ bfsDirs[d]! = (-1, 0)) ∨
    (d = 3 ∧ bfsDirs[d]! = (0, -1)) := by
  rcases d with _ | _ | _ | _ | d
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · omega

theorem bfsDirs_bounds (d : Nat) (hd : d < 4) :
    -1 ≤ (bfsDirs[d]!).1 ∧ (bfsDirs[d]!).1 ≤ 1 ∧
    -1 ≤ (bfsDirs[d]!).2 ∧ (bfsDirs[d]!).2 ≤ 1 := by
  rcases bfsDirs_getElem d hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    (rw [h]; decide)

/-- Whether direction index `d < 4` steps `(x, y)` to `(nx, ny)` in `Nat` coordinates. -/
def DirMatches (d : Nat) (x y nx ny : Nat) : Prop :=
  match d with
  | 0 => nx = x + 1 ∧ ny = y
  | 1 => nx = x ∧ ny = y + 1
  | 2 => x = nx + 1 ∧ ny = y
  | 3 => nx = x ∧ y = ny + 1
  | _ => False

/-- 4-neighbor adjacency is equivalent to matching one of the 4 `bfsDirs` directions. -/
theorem adj_iff_exists_dir {x y nx ny : Nat} :
    Adj x y nx ny ↔ ∃ d < 4, DirMatches d x y nx ny := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  · rintro ⟨d, _, h⟩
    rcases d with _ | _ | _ | _ | d
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · simp [DirMatches] at h

theorem dirMatches_inj {d x y nx₁ ny₁ nx₂ ny₂ : Nat} (hd : d < 4)
    (h₁ : DirMatches d x y nx₁ ny₁) (h₂ : DirMatches d x y nx₂ ny₂) :
    nx₁ = nx₂ ∧ ny₁ = ny₂ := by
  rcases d with _ | _ | _ | _ | d
  · simp only [DirMatches] at h₁ h₂; omega
  · simp only [DirMatches] at h₁ h₂; omega
  · simp only [DirMatches] at h₁ h₂; omega
  · simp only [DirMatches] at h₁ h₂; omega
  · omega

theorem dirMatches_of_step {d : Nat} {x y dx dy nx ny : Int}
    (hdir : (d = 0 ∧ (dx, dy) = (1, 0)) ∨
            (d = 1 ∧ (dx, dy) = (0, 1)) ∨
            (d = 2 ∧ (dx, dy) = (-1, 0)) ∨
            (d = 3 ∧ (dx, dy) = (0, -1)))
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hnx0 : 0 ≤ nx) (hny0 : 0 ≤ ny)
    (hnx : nx = x + dx) (hny : ny = y + dy) :
    DirMatches d x.toNat y.toNat nx.toNat ny.toNat := by
  rcases hdir with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches]; omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches]; omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches]; omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches]; omega

theorem dirMatches_oob_false {side : Nat} {x y dx dy : Int} {idx : Nat}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hdir : (idx = 0 ∧ (dx, dy) = (1, 0)) ∨
            (idx = 1 ∧ (dx, dy) = (0, 1)) ∨
            (idx = 2 ∧ (dx, dy) = (-1, 0)) ∨
            (idx = 3 ∧ (dx, dy) = (0, -1)))
    (hoob : x + dx < 0 ∨ y + dy < 0 ∨ (side : Int) ≤ x + dx ∨ (side : Int) ≤ y + dy)
    {nx' ny' : Nat} (hib : InBounds side nx' ny')
    (hdm : DirMatches idx x.toNat y.toNat nx' ny') : False := by
  obtain ⟨hnx', hny'⟩ := hib
  rcases hdir with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches] at hdm; omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches] at hdm; omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches] at hdm; omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp only [DirMatches] at hdm; omega

/-- Whether cell `(cx, cy)` currently resides in the BFS frontier `queue`. -/
def InQueue (cx cy : Nat) (queue : List BfsNode) : Prop :=
  ∃ qx qy qs, (qx, (qy, qs)) ∈ queue ∧ qx = (cx : Int) ∧ qy = (cy : Int)

theorem inQueue_iff (cx cy : Nat) (queue : List BfsNode) :
    InQueue cx cy queue ↔ ∃ qs : Int, ((cx : Int), ((cy : Int), qs)) ∈ queue := by
  unfold InQueue
  constructor
  · rintro ⟨qx, qy, qs, hmem, rfl, rfl⟩
    exact ⟨qs, hmem⟩
  · rintro ⟨qs, hmem⟩
    exact ⟨(cx : Int), (cy : Int), qs, hmem, rfl, rfl⟩

@[simp]
theorem not_inQueue_nil (cx cy : Nat) : ¬ InQueue cx cy [] := by
  rintro ⟨_, _, _, hmem, _⟩
  cases hmem

/-- Termination measure for the outer BFS loop: each pop decreases `queue.length` by `1`,
    and each neighbor push marks an unvisited `false` cell `true` (`-2 + 1 = -1`). -/
def bfsMeasure (grid : List Bool) (queue : List BfsNode) : Nat :=
  2 * grid.count false + queue.length

theorem bfsMeasure_init_le {side : Nat} {grid : List Bool}
    (hlen : grid.length = side * side) (q : BfsNode) :
    bfsMeasure grid [q] ≤ 2 * (side * side) + 1 := by
  unfold bfsMeasure
  have hcnt : grid.count false ≤ side * side := by
    rw [← hlen]
    exact count_false_le_length grid
  simp only [List.length_singleton]
  omega

/-- Turnkey outer BFS loop invariant on the `side × side` grid over `LLBC` types
    (`grid : List Bool`, `queue : List BfsNode`). -/
structure BfsInv (side : Nat) (obs : Nat → Nat → Bool)
    (grid : List Bool) (queue : List BfsNode) : Prop where
  side_pos : 1 ≤ side
  grid_len : grid.length = side * side
  obs_marked : ∀ x y, InBounds side x y → obs x y = true → grid[y * side + x]! = true
  origin_marked : grid[0]! = true
  queue_valid : ∀ qx qy qs, (qx, (qy, qs)) ∈ queue →
    0 ≤ qx ∧ qx < (side : Int) ∧
    0 ≤ qy ∧ qy < (side : Int) ∧
    0 ≤ qs ∧ qs < ((side * side : Nat) : Int) ∧
    grid[qy.toNat * side + qx.toNat]! = true ∧
    IsShortestDist side obs qx.toNat qy.toNat qs.toNat
  queue_sorted : queue.Pairwise (fun a b => a.2.2 ≤ b.2.2)
  queue_bounded : ∀ h ∈ queue.head?, ∀ e ∈ queue, e.2.2 ≤ h.2.2 + 1
  settled : ∀ cx cy, InBounds side cx cy → obs cx cy = false →
    grid[cy * side + cx]! = true → ¬ InQueue cx cy queue →
    (cx, cy) ≠ (side - 1, side - 1) ∧
    ∀ nx ny, InBounds side nx ny → Adj cx cy nx ny → obs nx ny = false →
      grid[ny * side + nx]! = true

/-- `71×71` specialization of `BfsInv`. -/
abbrev BfsInv71 : (Nat → Nat → Bool) → List Bool → List BfsNode → Prop := BfsInv 71

/-- Turnkey inner 4-direction neighbor-loop invariant (`idx ∈ 0..=4`) after popping
    `(x, (y, steps))` with `(x, y) ≠ (side - 1, side - 1)`. -/
structure BfsInnerInv (side : Nat) (obs : Nat → Nat → Bool)
    (x y steps : Int) (idx : Nat) (grid : List Bool) (queue : List BfsNode) : Prop where
  side_pos : 1 ≤ side
  idx_le : idx ≤ 4
  grid_len : grid.length = side * side
  x_bounds : 0 ≤ x ∧ x < (side : Int)
  y_bounds : 0 ≤ y ∧ y < (side : Int)
  steps_bounds : 0 ≤ steps ∧ steps < ((side * side : Nat) : Int)
  not_target : (x.toNat, y.toNat) ≠ (side - 1, side - 1)
  curr_marked : grid[y.toNat * side + x.toNat]! = true
  curr_shortest : IsShortestDist side obs x.toNat y.toNat steps.toNat
  obs_marked : ∀ cx cy, InBounds side cx cy → obs cx cy = true → grid[cy * side + cx]! = true
  origin_marked : grid[0]! = true
  queue_valid : ∀ qx qy qs, (qx, (qy, qs)) ∈ queue →
    0 ≤ qx ∧ qx < (side : Int) ∧
    0 ≤ qy ∧ qy < (side : Int) ∧
    0 ≤ qs ∧ qs < ((side * side : Nat) : Int) ∧
    grid[qy.toNat * side + qx.toNat]! = true ∧
    IsShortestDist side obs qx.toNat qy.toNat qs.toNat
  queue_sorted : queue.Pairwise (fun a b => a.2.2 ≤ b.2.2)
  queue_range : ∀ e ∈ queue, steps ≤ e.2.2 ∧ e.2.2 ≤ steps + 1
  curr_dirs : ∀ d < idx, ∀ nx ny, InBounds side nx ny →
    DirMatches d x.toNat y.toNat nx ny → obs nx ny = false →
    grid[ny * side + nx]! = true
  other_settled : ∀ cx cy, InBounds side cx cy → obs cx cy = false →
    grid[cy * side + cx]! = true → ¬ InQueue cx cy queue →
    (cx, cy) ≠ (x.toNat, y.toNat) →
    (cx, cy) ≠ (side - 1, side - 1) ∧
    ∀ nx ny, InBounds side nx ny → Adj cx cy nx ny → obs nx ny = false →
      grid[ny * side + nx]! = true

/-- `71×71` specialization of `BfsInnerInv`. -/
abbrev BfsInnerInv71 :
    (Nat → Nat → Bool) → Int → Int → Int → Nat → List Bool → List BfsNode → Prop :=
  BfsInnerInv 71

/-! ### BFS Origin Initialization (`grid.set 0 true` & `queue = [(0, (0, 0))]`) -/

/-- Abstract origin initialization: any `grid` encoding `obs` (except possibly at `(0, 0)`)
    where `obs 0 0 = false` satisfies `BfsInv side obs (grid.set 0 true) [(0, (0, 0))]`. -/
theorem bfsInv_init_obs {side : Nat} {obs : Nat → Nat → Bool} {grid : List Bool}
    (hside : 1 ≤ side)
    (hlen : grid.length = side * side)
    (hcell : ∀ x y, InBounds side x y → ¬ (x = 0 ∧ y = 0) → grid[y * side + x]! = obs x y)
    (h00 : obs 0 0 = false) :
    BfsInv side obs (grid.set 0 true) [(0, (0, 0))] := by
  have h0_lt : 0 < grid.length := by
    rw [hlen]
    simpa using grid_index_lt (inBounds_zero_zero hside)
  refine
    { side_pos := hside
      grid_len := by simp [hlen]
      obs_marked := fun x y hxy hobs => ?_
      origin_marked := getElem!_list_set_self grid 0 true h0_lt
      queue_valid := fun qx qy qs hmem => ?_
      queue_sorted := List.pairwise_singleton _ _
      queue_bounded := fun h hh e he => ?_
      settled := fun cx cy hcib hcobs hcm hnin => ?_ }
  · by_cases h0 : y * side + x = 0
    · rw [h0]
      exact getElem!_list_set_self grid 0 true h0_lt
    · have hxy_lt : y * side + x < grid.length := by rw [hlen]; exact grid_index_lt hxy
      have hne0 : ¬ (x = 0 ∧ y = 0) := fun h => h0 ((grid_index_eq_zero_iff hxy).mpr h)
      rw [getElem!_list_set_ne grid 0 (y * side + x) true hxy_lt (Ne.symm h0),
          hcell x y hxy hne0, hobs]
  · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    have hss_pos : 0 < ((side * side : Nat) : Int) := by
      have h0ss : 0 < side * side := by simpa using grid_index_lt (inBounds_zero_zero hside)
      exact Int.ofNat_lt.mpr h0ss
    refine ⟨by omega, by omega, by omega, by omega, by omega, hss_pos, ?_, ?_⟩
    · simpa using getElem!_list_set_self grid 0 true h0_lt
    · simpa using IsShortestDist.zero_zero hside h00
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
    simp only [List.mem_singleton] at he
    subst hh he
    omega
  · exfalso
    by_cases h0 : cy * side + cx = 0
    · obtain ⟨rfl, rfl⟩ := (grid_index_eq_zero_iff hcib).mp h0
      exact hnin ⟨0, 0, 0, List.mem_singleton.mpr rfl, rfl, rfl⟩
    · have hc_lt : cy * side + cx < grid.length := by rw [hlen]; exact grid_index_lt hcib
      have hne0 : ¬ (cx = 0 ∧ cy = 0) := fun h => h0 ((grid_index_eq_zero_iff hcib).mpr h)
      rw [getElem!_list_set_ne grid 0 (cy * side + cx) true hc_lt (Ne.symm h0),
          hcell cx cy hcib hne0, hcobs] at hcm
      cases hcm

/-- Turnkey BFS initialization from `GridObstacleInv` under `blocked bytes max_bytes 0 0 = false`
    (matching `Aoc2024Day18/Proof.lean:bfs.spec`). -/
theorem bfsInv_init {side max_bytes : Nat} {bytes : List Coord} {grid : List Bool}
    (hside : 1 ≤ side)
    (hobs : GridObstacleInv side bytes max_bytes grid)
    (h00 : blocked bytes max_bytes 0 0 = false) :
    BfsInv side (blocked bytes max_bytes) (grid.set 0 true) [(0, (0, 0))] :=
  bfsInv_init_obs hside hobs.grid_len (fun x y hxy _ => hobs.cell_eq x y hxy) h00

/-- Unconditional BFS initialization from `GridObstacleInv` without assuming `(0, 0)` is unblocked:
    models Rust `bfs`'s `grid[0] = true; queue.push_back((0, 0, 0))` via `unblockOrigin`. -/
theorem bfsInv_init_unblockOrigin {side max_bytes : Nat} {bytes : List Coord} {grid : List Bool}
    (hside : 1 ≤ side)
    (hobs : GridObstacleInv side bytes max_bytes grid) :
    BfsInv side (unblockOrigin (blocked bytes max_bytes)) (grid.set 0 true) [(0, (0, 0))] :=
  bfsInv_init_obs hside hobs.grid_len
    (fun x y hxy hne => by rw [hobs.cell_eq x y hxy, unblockOrigin_of_ne _ hne])
    (unblockOrigin_zero_zero _)

/-! ### Path-Crossing, Two-Level Queue Monotonicity, & Frontier Completeness -/

/-- Path-crossing lemma: any path from `(0, 0)` (marked) to an unmarked cell `(a, b)`
    must cross a marked-to-unmarked edge `(pu, pv) → (u, v)` at some step `j < k`. -/
theorem reachable_crossing {side : Nat} {obs : Nat → Nat → Bool} {grid : List Bool}
    (horig : grid[0]! = true)
    {a b k : Nat} (hr : ReachableIn side obs a b k) (hunmarked : grid[b * side + a]! = false) :
    ∃ pu pv u v j,
      j < k ∧
      ReachableIn side obs pu pv j ∧
      InBounds side pu pv ∧ obs pu pv = false ∧ grid[pv * side + pu]! = true ∧
      Adj pu pv u v ∧ InBounds side u v ∧ obs u v = false ∧ grid[v * side + u]! = false := by
  induction hr with
  | zero =>
    simp [horig] at hunmarked
  | @step pa pb a b j hrp hadj hib hobs_ab ih =>
    cases hp : grid[pb * side + pa]! with
    | false =>
      obtain ⟨pu, pv, u, v, j', hj', hr', hpuib, hpuobs, hpum, hadj', huib, huobs, hum⟩ := ih hp
      exact ⟨pu, pv, u, v, j', by omega, hr', hpuib, hpuobs, hpum, hadj', huib, huobs, hum⟩
    | true =>
      refine ⟨pa, pb, a, b, j, by omega, hrp, hrp.inBounds, hrp.not_obs, hp,
              hadj, hib, ?_, hunmarked⟩
      simpa using hobs_ab

/-- **Two-level BFS queue monotonicity**: when `(x, (y, d))` is at the head of `queue`,
    every entry `q ∈ queue` satisfies `d ≤ q.steps ∧ q.steps ≤ d + 1`. -/
theorem BfsInv.queue_two_level {side : Nat} {obs : Nat → Nat → Bool}
    {grid : List Bool} {x y d : Int} {rest : List BfsNode}
    (hinv : BfsInv side obs grid ((x, (y, d)) :: rest)) :
    ∀ q : BfsNode, q ∈ (x, (y, d)) :: rest → d ≤ q.steps ∧ q.steps ≤ d + 1 := by
  intro q hq
  have hbound : q.steps ≤ d + 1 :=
    hinv.queue_bounded (x, (y, d)) (by simp) q hq
  rcases List.mem_cons.mp hq with rfl | hmem
  · exact ⟨Int.le_refl d, hbound⟩
  · have hlo : d ≤ q.steps := (List.pairwise_cons.mp hinv.queue_sorted).1 q hmem
    exact ⟨hlo, hbound⟩

/-- **Frontier completeness (path-through-frontier)**: under `BfsInv`, every path from `(0, 0)`
    to an unvisited cell `(a, b)` (`grid[b * side + a]! = false`) passes through a frontier node
    `(pu, pv)` currently in `queue` at step `j < k`. -/
theorem BfsInv.frontier_crossing_of_unmarked {side : Nat} {obs : Nat → Nat → Bool}
    {grid : List Bool} {queue : List BfsNode}
    (hinv : BfsInv side obs grid queue)
    {a b k : Nat} (hr : ReachableIn side obs a b k)
    (hunmarked : grid[b * side + a]! = false) :
    ∃ pu pv j, j < k ∧ ReachableIn side obs pu pv j ∧ InQueue pu pv queue := by
  obtain ⟨pu, pv, u, v, j, hj, hrp, hpuib, hpuobs, hpum, hadj, huib, huobs, hum⟩ :=
    reachable_crossing hinv.origin_marked hr hunmarked
  by_cases hin : InQueue pu pv queue
  · exact ⟨pu, pv, j, hj, hrp, hin⟩
  · have hmark := (hinv.settled pu pv hpuib hpuobs hpum hin).2 u v huib hadj huobs
    rw [hmark] at hum
    cases hum

/-- **Distance completeness**: when `(hx, (hy, d))` is at the head of `queue`, every reachable
    cell `(cx, cy)` at distance `k ≤ d.toNat` is already marked visited in `grid`. -/
theorem BfsInv.marked_of_reachable_le_head {side : Nat} {obs : Nat → Nat → Bool}
    {grid : List Bool} {hx hy d : Int} {rest : List BfsNode}
    (hinv : BfsInv side obs grid ((hx, (hy, d)) :: rest))
    {cx cy k : Nat} (hr : ReachableIn side obs cx cy k) (hk : k ≤ d.toNat) :
    grid[cy * side + cx]! = true := by
  cases hm : grid[cy * side + cx]! with
  | true => rfl
  | false =>
    obtain ⟨pu, pv, j, hj, hrp, ⟨qx, qy, qs, hmem, hqx, hqy⟩⟩ :=
      hinv.frontier_crossing_of_unmarked hr hm
    have hqv := hinv.queue_valid qx qy qs hmem
    have htwo := hinv.queue_two_level (qx, (qy, qs)) hmem
    have hd0 : 0 ≤ d := (hinv.queue_valid hx hy d (List.mem_cons_self ..)).2.2.2.2.1
    have hqs0 : 0 ≤ qs := hqv.2.2.2.2.1
    have hq_nat : qx.toNat = pu ∧ qy.toNat = pv := by omega
    have hsd : IsShortestDist side obs pu pv qs.toNat := by
      rw [← hq_nat.1, ← hq_nat.2]
      exact hqv.2.2.2.2.2.2.2
    have hqs_le_j : qs.toNat ≤ j := hsd.le_of_reachable hrp
    have hd_le_qs : d.toNat ≤ qs.toNat := by
      have : d ≤ qs := htwo.1
      omega
    omega

/-! ### Outer ↔ Inner Transitions & 4-Direction Neighbor Step Lemmas -/

private theorem pairwise_append_singleton {α : Type} {R : α → α → Prop} {l : List α} {x : α}
    (hp : l.Pairwise R) (hall : ∀ y ∈ l, R y x) : (l ++ [x]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hp, List.pairwise_singleton _ _, fun y hy z hz => by
    simp only [List.mem_singleton] at hz
    subst hz
    exact hall y hy⟩

/-- Popping head `(x, (y, steps))` with `(x.toNat, y.toNat) ≠ (side - 1, side - 1)` establishes
    `BfsInnerInv` at `idx = 0` on the remaining queue `rest`. -/
theorem bfsInnerInv_of_bfsInv {side : Nat} {obs : Nat → Nat → Bool} {grid : List Bool}
    {x y steps : Int} {rest : List BfsNode}
    (hinv : BfsInv side obs grid ((x, (y, steps)) :: rest))
    (hnt : (x.toNat, y.toNat) ≠ (side - 1, side - 1)) :
    BfsInnerInv side obs x y steps 0 grid rest := by
  have hhead := hinv.queue_valid x y steps (List.mem_cons_self ..)
  obtain ⟨hpair_head, hsorted⟩ := List.pairwise_cons.mp hinv.queue_sorted
  refine
    { side_pos := hinv.side_pos
      idx_le := Nat.zero_le 4
      grid_len := hinv.grid_len
      x_bounds := ⟨hhead.1, hhead.2.1⟩
      y_bounds := ⟨hhead.2.2.1, hhead.2.2.2.1⟩
      steps_bounds := ⟨hhead.2.2.2.2.1, hhead.2.2.2.2.2.1⟩
      not_target := hnt
      curr_marked := hhead.2.2.2.2.2.2.1
      curr_shortest := hhead.2.2.2.2.2.2.2
      obs_marked := hinv.obs_marked
      origin_marked := hinv.origin_marked
      queue_valid := fun qx qy qs hmem =>
        hinv.queue_valid qx qy qs (List.mem_cons_of_mem _ hmem)
      queue_sorted := hsorted
      queue_range := fun e he =>
        ⟨hpair_head e he,
         hinv.queue_bounded (x, (y, steps)) (by simp) e (List.mem_cons_of_mem _ he)⟩
      curr_dirs := fun _ hd => by omega
      other_settled := fun cx cy hcib hcobs hcm hnin hne => ?_ }
  apply hinv.settled cx cy hcib hcobs hcm
  rintro ⟨qx, qy, qs, hmem, hqx, hqy⟩
  rcases List.mem_cons.mp hmem with heq | hmem
  · obtain ⟨hqx_eq, h2⟩ := Prod.mk.inj heq
    obtain ⟨hqy_eq, _⟩ := Prod.mk.inj h2
    apply hne
    have hcx_eq : cx = x.toNat := by omega
    have hcy_eq : cy = y.toNat := by omega
    exact Prod.ext hcx_eq hcy_eq
  · exact hnin ⟨qx, qy, qs, hmem, hqx, hqy⟩

/-- `Int`-comparison variant of `bfsInnerInv_of_bfsInv` matching Rust's
    `!(x == side - 1 && y == side - 1)`. -/
theorem bfsInnerInv_of_bfsInv_int {side : Nat} {obs : Nat → Nat → Bool} {grid : List Bool}
    {x y steps : Int} {rest : List BfsNode}
    (hinv : BfsInv side obs grid ((x, (y, steps)) :: rest))
    (hnt : ¬ (x = (side : Int) - 1 ∧ y = (side : Int) - 1)) :
    BfsInnerInv side obs x y steps 0 grid rest := by
  have hhead := hinv.queue_valid x y steps (List.mem_cons_self ..)
  have hs := hinv.side_pos
  apply bfsInnerInv_of_bfsInv hinv
  intro heq
  obtain ⟨hx_nat, hy_nat⟩ := Prod.mk.inj heq
  apply hnt
  omega

/-- Key BFS optimality lemma: any unvisited neighbor `(nx, ny)` discovered from `(x, y)` at
    distance `steps` has exact shortest-path distance `steps.toNat + 1`. -/
theorem shortest_dist_push_neighbor {side : Nat} {obs : Nat → Nat → Bool}
    {x y steps : Int} {idx : Nat} {grid : List Bool} {queue : List BfsNode}
    (hinv : BfsInnerInv side obs x y steps idx grid queue)
    (hlt : idx < 4)
    {nx ny : Int}
    (_hnx0 : 0 ≤ nx) (hnx1 : nx < (side : Int))
    (_hny0 : 0 ≤ ny) (hny1 : ny < (side : Int))
    (hdm : DirMatches idx x.toNat y.toNat nx.toNat ny.toNat)
    (hcell : grid[ny.toNat * side + nx.toNat]! = false) :
    IsShortestDist side obs nx.toNat ny.toNat (steps.toNat + 1) := by
  have hib : InBounds side nx.toNat ny.toNat := ⟨by omega, by omega⟩
  have hobs_false : obs nx.toNat ny.toNat = false := by
    cases h : obs nx.toNat ny.toNat with
    | false => rfl
    | true =>
      have := hinv.obs_marked nx.toNat ny.toNat hib h
      rw [this] at hcell
      cases hcell
  have hadj : Adj x.toNat y.toNat nx.toNat ny.toNat :=
    adj_iff_exists_dir.mpr ⟨idx, hlt, hdm⟩
  have hr : ReachableIn side obs nx.toNat ny.toNat (steps.toNat + 1) :=
    ReachableIn.step hinv.curr_shortest.1 hadj hib (by simp [hobs_false])
  rw [isShortestDist_iff_not_lt]
  refine ⟨hr, fun k hk hrk => ?_⟩
  obtain ⟨pu, pv, u, v, j, hj, hrp, hpuib, hpuobs, hpum, hadj', huib, huobs, hum⟩ :=
    reachable_crossing hinv.origin_marked hrk hcell
  by_cases hpu_in : InQueue pu pv queue
  · obtain ⟨qx, qy, qs, hmem, hqx, hqy⟩ := hpu_in
    have hqv := hinv.queue_valid qx qy qs hmem
    have hqr := hinv.queue_range (qx, (qy, qs)) hmem
    have hq_eq : qx.toNat = pu ∧ qy.toNat = pv := by omega
    have hsd : IsShortestDist side obs pu pv qs.toNat := by
      rw [← hq_eq.1, ← hq_eq.2]
      exact hqv.2.2.2.2.2.2.2
    have hle := hsd.le_of_reachable hrp
    have hsteps0 := hinv.steps_bounds.1
    have hqs0 := hqv.2.2.2.2.1
    have : steps ≤ qs := hqr.1
    omega
  · by_cases hpu_eq : (pu, pv) = (x.toNat, y.toNat)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpu_eq
      exact hinv.curr_shortest.not_reachable_lt (by omega) hrp
    · have hmark := (hinv.other_settled pu pv hpuib hpuobs hpum hpu_in hpu_eq).2
        u v huib hadj' huobs
      rw [hmark] at hum
      cases hum

/-- Skipping direction `idx` (when out-of-bounds or already marked) advances `BfsInnerInv`
    from `idx` to `idx + 1`. -/
theorem bfsInnerInv_skip_dir {side : Nat} {obs : Nat → Nat → Bool}
    {x y steps : Int} {idx : Nat} {grid : List Bool} {queue : List BfsNode}
    (hinv : BfsInnerInv side obs x y steps idx grid queue)
    (hlt : idx < 4)
    (hno : ∀ nx' ny', InBounds side nx' ny' →
      DirMatches idx x.toNat y.toNat nx' ny' →
      obs nx' ny' = false →
      grid[ny' * side + nx']! = true) :
    BfsInnerInv side obs x y steps (idx + 1) grid queue :=
  { side_pos := hinv.side_pos
    idx_le := by omega
    grid_len := hinv.grid_len
    x_bounds := hinv.x_bounds
    y_bounds := hinv.y_bounds
    steps_bounds := hinv.steps_bounds
    not_target := hinv.not_target
    curr_marked := hinv.curr_marked
    curr_shortest := hinv.curr_shortest
    obs_marked := hinv.obs_marked
    origin_marked := hinv.origin_marked
    queue_valid := hinv.queue_valid
    queue_sorted := hinv.queue_sorted
    queue_range := hinv.queue_range
    curr_dirs := fun d hd nx' ny' hnib hdm hnobs => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hd_lt | rfl
      · exact hinv.curr_dirs d hd_lt nx' ny' hnib hdm hnobs
      · exact hno nx' ny' hnib hdm hnobs
    other_settled := hinv.other_settled }

private theorem bfsDirs_eq_cases {idx : Nat} {dx dy : Int}
    (hlt : idx < 4) (hdir : bfsDirs[idx]! = (dx, dy)) :
    (idx = 0 ∧ (dx, dy) = (1, 0)) ∨ (idx = 1 ∧ (dx, dy) = (0, 1)) ∨
    (idx = 2 ∧ (dx, dy) = (-1, 0)) ∨ (idx = 3 ∧ (dx, dy) = (0, -1)) := by
  have hg := bfsDirs_getElem idx hlt; rwa [hdir] at hg

/-- Turnkey inner-loop step when neighbor `(x + dx, y + dy)` for `bfsDirs[idx]! = (dx, dy)`
    lies outside `[0, side) × [0, side)`. -/
theorem bfsInnerInv_step_oob {side : Nat} {obs : Nat → Nat → Bool}
    {x y steps dx dy : Int} {idx : Nat} {grid : List Bool} {queue : List BfsNode}
    (hinv : BfsInnerInv side obs x y steps idx grid queue)
    (hlt : idx < 4) (hdir : bfsDirs[idx]! = (dx, dy))
    (hoob : x + dx < 0 ∨ y + dy < 0 ∨ (side : Int) ≤ x + dx ∨ (side : Int) ≤ y + dy) :
    BfsInnerInv side obs x y steps (idx + 1) grid queue :=
  bfsInnerInv_skip_dir hinv hlt fun _ _ hnib hdm _ =>
    False.elim (dirMatches_oob_false hinv.x_bounds.1 hinv.y_bounds.1
      (bfsDirs_eq_cases hlt hdir) hoob hnib hdm)

/-- Turnkey inner-loop step when neighbor `(nx, ny) = (x + dx, y + dy)` is in bounds
    and already marked visited (`grid[ny.toNat * side + nx.toNat]! = true`). -/
theorem bfsInnerInv_step_visited {side : Nat} {obs : Nat → Nat → Bool}
    {x y steps dx dy : Int} {idx : Nat} {grid : List Bool} {queue : List BfsNode}
    (hinv : BfsInnerInv side obs x y steps idx grid queue)
    (hlt : idx < 4) (hdir : bfsDirs[idx]! = (dx, dy))
    (hnx0 : 0 ≤ x + dx) (_hnx1 : x + dx < (side : Int))
    (hny0 : 0 ≤ y + dy) (_hny1 : y + dy < (side : Int))
    (hvis : grid[(y + dy).toNat * side + (x + dx).toNat]! = true) :
    BfsInnerInv side obs x y steps (idx + 1) grid queue := by
  have hdm := dirMatches_of_step (bfsDirs_eq_cases hlt hdir)
    hinv.x_bounds.1 hinv.y_bounds.1 hnx0 hny0 rfl rfl
  refine bfsInnerInv_skip_dir hinv hlt fun nx' ny' _ hdm' _ => ?_
  obtain ⟨rfl, rfl⟩ := dirMatches_inj hlt hdm hdm'
  exact hvis

/-- Turnkey inner-loop step when neighbor `(nx, ny) = (x + dx, y + dy)` is in bounds
    and unvisited (`grid[si]! = false`): marks `grid.set si true`, pushes `(nx, (ny, steps + 1))`,
    proves `IsShortestDist` for `(nx, ny)` at `steps.toNat + 1`, advances `BfsInnerInv` to
    `idx + 1`, and strictly decreases `bfsMeasure`. -/
theorem bfsInnerInv_step_push {side : Nat} {obs : Nat → Nat → Bool}
    {x y steps dx dy : Int} {idx : Nat} {grid : List Bool} {queue : List BfsNode}
    (hinv : BfsInnerInv side obs x y steps idx grid queue)
    (hlt : idx < 4) (hdir : bfsDirs[idx]! = (dx, dy))
    (hnx0 : 0 ≤ x + dx) (hnx1 : x + dx < (side : Int))
    (hny0 : 0 ≤ y + dy) (hny1 : y + dy < (side : Int))
    (hunvis : grid[(y + dy).toNat * side + (x + dx).toNat]! = false) :
    let nx := x + dx
    let ny := y + dy
    let si := ny.toNat * side + nx.toNat
    IsShortestDist side obs nx.toNat ny.toNat (steps.toNat + 1) ∧
    steps + 1 < ((side * side : Nat) : Int) ∧
    BfsInnerInv side obs x y steps (idx + 1)
      (grid.set si true) (queue ++ [(nx, (ny, steps + 1))]) ∧
    bfsMeasure (grid.set si true) (queue ++ [(nx, (ny, steps + 1))]) <
      bfsMeasure grid queue := by
  dsimp only
  let nx := x + dx
  let ny := y + dy
  let si := ny.toNat * side + nx.toNat
  have hdm := dirMatches_of_step (bfsDirs_eq_cases hlt hdir)
    hinv.x_bounds.1 hinv.y_bounds.1 hnx0 hny0 rfl rfl
  have hsd := shortest_dist_push_neighbor hinv hlt hnx0 hnx1 hny0 hny1 hdm hunvis
  have hsteps1_nat_lt : steps.toNat + 1 < side * side := hsd.lt_grid_size
  have hsteps0 : 0 ≤ steps := hinv.steps_bounds.1
  have hsteps1_lt : steps + 1 < ((side * side : Nat) : Int) := by omega
  have hsteps1_toNat : (steps + 1).toNat = steps.toNat + 1 := by omega
  have hib_n : InBounds side nx.toNat ny.toNat := ⟨by omega, by omega⟩
  have hsi_lt : si < grid.length := by rw [hinv.grid_len]; exact grid_index_lt hib_n
  obtain ⟨hcnt_eq, hcnt_pos⟩ := count_false_set_true hsi_lt hunvis
  have hmeas_lt :
      bfsMeasure (grid.set si true) (queue ++ [(nx, (ny, steps + 1))]) <
        bfsMeasure grid queue := by
    unfold bfsMeasure; simp only [List.length_append, List.length_singleton]; omega
  refine ⟨hsd, hsteps1_lt, ?_, hmeas_lt⟩
  refine
    { side_pos := hinv.side_pos
      idx_le := by omega
      grid_len := by simp [hinv.grid_len]
      x_bounds := hinv.x_bounds
      y_bounds := hinv.y_bounds
      steps_bounds := hinv.steps_bounds
      not_target := hinv.not_target
      curr_marked := by
        have hcur_ib : InBounds side x.toNat y.toNat :=
          ⟨by have := hinv.x_bounds; omega, by have := hinv.y_bounds; omega⟩
        exact getElem!_set_true_preserve hsi_lt
          (by rw [hinv.grid_len]; exact grid_index_lt hcur_ib) hinv.curr_marked
      curr_shortest := hinv.curr_shortest
      obs_marked := fun cx cy hcib hcobs =>
        getElem!_set_true_preserve hsi_lt
          (by rw [hinv.grid_len]; exact grid_index_lt hcib) (hinv.obs_marked cx cy hcib hcobs)
      origin_marked :=
        getElem!_set_true_preserve hsi_lt
          (by rw [hinv.grid_len]; simpa using grid_index_lt (inBounds_zero_zero hinv.side_pos))
          hinv.origin_marked
      queue_valid := fun qx qy qs hmem => by
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | heq
        · have hqv := hinv.queue_valid qx qy qs hmem
          have hq_ib : InBounds side qx.toNat qy.toNat :=
            ⟨by have := hqv.1; have := hqv.2.1; omega,
             by have := hqv.2.2.1; have := hqv.2.2.2.1; omega⟩
          exact ⟨hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2.1,
                 hqv.2.2.2.2.1, hqv.2.2.2.2.2.1,
                 getElem!_set_true_preserve hsi_lt
                   (by rw [hinv.grid_len]; exact grid_index_lt hq_ib) hqv.2.2.2.2.2.2.1,
                 hqv.2.2.2.2.2.2.2⟩
        · obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact ⟨hnx0, hnx1, hny0, hny1, by omega, hsteps1_lt,
                 getElem!_list_set_self grid si true hsi_lt, by rwa [hsteps1_toNat]⟩
      queue_sorted :=
        pairwise_append_singleton hinv.queue_sorted fun e he => (hinv.queue_range e he).2
      queue_range := fun e he => by
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hinv.queue_range e he
        · dsimp only; exact ⟨by omega, Int.le_refl (steps + 1)⟩
      curr_dirs := fun d hd nx' ny' hnib' hdm' hnobs' => by
        have hn'_lt : ny' * side + nx' < grid.length := by
          rw [hinv.grid_len]; exact grid_index_lt hnib'
        by_cases hce : ny' * side + nx' = si
        · rw [hce, getElem!_list_set_self grid si true hsi_lt]
        · rw [getElem!_list_set_ne grid si _ true hn'_lt (Ne.symm hce)]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hd_lt | rfl
          · exact hinv.curr_dirs d hd_lt nx' ny' hnib' hdm' hnobs'
          · obtain ⟨rfl, rfl⟩ := dirMatches_inj hlt hdm' hdm
            exact False.elim (hce rfl)
      other_settled := fun cx cy hcib hcobs hcm hnin hne => by
        have hc_lt : cy * side + cx < grid.length := by
          rw [hinv.grid_len]; exact grid_index_lt hcib
        have hne_nx : (cx, cy) ≠ (nx.toNat, ny.toNat) := by
          intro heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact hnin ⟨nx, ny, steps + 1,
            List.mem_append_right queue (List.mem_singleton.mpr rfl),
            (Int.toNat_of_nonneg hnx0).symm, (Int.toNat_of_nonneg hny0).symm⟩
        have hce_ne : cy * side + cx ≠ si := fun hce =>
          let ⟨hx_eq, hy_eq⟩ := grid_index_inj hcib hib_n hce
          hne_nx (Prod.ext hx_eq hy_eq)
        have hcm_old : grid[cy * side + cx]! = true := by
          rwa [getElem!_list_set_ne grid si _ true hc_lt (Ne.symm hce_ne)] at hcm
        have hnin_old : ¬ InQueue cx cy queue := fun ⟨qx, qy, qs, hmem, hqx, hqy⟩ =>
          hnin ⟨qx, qy, qs, List.mem_append_left _ hmem, hqx, hqy⟩
        have hs_old := hinv.other_settled cx cy hcib hcobs hcm_old hnin_old hne
        exact ⟨hs_old.1, fun nx' ny' hnib' hadj' hnobs' =>
          getElem!_set_true_preserve hsi_lt
            (by rw [hinv.grid_len]; exact grid_index_lt hnib')
            (hs_old.2 nx' ny' hnib' hadj' hnobs')⟩ }

/-- Finishing all 4 directions (`idx = 4`) re-establishes the outer invariant `BfsInv`. -/
theorem bfsInv_of_bfsInnerInv {side : Nat} {obs : Nat → Nat → Bool}
    {x y steps : Int} {grid : List Bool} {queue : List BfsNode}
    (hinner : BfsInnerInv side obs x y steps 4 grid queue) :
    BfsInv side obs grid queue :=
  { side_pos := hinner.side_pos
    grid_len := hinner.grid_len
    obs_marked := hinner.obs_marked
    origin_marked := hinner.origin_marked
    queue_valid := hinner.queue_valid
    queue_sorted := hinner.queue_sorted
    queue_bounded := fun h hh e he => by
      have hr1 := hinner.queue_range h (List.mem_of_head? hh)
      have hr2 := hinner.queue_range e he
      omega
    settled := fun cx cy hcib hcobs hcm hnin => by
      by_cases heq : (cx, cy) = (x.toNat, y.toNat)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨hinner.not_target, fun nx ny hnib hadj hnobs => ?_⟩
        obtain ⟨d, hd, hdm⟩ := adj_iff_exists_dir.mp hadj
        exact hinner.curr_dirs d hd nx ny hnib hdm hnobs
      · exact hinner.other_settled cx cy hcib hcobs hcm hnin heq }

/-! ### Outer-Loop Exit Lemmas (Found Target `(side - 1, side - 1)` vs Empty Queue `[]`) -/

/-- **Target reached**: when `queue` pops `(x, (y, steps))` with
    `x = (side : Int) - 1 ∧ y = (side : Int) - 1`, `steps.toNat` is the exact shortest-path
    distance to `(side - 1, side - 1)` (with `0 ≤ steps < side * side`). -/
theorem isShortestDist_of_bfsInv_head {side : Nat} {obs : Nat → Nat → Bool}
    {grid : List Bool} {x y steps : Int} {rest : List BfsNode}
    (hinv : BfsInv side obs grid ((x, (y, steps)) :: rest))
    (hx : x = (side : Int) - 1) (hy : y = (side : Int) - 1) :
    0 ≤ steps ∧ steps < ((side * side : Nat) : Int) ∧
      IsShortestDist side obs (side - 1) (side - 1) steps.toNat := by
  have hhead := hinv.queue_valid x y steps (List.mem_cons_self ..)
  have hs := hinv.side_pos
  have hx_nat : x.toNat = side - 1 := by omega
  have hy_nat : y.toNat = side - 1 := by omega
  refine ⟨hhead.2.2.2.2.1, hhead.2.2.2.2.2.1, ?_⟩
  simpa [hx_nat, hy_nat] using hhead.2.2.2.2.2.2.2

/-- Boolean `==` variant of `isShortestDist_of_bfsInv_head` matching Rust's
    `if x == side - 1 && y == side - 1 { return Some(steps); }`. -/
theorem isShortestDist_of_bfsInv_head_beq {side : Nat} {obs : Nat → Nat → Bool}
    {grid : List Bool} {x y steps : Int} {rest : List BfsNode}
    (hinv : BfsInv side obs grid ((x, (y, steps)) :: rest))
    (hbeq : (x == (side : Int) - 1 && y == (side : Int) - 1) = true) :
    0 ≤ steps ∧ steps < ((side * side : Nat) : Int) ∧
      IsShortestDist side obs (side - 1) (side - 1) steps.toNat := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
  exact isShortestDist_of_bfsInv_head hinv hbeq.1 hbeq.2

/-- **Queue exhausted**: when `queue` becomes `[]` while maintaining `BfsInv`,
    `(side - 1, side - 1)` is unreachable from `(0, 0)`. -/
theorem unreachable_of_bfsInv_nil {side : Nat} {obs : Nat → Nat → Bool} {grid : List Bool}
    (hinv : BfsInv side obs grid []) :
    Unreachable side obs (side - 1) (side - 1) := by
  intro d hr
  have hs := hinv.side_pos
  have hunmarked : grid[(side - 1) * side + (side - 1)]! = false := by
    cases hm : grid[(side - 1) * side + (side - 1)]! with
    | false => rfl
    | true =>
      have hset := hinv.settled (side - 1) (side - 1)
        (inBounds_target hs) hr.not_obs hm (not_inQueue_nil _ _)
      exact False.elim (hset.1 rfl)
  obtain ⟨pu, pv, _, _, _, hin⟩ := hinv.frontier_crossing_of_unmarked hr hunmarked
  exact not_inQueue_nil pu pv hin

/-! ## Section 4: `first_blocking` Binary-Search Invariant & Cutoff Theorems -/

/-- Turnkey loop invariant for `first_blocking(bytes, min_init)` over `[lo, hi] ⊆ [min_init, bytes.length]`. -/
structure BinSearchInv (side : Nat) (bytes : List Coord) (min_init lo hi : Nat) : Prop where
  min_le_lo : min_init ≤ lo
  lo_le_hi : lo ≤ hi
  hi_le_len : hi ≤ bytes.length
  lo_reachable : min_init < lo →
    ∃ d, ReachableIn side (blocked bytes (lo - 1)) (side - 1) (side - 1) d
  hi_unreachable : Unreachable side (blocked bytes hi) (side - 1) (side - 1)

/-- `71×71` specialization of `BinSearchInv`. -/
abbrev BinSearchInv71 : List Coord → Nat → Nat → Nat → Prop := BinSearchInv 71

/-- Binary-search initialization at `lo = min_init` and `hi = bytes.length`. -/
theorem binSearchInv_init {side : Nat} {bytes : List Coord} {min_init : Nat}
    (hmin : min_init ≤ bytes.length)
    (hunreach : Unreachable side (blocked bytes bytes.length) (side - 1) (side - 1)) :
    BinSearchInv side bytes min_init min_init bytes.length :=
  { min_le_lo := Nat.le_refl min_init
    lo_le_hi := hmin
    hi_le_len := Nat.le_refl bytes.length
    lo_reachable := fun hlt => by omega
    hi_unreachable := hunreach }

/-- Midpoint bounds for `mid = (lo + hi) / 2` when `lo < hi`. -/
theorem binSearch_mid_bounds {lo hi : Nat} (hlt : lo < hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi :=
  ⟨by omega, by omega⟩

/-- Binary-search step when `bfs` at `mid = (lo + hi) / 2` succeeds (`.inr steps` / `ReachableIn`):
    updates `lo' = mid + 1` and strictly shrinks `hi - lo`. -/
theorem binSearchInv_step_some {side : Nat} {bytes : List Coord} {min_init lo hi d : Nat}
    (hinv : BinSearchInv side bytes min_init lo hi)
    (hlt : lo < hi)
    (hreach : ReachableIn side (blocked bytes ((lo + hi) / 2)) (side - 1) (side - 1) d) :
    let mid := (lo + hi) / 2
    BinSearchInv side bytes min_init (mid + 1) hi ∧ hi - (mid + 1) < hi - lo := by
  dsimp only
  have hmid := binSearch_mid_bounds hlt
  have hmin := hinv.min_le_lo
  refine ⟨?_, by omega⟩
  refine
    { min_le_lo := by omega
      lo_le_hi := by omega
      hi_le_len := hinv.hi_le_len
      lo_reachable := fun _ => ⟨d, by simpa using hreach⟩
      hi_unreachable := hinv.hi_unreachable }

/-- Specialization of `binSearchInv_step_some` directly from `IsShortestDist`. -/
theorem binSearchInv_step_shortest {side : Nat} {bytes : List Coord} {min_init lo hi d : Nat}
    (hinv : BinSearchInv side bytes min_init lo hi)
    (hlt : lo < hi)
    (hsd : IsShortestDist side (blocked bytes ((lo + hi) / 2)) (side - 1) (side - 1) d) :
    let mid := (lo + hi) / 2
    BinSearchInv side bytes min_init (mid + 1) hi ∧ hi - (mid + 1) < hi - lo :=
  binSearchInv_step_some hinv hlt hsd.1

/-- Binary-search step when `bfs` at `mid = (lo + hi) / 2` returns `.inl ()` (`Unreachable`):
    updates `hi' = mid` and strictly shrinks `hi - lo`. -/
theorem binSearchInv_step_none {side : Nat} {bytes : List Coord} {min_init lo hi : Nat}
    (hinv : BinSearchInv side bytes min_init lo hi)
    (hlt : lo < hi)
    (hunreach : Unreachable side (blocked bytes ((lo + hi) / 2)) (side - 1) (side - 1)) :
    let mid := (lo + hi) / 2
    BinSearchInv side bytes min_init lo mid ∧ mid - lo < hi - lo := by
  dsimp only
  have hmid := binSearch_mid_bounds hlt
  have hhi := hinv.hi_le_len
  refine ⟨?_, by omega⟩
  exact
    { min_le_lo := hinv.min_le_lo
      lo_le_hi := hmid.1
      hi_le_len := by omega
      lo_reachable := hinv.lo_reachable
      hi_unreachable := hunreach }

/-- Binary-search exit lemma at `lo = hi`: `hi` lies in `[min_init, bytes.length]`, blocks all
    paths to `(side - 1, side - 1)`, and if `min_init < hi` then `hi - 1` still admits a path. -/
theorem binSearchInv_exit {side : Nat} {bytes : List Coord} {min_init lo hi : Nat}
    (hinv : BinSearchInv side bytes min_init lo hi) (heq : lo = hi) :
    min_init ≤ hi ∧ hi ≤ bytes.length ∧
    Unreachable side (blocked bytes hi) (side - 1) (side - 1) ∧
    (min_init < hi →
      ∃ d, ReachableIn side (blocked bytes (hi - 1)) (side - 1) (side - 1) d) := by
  subst heq
  exact ⟨hinv.min_le_lo, hinv.hi_le_len, hinv.hi_unreachable, hinv.lo_reachable⟩

/-- Strengthened global cutoff theorem at `lo = hi`: when `min_init = 0` or `min_init - 1` is
    already known reachable (e.g. `min_init = 1025` after Part 1 succeeded at `1024`), `hi` is the
    exact global first-blocking threshold (`1 ≤ hi`, every `k < hi` is reachable, and every
    `k ≥ hi` is unreachable). -/
theorem binSearchInv_exit_full_cutoff {side : Nat} {bytes : List Coord} {min_init lo hi : Nat}
    (hside : 1 ≤ side)
    (hinv : BinSearchInv side bytes min_init lo hi) (heq : lo = hi)
    (hinit_reach : min_init = 0 ∨
      ∃ d, ReachableIn side (blocked bytes (min_init - 1)) (side - 1) (side - 1) d) :
    1 ≤ hi ∧ min_init ≤ hi ∧ hi ≤ bytes.length ∧
    Unreachable side (blocked bytes hi) (side - 1) (side - 1) ∧
    (∃ d, ReachableIn side (blocked bytes (hi - 1)) (side - 1) (side - 1) d) ∧
    (∀ k < hi, ∃ d, ReachableIn side (blocked bytes k) (side - 1) (side - 1) d) ∧
    (∀ k, hi ≤ k → Unreachable side (blocked bytes k) (side - 1) (side - 1)) := by
  obtain ⟨hmin_hi, hhi_len, hhi_unr, hgt_reach⟩ := binSearchInv_exit hinv heq
  have hhi_pos : 1 ≤ hi := by
    by_cases h0 : hi = 0
    · subst h0
      exact False.elim (hhi_unr _ (reachableIn_blocked_zero bytes hside))
    · omega
  have hprev_reach : ∃ d, ReachableIn side (blocked bytes (hi - 1)) (side - 1) (side - 1) d := by
    by_cases hlt : min_init < hi
    · exact hgt_reach hlt
    · have hmeq : min_init = hi := by omega
      subst hmeq
      rcases hinit_reach with h0 | hr
      · omega
      · exact hr
  refine ⟨hhi_pos, hmin_hi, hhi_len, hhi_unr, hprev_reach, ?_, ?_⟩
  · intro k hk
    obtain ⟨d, hd⟩ := hprev_reach
    exact ⟨d, hd.mono_blocked (by omega)⟩
  · intro k hk
    exact hhi_unr.mono_blocked hk

/-- Uniqueness of the first-blocking byte threshold. -/
theorem first_blocking_cutoff_unique {side : Nat} {bytes : List Coord} {k₁ k₂ : Nat}
    (hu₁ : Unreachable side (blocked bytes k₁) (side - 1) (side - 1))
    (hr₁ : ∀ k < k₁, ∃ d, ReachableIn side (blocked bytes k) (side - 1) (side - 1) d)
    (hu₂ : Unreachable side (blocked bytes k₂) (side - 1) (side - 1))
    (hr₂ : ∀ k < k₂, ∃ d, ReachableIn side (blocked bytes k) (side - 1) (side - 1) d) :
    k₁ = k₂ := by
  by_cases hlt : k₁ < k₂
  · obtain ⟨d, hd⟩ := hr₂ k₁ hlt
    exact False.elim (hu₁ d hd)
  · by_cases hgt : k₂ < k₁
    · obtain ⟨d, hd⟩ := hr₁ k₂ hgt
      exact False.elim (hu₂ d hd)
    · omega

/-- `Int`-indexed midpoint arithmetic bridge for `LLBC` `div2(lo + hi)`. -/
theorem int_div2_bounds_toNat {lo hi : Int} (hlo : 0 ≤ lo) (hlt : lo < hi) :
    0 ≤ (lo + hi) / 2 ∧
    lo ≤ (lo + hi) / 2 ∧
    (lo + hi) / 2 < hi ∧
    ((lo + hi) / 2).toNat = (lo.toNat + hi.toNat) / 2 :=
  ⟨by omega, by omega, by omega, by omega⟩

/-! ## Section 5: Executable Pure Reference `bfsSpec` & `firstBlockingSpec` + Soundness -/

/-- Pure single-direction neighbor exploration step for `(dx, dy)` from `(x, y)` at `steps`. -/
def bfsDirStep (side : Nat) (x y steps dx dy : Int)
    (grid : List Bool) (queue : List BfsNode) : List Bool × List BfsNode :=
  let nx := x + dx
  let ny := y + dy
  if 0 ≤ nx ∧ 0 ≤ ny ∧ nx < (side : Int) ∧ ny < (side : Int) then
    let si := ny.toNat * side + nx.toNat
    if grid[si]! then
      (grid, queue)
    else
      (grid.set si true, queue ++ [(nx, (ny, steps + 1))])
  else
    (grid, queue)

theorem bfsDirStep_sound {side : Nat} {obs : Nat → Nat → Bool}
    {x y steps dx dy : Int} {idx : Nat} {grid : List Bool} {queue : List BfsNode}
    (hinv : BfsInnerInv side obs x y steps idx grid queue)
    (hlt : idx < 4) (hdir : bfsDirs[idx]! = (dx, dy)) :
    let res := bfsDirStep side x y steps dx dy grid queue
    BfsInnerInv side obs x y steps (idx + 1) res.1 res.2 ∧
      bfsMeasure res.1 res.2 ≤ bfsMeasure grid queue := by
  dsimp only [bfsDirStep]
  split
  · rename_i hinb
    obtain ⟨hnx0, hny0, hnx1, hny1⟩ := hinb
    cases hcell : grid[(y + dy).toNat * side + (x + dx).toNat]! with
    | true =>
      simp only [↓reduceIte]
      exact ⟨bfsInnerInv_step_visited hinv hlt hdir hnx0 hnx1 hny0 hny1 hcell, Nat.le_refl _⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, _, hinv', hmeas'⟩ :=
        bfsInnerInv_step_push hinv hlt hdir hnx0 hnx1 hny0 hny1 hcell
      exact ⟨hinv', Nat.le_of_lt hmeas'⟩
  · rename_i hoob_not
    have hoob : x + dx < 0 ∨ y + dy < 0 ∨ (side : Int) ≤ x + dx ∨ (side : Int) ≤ y + dy := by
      omega
    exact ⟨bfsInnerInv_step_oob hinv hlt hdir hoob, Nat.le_refl _⟩

/-- Structural 4-direction exploration loop starting at direction `idx` for `rem` steps. -/
def bfsExploreAux (side : Nat) (x y steps : Int) :
    Nat → Nat → List Bool → List BfsNode → List Bool × List BfsNode
  | _, 0, grid, queue => (grid, queue)
  | idx, rem + 1, grid, queue =>
    let dir := bfsDirs[idx]!
    let (grid', queue') := bfsDirStep side x y steps dir.1 dir.2 grid queue
    bfsExploreAux side x y steps (idx + 1) rem grid' queue'

theorem bfsExploreAux_sound {side : Nat} {obs : Nat → Nat → Bool} {x y steps : Int} :
    ∀ rem idx grid queue,
      idx + rem = 4 →
      BfsInnerInv side obs x y steps idx grid queue →
      let res := bfsExploreAux side x y steps idx rem grid queue
      BfsInnerInv side obs x y steps 4 res.1 res.2 ∧
        bfsMeasure res.1 res.2 ≤ bfsMeasure grid queue
  | 0, idx, grid, queue, hsum, hinv => by
    have hidx : idx = 4 := by omega
    subst hidx
    exact ⟨hinv, Nat.le_refl _⟩
  | rem + 1, idx, grid, queue, hsum, hinv => by
    have hlt : idx < 4 := by omega
    have hstep := bfsDirStep_sound hinv hlt (Prod.eta bfsDirs[idx]!).symm
    obtain ⟨hinv1, hmeas1⟩ := hstep
    obtain ⟨hinv2, hmeas2⟩ :=
      bfsExploreAux_sound rem (idx + 1) _ _ (by omega) hinv1
    exact ⟨hinv2, Nat.le_trans hmeas2 hmeas1⟩

/-- Fuel-bounded pure outer BFS loop returning `.inr steps` on reaching `(side - 1, side - 1)`
    or `.inl ()` when the queue becomes empty. -/
def bfsOuterLoop (side : Nat) : Nat → List Bool → List BfsNode → Unit ⊕ Int
  | 0, _, _ => .inl ()
  | fuel + 1, grid, queue =>
    match queue with
    | [] => .inl ()
    | (x, (y, steps)) :: rest =>
      if x == (side : Int) - 1 && y == (side : Int) - 1 then
        .inr steps
      else
        let (grid', queue') := bfsExploreAux side x y steps 0 4 grid rest
        bfsOuterLoop side fuel grid' queue'

theorem bfsOuterLoop_sound {side : Nat} {obs : Nat → Nat → Bool} :
    ∀ fuel grid queue,
      BfsInv side obs grid queue →
      bfsMeasure grid queue ≤ fuel →
      match bfsOuterLoop side fuel grid queue with
      | .inr steps =>
        0 ≤ steps ∧ steps < ((side * side : Nat) : Int) ∧
          IsShortestDist side obs (side - 1) (side - 1) steps.toNat
      | .inl () => Unreachable side obs (side - 1) (side - 1)
  | 0, grid, queue, hinv, hmeas => by
    have hq_nil : queue = [] := by
      cases queue with
      | nil => rfl
      | cons _ _ =>
        unfold bfsMeasure at hmeas
        simp at hmeas
    subst hq_nil
    exact unreachable_of_bfsInv_nil hinv
  | fuel + 1, grid, queue, hinv, hmeas => by
    cases queue with
    | nil =>
      simpa [bfsOuterLoop] using unreachable_of_bfsInv_nil hinv
    | cons head rest =>
      rcases head with ⟨x, y, steps⟩
      dsimp only [bfsOuterLoop]
      cases hbeq : (x == (side : Int) - 1 && y == (side : Int) - 1) with
      | true =>
        simp only [↓reduceIte]
        exact isShortestDist_of_bfsInv_head_beq hinv hbeq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnt_int : ¬ (x = (side : Int) - 1 ∧ y = (side : Int) - 1) := by
          rintro ⟨hx, hy⟩
          simp [hx, hy] at hbeq
        have hinner0 := bfsInnerInv_of_bfsInv_int hinv hnt_int
        obtain ⟨hinner4, hmeas_exp⟩ := bfsExploreAux_sound 4 0 grid rest rfl hinner0
        have hinv' := bfsInv_of_bfsInnerInv hinner4
        have hmeas_pop : bfsMeasure grid ((x, (y, steps)) :: rest) = bfsMeasure grid rest + 1 := by
          unfold bfsMeasure; simp; omega
        have hmeas' : bfsMeasure (bfsExploreAux side x y steps 0 4 grid rest).1
            (bfsExploreAux side x y steps 0 4 grid rest).2 ≤ fuel := by
          omega
        exact bfsOuterLoop_sound fuel _ _ hinv' hmeas'

/-- Computable fuel-bounded pure reference specification of `bfs` on the `side × side` grid:
    returns `.inr steps` when `(side - 1, side - 1)` is reachable and `.inl ()` when unreachable. -/
def bfsSpec (side : Nat) (max_bytes : Nat) (bytes : List Coord) : Unit ⊕ Int :=
  if side == 0 then
    .inl ()
  else
    let grid0 := markObstacles side max_bytes bytes
    let grid1 := grid0.set 0 true
    let queue0 : List BfsNode := [(0, (0, 0))]
    bfsOuterLoop side (2 * (side * side) + 1) grid1 queue0

/-- `71×71` specialization of `bfsSpec`. -/
abbrev bfsSpec71 : Nat → List Coord → Unit ⊕ Int := bfsSpec 71

/-- `Int`-argument wrapper for `LLBC` `fn bfs(..., max_bytes: Int, bytes: &[Coord]) -> Option<Int>`. -/
def bfsSpecInt (side : Nat) (max_bytes : Int) (bytes : List Coord) : Unit ⊕ Int :=
  bfsSpec side max_bytes.toNat bytes

/-- Unconditional soundness of `bfsSpec` against `unblockOrigin (blocked bytes max_bytes)`
    (valid even if `(0, 0)` itself appeared in `bytes.take max_bytes`). -/
theorem bfsSpec_unblockOrigin_sound {side max_bytes : Nat} {bytes : List Coord}
    (hside : 1 ≤ side) (hmax : max_bytes ≤ bytes.length) (hvalid : ValidBytes side bytes) :
    match bfsSpec side max_bytes bytes with
    | .inr steps =>
      0 ≤ steps ∧ steps < ((side * side : Nat) : Int) ∧
        IsShortestDist side (unblockOrigin (blocked bytes max_bytes))
          (side - 1) (side - 1) steps.toNat
    | .inl () =>
      Unreachable side (unblockOrigin (blocked bytes max_bytes)) (side - 1) (side - 1) := by
  have hs0 : (side == 0) = false := by
    rw [beq_eq_false_iff_ne]
    omega
  unfold bfsSpec
  rw [hs0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hobs := markObstacles_gridObstacleInv hmax hvalid
  have hinv := bfsInv_init_unblockOrigin hside hobs
  have hmeas := bfsMeasure_init_le hinv.grid_len (0, (0, 0))
  exact bfsOuterLoop_sound (2 * (side * side) + 1) _ _ hinv hmeas

/-- Main soundness theorem for `bfsSpec` against `IsShortestDist` and `Unreachable`
    under `blocked bytes max_bytes 0 0 = false`. -/
theorem bfsSpec_sound {side max_bytes : Nat} {bytes : List Coord}
    (hside : 1 ≤ side) (hmax : max_bytes ≤ bytes.length)
    (hvalid : ValidBytes side bytes)
    (h00 : blocked bytes max_bytes 0 0 = false) :
    match bfsSpec side max_bytes bytes with
    | .inr steps =>
      0 ≤ steps ∧ steps < ((side * side : Nat) : Int) ∧
        IsShortestDist side (blocked bytes max_bytes) (side - 1) (side - 1) steps.toNat
    | .inl () =>
      Unreachable side (blocked bytes max_bytes) (side - 1) (side - 1) := by
  have h := bfsSpec_unblockOrigin_sound hside hmax hvalid
  rwa [unblockOrigin_eq_self h00] at h

/-- Exact characterization of `bfsSpec = .inr (d : Int)`. -/
theorem bfsSpec_eq_inr_iff {side max_bytes : Nat} {bytes : List Coord}
    (hside : 1 ≤ side) (hmax : max_bytes ≤ bytes.length)
    (hvalid : ValidBytes side bytes) (h00 : blocked bytes max_bytes 0 0 = false) (d : Nat) :
    bfsSpec side max_bytes bytes = .inr (d : Int) ↔
      IsShortestDist side (blocked bytes max_bytes) (side - 1) (side - 1) d := by
  have hsnd := bfsSpec_sound hside hmax hvalid h00
  constructor
  · intro heq
    rw [heq] at hsnd
    simpa using hsnd.2.2
  · intro hsd
    cases hres : bfsSpec side max_bytes bytes with
    | inl u =>
      cases u
      rw [hres] at hsnd
      exact False.elim (hsnd d hsd.1)
    | inr steps =>
      rw [hres] at hsnd
      have hdeq : steps.toNat = d := hsnd.2.2.unique hsd
      have h0 : 0 ≤ steps := hsnd.1
      have hsteps_eq : steps = (d : Int) := by omega
      rw [hsteps_eq]

/-- Exact characterization of `bfsSpec = .inl ()`. -/
theorem bfsSpec_eq_inl_iff {side max_bytes : Nat} {bytes : List Coord}
    (hside : 1 ≤ side) (hmax : max_bytes ≤ bytes.length)
    (hvalid : ValidBytes side bytes) (h00 : blocked bytes max_bytes 0 0 = false) :
    bfsSpec side max_bytes bytes = .inl () ↔
      Unreachable side (blocked bytes max_bytes) (side - 1) (side - 1) := by
  have hsnd := bfsSpec_sound hside hmax hvalid h00
  constructor
  · intro heq
    rw [heq] at hsnd
    exact hsnd
  · intro hunr
    cases hres : bfsSpec side max_bytes bytes with
    | inl u => cases u; rfl
    | inr steps =>
      rw [hres] at hsnd
      exact False.elim (hunr steps.toNat hsnd.2.2.1)

/-- Structural fuel-bounded binary-search loop for `first_blocking`. -/
def firstBlockingLoop (side : Nat) (bytes : List Coord) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo == hi then
      hi
    else
      let mid := (lo + hi) / 2
      match bfsSpec side mid bytes with
      | .inr _ => firstBlockingLoop side bytes fuel (mid + 1) hi
      | .inl () => firstBlockingLoop side bytes fuel lo mid

/-- Computable pure reference specification of `first_blocking(bytes, min_init)`. -/
def firstBlockingSpec (side : Nat) (bytes : List Coord) (min_init : Nat) : Nat :=
  let hi := bytes.length
  let lo := min min_init hi
  firstBlockingLoop side bytes (hi - lo) lo hi

/-- `71×71` specialization of `firstBlockingSpec`. -/
abbrev firstBlockingSpec71 : List Coord → Nat → Nat := firstBlockingSpec 71

/-- `Int`-argument wrapper for `LLBC` `fn first_blocking(bytes: &[Coord], min_init: Int) -> Int`. -/
def firstBlockingSpecInt (side : Nat) (bytes : List Coord) (min_init : Int) : Int :=
  (firstBlockingSpec side bytes min_init.toNat : Int)

theorem firstBlockingLoop_sound {side : Nat} {bytes : List Coord} {min_init : Nat}
    (hside : 1 ≤ side) (hvalid : ValidBytes side bytes)
    (h00 : blocked bytes bytes.length 0 0 = false) :
    ∀ fuel lo hi,
      BinSearchInv side bytes min_init lo hi →
      hi - lo ≤ fuel →
      let k := firstBlockingLoop side bytes fuel lo hi
      min_init ≤ k ∧ k ≤ bytes.length ∧
      Unreachable side (blocked bytes k) (side - 1) (side - 1) ∧
      (min_init < k →
        ∃ d, ReachableIn side (blocked bytes (k - 1)) (side - 1) (side - 1) d)
  | 0, lo, hi, hinv, hfuel => by
    have hlo_hi := hinv.lo_le_hi
    have heq : lo = hi := by omega
    simpa [firstBlockingLoop] using binSearchInv_exit hinv heq
  | fuel + 1, lo, hi, hinv, hfuel => by
    dsimp only [firstBlockingLoop]
    cases hbeq : (lo == hi) with
    | true =>
      simp only [↓reduceIte]
      exact binSearchInv_exit hinv (beq_iff_eq.mp hbeq)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : lo ≠ hi := beq_eq_false_iff_ne.mp hbeq
      have hlo_hi := hinv.lo_le_hi
      have hhi_len := hinv.hi_le_len
      have hlt : lo < hi := by omega
      have hmid_le : (lo + hi) / 2 ≤ bytes.length := by omega
      have h00_mid : blocked bytes ((lo + hi) / 2) 0 0 = false :=
        blocked_false_mono hmid_le h00
      have hbfs := bfsSpec_sound hside hmid_le hvalid h00_mid
      cases hres : bfsSpec side ((lo + hi) / 2) bytes with
      | inr steps =>
        rw [hres] at hbfs
        obtain ⟨hinv', hdecr⟩ := binSearchInv_step_shortest hinv hlt hbfs.2.2
        exact firstBlockingLoop_sound hside hvalid h00 fuel ((lo + hi) / 2 + 1) hi
          hinv' (by omega)
      | inl u =>
        cases u
        rw [hres] at hbfs
        obtain ⟨hinv', hdecr⟩ := binSearchInv_step_none hinv hlt hbfs
        exact firstBlockingLoop_sound hside hvalid h00 fuel lo ((lo + hi) / 2)
          hinv' (by omega)

/-- Main soundness theorem for `firstBlockingSpec`. -/
theorem firstBlockingSpec_sound {side : Nat} {bytes : List Coord} {min_init : Nat}
    (hside : 1 ≤ side) (hmin : min_init ≤ bytes.length)
    (hvalid : ValidBytes side bytes)
    (h00 : blocked bytes bytes.length 0 0 = false)
    (hunreach : Unreachable side (blocked bytes bytes.length) (side - 1) (side - 1)) :
    let k := firstBlockingSpec side bytes min_init
    min_init ≤ k ∧ k ≤ bytes.length ∧
    Unreachable side (blocked bytes k) (side - 1) (side - 1) ∧
    (min_init < k →
      ∃ d, ReachableIn side (blocked bytes (k - 1)) (side - 1) (side - 1) d) := by
  unfold firstBlockingSpec
  have hmin_eq : min min_init bytes.length = min_init := Nat.min_eq_left hmin
  dsimp only
  rw [hmin_eq]
  exact firstBlockingLoop_sound hside hvalid h00 (bytes.length - min_init)
    min_init bytes.length (binSearchInv_init hmin hunreach) (Nat.le_refl _)

/-- Global cutoff soundness for `firstBlockingSpec` when `min_init = 0` or `min_init - 1` is
    known reachable. -/
theorem firstBlockingSpec_full_cutoff {side : Nat} {bytes : List Coord} {min_init : Nat}
    (hside : 1 ≤ side) (hmin : min_init ≤ bytes.length)
    (hvalid : ValidBytes side bytes)
    (h00 : blocked bytes bytes.length 0 0 = false)
    (hunreach : Unreachable side (blocked bytes bytes.length) (side - 1) (side - 1))
    (hinit_reach : min_init = 0 ∨
      ∃ d, ReachableIn side (blocked bytes (min_init - 1)) (side - 1) (side - 1) d) :
    let k := firstBlockingSpec side bytes min_init
    1 ≤ k ∧ min_init ≤ k ∧ k ≤ bytes.length ∧
    Unreachable side (blocked bytes k) (side - 1) (side - 1) ∧
    (∃ d, ReachableIn side (blocked bytes (k - 1)) (side - 1) (side - 1) d) ∧
    (∀ j < k, ∃ d, ReachableIn side (blocked bytes j) (side - 1) (side - 1) d) ∧
    (∀ j, k ≤ j → Unreachable side (blocked bytes j) (side - 1) (side - 1)) := by
  have hs := firstBlockingSpec_sound hside hmin hvalid h00 hunreach
  have hinv_exit : BinSearchInv side bytes min_init
      (firstBlockingSpec side bytes min_init) (firstBlockingSpec side bytes min_init) :=
    ⟨hs.1, Nat.le_refl _, hs.2.1, hs.2.2.2, hs.2.2.1⟩
  exact binSearchInv_exit_full_cutoff hside hinv_exit rfl hinit_reach

/-! ## Section 6: Canonical Worked `7×7` AoC 2024 Day 18 Example -/

/-- Official 25-byte worked example from Advent of Code 2024 Day 18 ("RAM Run")
    on the `7×7` grid (`side = 7`, coordinates `0..=6`, target `(6, 6)`). -/
def exampleBytes2024Day18 : List Coord :=
  [ (5, 4), (4, 2), (4, 5), (3, 0), (2, 1),
    (6, 3), (2, 4), (1, 5), (0, 6), (3, 3),
    (2, 6), (5, 1), (1, 2), (5, 5), (2, 5),
    (6, 5), (1, 4), (0, 4), (6, 4), (1, 1),
    (6, 1), (1, 0), (0, 5), (1, 6), (2, 0) ]

@[simp]
theorem exampleBytes2024Day18_length : exampleBytes2024Day18.length = 25 := rfl

/-- The 21st byte (`0`-based index `20`) in the official worked example is `(6, 1)`. -/
theorem exampleBytes2024Day18_get20 : exampleBytes2024Day18[20] = (6, 1) := by decide

theorem exampleBytes2024Day18_valid : ValidBytes 7 exampleBytes2024Day18 := by decide

theorem exampleBytes2024Day18_origin_unblocked :
    blocked exampleBytes2024Day18 exampleBytes2024Day18.length 0 0 = false := by decide

/-- Part 1 worked example: after `12` bytes fall on the `7×7` grid, the shortest path to `(6, 6)`
    has length `22`. -/
theorem bfsSpec_example_12 : bfsSpec 7 12 exampleBytes2024Day18 = .inr 22 := by decide

/-- Semantic shortest-path certificate on the `7×7` worked example after `12` bytes. -/
theorem isShortestDist_example_12 :
    IsShortestDist 7 (blocked exampleBytes2024Day18 12) 6 6 22 :=
  (bfsSpec_eq_inr_iff (by decide) (by decide) exampleBytes2024Day18_valid
    (blocked_false_mono (k₂ := 25) (by decide) exampleBytes2024Day18_origin_unblocked) 22).mp
    bfsSpec_example_12

/-- At `20` fallen bytes (immediately before `exampleBytes2024Day18[20] = (6, 1)` lands),
    `(6, 6)` is still reachable in `24` steps. -/
theorem bfsSpec_example_20 : bfsSpec 7 20 exampleBytes2024Day18 = .inr 24 := by decide

/-- At `21` fallen bytes (immediately after `exampleBytes2024Day18[20] = (6, 1)` lands),
    `(6, 6)` becomes unreachable. -/
theorem bfsSpec_example_21 : bfsSpec 7 21 exampleBytes2024Day18 = .inl () := by decide

/-- After all `25` bytes fall on the `7×7` worked example, `(6, 6)` is unreachable. -/
theorem bfsSpec_example_25 : bfsSpec 7 25 exampleBytes2024Day18 = .inl () := by decide

theorem unreachable_example_25 :
    Unreachable 7 (blocked exampleBytes2024Day18 25) 6 6 :=
  (bfsSpec_eq_inl_iff (by decide) (by decide) exampleBytes2024Day18_valid
    exampleBytes2024Day18_origin_unblocked).mp bfsSpec_example_25

/-- Part 2 worked example: `firstBlockingSpec 7 exampleBytes2024Day18 12 = 21`, identifying
    `exampleBytes2024Day18[21 - 1] = exampleBytes2024Day18[20] = (6, 1)` as the first blocking byte. -/
theorem firstBlockingSpec_example_12 :
    firstBlockingSpec 7 exampleBytes2024Day18 12 = 21 := by decide

/-- Starting binary search from `min_init = 0` finds the same unique cutoff `21`. -/
theorem firstBlockingSpec_example_0 :
    firstBlockingSpec 7 exampleBytes2024Day18 0 = 21 := by decide

/-- Complete end-to-end semantic cutoff certificate for the AoC 2024 Day 18 worked example. -/
theorem example_first_blocking_certified :
    Unreachable 7 (blocked exampleBytes2024Day18 21) 6 6 ∧
    (∀ k < 21, ∃ d, ReachableIn 7 (blocked exampleBytes2024Day18 k) 6 6 d) ∧
    exampleBytes2024Day18[21 - 1] = (6, 1) := by
  have hcut := firstBlockingSpec_full_cutoff (side := 7) (bytes := exampleBytes2024Day18)
    (min_init := 0) (by decide) (by decide) exampleBytes2024Day18_valid
    exampleBytes2024Day18_origin_unblocked unreachable_example_25 (Or.inl rfl)
  dsimp only at hcut
  rw [firstBlockingSpec_example_0] at hcut
  exact ⟨hcut.2.2.2.1, hcut.2.2.2.2.2.1, exampleBytes2024Day18_get20⟩

end LeanDev.LLBC.Aoc2024Day18
