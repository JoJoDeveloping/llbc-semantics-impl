/-
  Pure Mathematical Circular Marble-Game Specification, Two-`VecDeque` Zipper
  Rotation Invariants, and Association-List / Bucketed Score-Map Equivalence
  for Advent of Code 2018 Day 09 (`play`).

  Mirrors `Aoc2018Day09/Spec.lean` and `Proof.lean` over `LLBC`'s `Int` representation:
  1. Pure circular marble game (`rotateCW`, `rotateCCW`, `rotateCCWN`, `ScoreFn`,
     `updateScore`, `marbleStep`, `runMarbleGame`, `maxScoreList`, `marbleGameMaxScore`,
     `totalScore`, and `playSpec`).
  2. Exact two-`VecDeque` unreversed zipper invariant (`toRing left right = right ++ left`),
     explaining why `std::mem::swap(&mut left, &mut right)` without reversal works for both
     CW and CCW steps, plus the `7`-step CCW loop + `pop_front` removal theorem and ring-length
     lower bound (`1 ≤ ring.length` and `marble % 23 ≠ 1 → 2 ≤ ring.length`).
  3. Flat association-list (`List (Int × Int)`) and bucketed (`List (List (Int × Int))`)
     score-map invariants (`NoDupKeys`, lookup/`or_default`, insert/add-delta, and folding
     `max` from `0`) equating the folded maximum to `maxScoreList finalScores (List.range players)`.
  4. Canonical AoC 2018 Day 09 worked examples verified by kernel reduction (`decide`).
-/

namespace LeanDev.LLBC.Aoc2018Day09

/-! ## Section 1: Pure Mathematical Circular Marble Game Specification -/

/-- Rotate the marble circle one step clockwise (head moves to the back). -/
def rotateCW {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]
/-- Rotate the marble circle one step counter-clockwise (last element moves to the front). -/
def rotateCCW {α : Type} (l : List α) : List α :=
  match l.reverse with
  | [] => []
  | x :: xs => x :: xs.reverse
/-- Rotate the marble circle `k` steps counter-clockwise. -/
def rotateCCWN {α : Type} : Nat → List α → List α
  | 0, l => l
  | k + 1, l => rotateCCWN k (rotateCCW l)

/-- Player score map from `0`-based player index (`Nat`) to score (`Int`). -/
abbrev ScoreFn : Type := Nat → Int
/-- Initial all-zero score function. -/
def zeroScores : ScoreFn := fun _ => 0
/-- Increment `player`'s score by `delta`. -/
def updateScore (scores : ScoreFn) (player : Nat) (delta : Int) : ScoreFn :=
  fun p => if p = player then scores p + delta else scores p

/-- Single round of the marble game for `marble` and `player` over a `List Int` circle. -/
def marbleStep (_players : Nat) (ring : List Int) (scores : ScoreFn)
    (marble player : Nat) : List Int × ScoreFn :=
  if marble % 23 = 0 then
    match rotateCCWN 7 ring with
    | removed :: rest => (rest, updateScore scores player ((marble : Int) + removed))
    | [] => ([], scores)
  else
    ((marble : Int) :: rotateCW (rotateCW ring), scores)

/-- Run `remaining` rounds of the marble game starting from `(ring, scores, marble, player)`. -/
def runMarbleGame (players : Nat) (ring : List Int) (scores : ScoreFn)
    (marble player : Nat) : Nat → List Int × ScoreFn
  | 0 => (ring, scores)
  | remaining + 1 =>
    let (ring', scores') := marbleStep players ring scores marble player
    runMarbleGame players ring' scores' (marble + 1) ((player + 1) % players) remaining

/-- Maximum of `scores` (bounded below by `0`) over a list of player indices. -/
def maxScoreList (scores : ScoreFn) : List Nat → Int
  | [] => 0
  | p :: ps => max (scores p) (maxScoreList scores ps)

/-- Winning score of the marble game with `players` players and `last_points` marbles. -/
def marbleGameMaxScore (players last_points : Nat) : Int :=
  let (_, finalScores) := runMarbleGame players [0] zeroScores 1 0 last_points
  maxScoreList finalScores (List.range players)
/-- `Int`-argument wrapper matching `LLBC` `fn play(players: Int, last_points: Int) -> Int`. -/
def playSpec (players last_points : Int) : Int :=
  marbleGameMaxScore players.toNat last_points.toNat
/-- Total score across players `0..players-1`. -/
def totalScore (players : Nat) (scores : ScoreFn) : Int :=
  (List.range players).foldl (fun acc p => acc + scores p) 0

/-! ## Section 2: Pure Rotation, `totalScore`, `maxScoreList`, and Game Invariant Lemmas -/

@[simp] theorem rotateCW_nil {α : Type} : rotateCW ([] : List α) = [] := rfl
@[simp] theorem rotateCW_cons {α : Type} (x : α) (xs : List α) : rotateCW (x :: xs) = xs ++ [x] := rfl
@[simp] theorem rotateCW_length {α : Type} (l : List α) : (rotateCW l).length = l.length := by
  rcases l with _ | ⟨x, xs⟩ <;> simp [rotateCW]
@[simp] theorem rotateCW_ne_nil_iff {α : Type} (l : List α) : rotateCW l ≠ [] ↔ l ≠ [] := by
  rcases l with _ | ⟨x, xs⟩ <;> simp [rotateCW]
theorem rotateCW_mem {α : Type} {l : List α} {a : α} : a ∈ rotateCW l ↔ a ∈ l := by
  rcases l with _ | ⟨x, xs⟩ <;> simp [rotateCW, or_comm]
theorem rotateCW_map {α β : Type} (f : α → β) (l : List α) :
    (rotateCW l).map f = rotateCW (l.map f) := by
  rcases l with _ | ⟨x, xs⟩ <;> simp [rotateCW]

@[simp] theorem rotateCCW_nil {α : Type} : rotateCCW ([] : List α) = [] := rfl
@[simp] theorem rotateCCW_snoc {α : Type} (l : List α) (a : α) : rotateCCW (l ++ [a]) = a :: l := by
  simp [rotateCCW]

private theorem dropLast_snoc {α : Type} (xs : List α) (x : α) : (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => cases ys with | nil => rfl | cons _ _ => exact congrArg (y :: ·) ih
private theorem getLast?_snoc {α : Type} (xs : List α) (x : α) : (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons _ ys ih => cases ys with | nil => rfl | cons _ _ => simpa [List.getLast?] using ih
private theorem getLast!_snoc {α : Type} [Inhabited α] (xs : List α) (x : α) :
    (xs ++ [x]).getLast! = x := by
  induction xs with
  | nil => rfl
  | cons _ ys ih => cases ys with | nil => rfl | cons _ _ => simpa [List.getLast!] using ih

/-- Any non-empty list decomposes as `l.dropLast ++ [l.getLast!]` with `l.getLast? = some l.getLast!`. -/
theorem eq_dropLast_append_getLast! {α : Type} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l = l.dropLast ++ [l.getLast!] ∧ l.getLast? = some l.getLast! := by
  have hrev_ne : l.reverse ≠ [] := by simp [hl]
  rcases hrev : l.reverse with _ | ⟨x, xs⟩
  · exact False.elim (hrev_ne hrev)
  · have hl_eq : l = xs.reverse ++ [x] := by simpa using congrArg List.reverse hrev
    rw [hl_eq, dropLast_snoc, getLast!_snoc, getLast?_snoc]; exact ⟨rfl, rfl⟩

theorem rotateCCW_eq_getLast!_cons_dropLast {α : Type} [Inhabited α] {l : List α} (hl : l ≠ []) :
    rotateCCW l = l.getLast! :: l.dropLast := by
  obtain ⟨heq, _⟩ := eq_dropLast_append_getLast! hl; conv => lhs; rw [heq]
  exact rotateCCW_snoc _ _
@[simp] theorem rotateCCW_length {α : Type} (l : List α) : (rotateCCW l).length = l.length := by
  unfold rotateCCW; rcases h : l.reverse with _ | ⟨x, xs⟩
  · simp [List.reverse_eq_nil_iff.mp h]
  · have hlen : l.reverse.length = l.length := List.length_reverse; rw [h] at hlen; simpa using hlen
@[simp] theorem rotateCCW_ne_nil_iff {α : Type} (l : List α) : rotateCCW l ≠ [] ↔ l ≠ [] := by
  constructor <;> intro h heq
  · subst heq; exact h rfl
  · have hlen := rotateCCW_length l; rw [heq] at hlen; exact h (List.eq_nil_of_length_eq_zero hlen.symm)
theorem rotateCCW_mem {α : Type} {l : List α} {a : α} : a ∈ rotateCCW l ↔ a ∈ l := by
  unfold rotateCCW; rcases h : l.reverse with _ | ⟨x, xs⟩
  · simp [List.reverse_eq_nil_iff.mp h]
  · have hrev : l = xs.reverse ++ [x] := by simpa using congrArg List.reverse h
    rw [hrev]; simp [or_comm]
theorem rotateCCW_map {α β : Type} (f : α → β) (l : List α) :
    (rotateCCW l).map f = rotateCCW (l.map f) := by
  unfold rotateCCW; rw [← List.map_reverse]; rcases h : l.reverse with _ | ⟨x, xs⟩ <;> simp [List.map_reverse]
@[simp] theorem rotateCW_rotateCCW {α : Type} (l : List α) : rotateCW (rotateCCW l) = l := by
  unfold rotateCCW; rcases h : l.reverse with _ | ⟨x, xs⟩
  · exact (List.reverse_eq_nil_iff.mp h).symm
  · have hrev : l = xs.reverse ++ [x] := by simpa using congrArg List.reverse h
    simp [rotateCW, hrev]
@[simp] theorem rotateCCW_rotateCW {α : Type} (l : List α) : rotateCCW (rotateCW l) = l := by
  rcases l with _ | ⟨x, xs⟩ <;> simp [rotateCW, rotateCCW_snoc]

@[simp] theorem rotateCCWN_zero {α : Type} (l : List α) : rotateCCWN 0 l = l := rfl
theorem rotateCCWN_succ {α : Type} (k : Nat) (l : List α) :
    rotateCCWN (k + 1) l = rotateCCWN k (rotateCCW l) := rfl
theorem rotateCCWN_add {α : Type} (j k : Nat) (l : List α) :
    rotateCCWN (j + k) l = rotateCCWN j (rotateCCWN k l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, rotateCCWN_succ, rotateCCWN_succ, ih (rotateCCW l)]
theorem rotateCCWN_succ_outer {α : Type} (k : Nat) (l : List α) :
    rotateCCWN (k + 1) l = rotateCCW (rotateCCWN k l) := by
  simpa [Nat.add_comm, rotateCCWN] using rotateCCWN_add 1 k l
@[simp] theorem rotateCCWN_length {α : Type} (k : Nat) (l : List α) :
    (rotateCCWN k l).length = l.length := by
  induction k generalizing l with | zero => rfl | succ k ih => simp [rotateCCWN, ih]
@[simp] theorem rotateCCWN_ne_nil_iff {α : Type} (k : Nat) (l : List α) :
    rotateCCWN k l ≠ [] ↔ l ≠ [] := by
  induction k generalizing l with | zero => exact Iff.rfl | succ k ih => simp [rotateCCWN, ih]
theorem rotateCCWN_mem {α : Type} {k : Nat} {l : List α} {a : α} :
    a ∈ rotateCCWN k l ↔ a ∈ l := by
  induction k generalizing l with | zero => exact Iff.rfl | succ k ih => simp [rotateCCWN, ih, rotateCCW_mem]
theorem rotateCCWN_map {α β : Type} (f : α → β) (k : Nat) (l : List α) :
    (rotateCCWN k l).map f = rotateCCWN k (l.map f) := by
  induction k generalizing l with | zero => rfl | succ k ih => simp [rotateCCWN, ih, rotateCCW_map]

/-! ### Score Function, `totalScore`, and `maxScoreList` Lemmas -/

@[simp] theorem zeroScores_apply (p : Nat) : zeroScores p = 0 := rfl
@[simp] theorem updateScore_self (scores : ScoreFn) (player : Nat) (delta : Int) :
    updateScore scores player delta player = scores player + delta := by simp [updateScore]
theorem updateScore_ne (scores : ScoreFn) {player p : Nat} (delta : Int) (hne : p ≠ player) :
    updateScore scores player delta p = scores p := by simp [updateScore, hne]
theorem updateScore_nonneg {scores : ScoreFn} (hscores : ∀ p, 0 ≤ scores p)
    (player : Nat) {delta : Int} (hdelta : 0 ≤ delta) :
    ∀ p, 0 ≤ updateScore scores player delta p := by
  intro p; unfold updateScore; split
  · have := hscores p; omega
  · exact hscores p
theorem updateScore_out_of_bounds {scores : ScoreFn} {players : Nat}
    (hoob : ∀ p, players ≤ p → scores p = 0)
    {player : Nat} (hp : player < players) (delta : Int) :
    ∀ p, players ≤ p → updateScore scores player delta p = 0 := by
  intro p hge; rw [updateScore_ne scores delta (by omega)]; exact hoob p hge

theorem totalScore_zero (players : Nat) : totalScore players zeroScores = 0 := by
  unfold totalScore zeroScores
  suffices h : ∀ (l : List Nat) (acc : Int), l.foldl (fun a _ => a + 0) acc = acc from
    h (List.range players) 0
  intro l acc; induction l generalizing acc with | nil => rfl | cons _ _ ih => simpa using ih acc
private theorem foldl_int_add_shift (l : List Nat) (f : Nat → Int) (acc : Int) :
    l.foldl (fun a p => a + f p) acc = acc + l.foldl (fun a p => a + f p) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, Int.zero_add]; rw [ih (acc + f x), ih (f x)]; omega
private theorem foldl_scores_nonneg (scores : ScoreFn) (l : List Nat)
    (hl : ∀ p ∈ l, 0 ≤ scores p) : 0 ≤ l.foldl (fun acc p => acc + scores p) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]; rw [foldl_int_add_shift xs scores (scores x)]
    have hx := hl x (List.mem_cons_self ..)
    have hxs := ih (fun p hp => hl p (List.mem_cons_of_mem x hp))
    omega
private theorem foldl_int_updateScore (l : List Nat) (hl : l.Nodup)
    (scores : ScoreFn) (player : Nat) (delta : Int) :
    l.foldl (fun acc p => acc + updateScore scores player delta p) 0 =
      l.foldl (fun acc p => acc + scores p) 0 + (if player ∈ l then delta else 0) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hnd : xs.Nodup := (List.nodup_cons.mp hl).2
    have hx : x ∉ xs := (List.nodup_cons.mp hl).1
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_shift xs (updateScore scores player delta) (updateScore scores player delta x),
        foldl_int_add_shift xs scores (scores x), ih hnd]
    unfold updateScore
    by_cases hpx : player = x
    · subst hpx; simp only [↓reduceIte, List.mem_cons, true_or, hx]; omega
    · simp only [show x ≠ player from fun h => hpx h.symm, ↓reduceIte, List.mem_cons, hpx, false_or]; omega

theorem totalScore_updateScore (players : Nat) (scores : ScoreFn) (player : Nat) (delta : Int)
    (hp : player < players) :
    totalScore players (updateScore scores player delta) = totalScore players scores + delta := by
  unfold totalScore
  rw [foldl_int_updateScore (List.range players) List.nodup_range scores player delta]
  simp [List.mem_range, hp]

theorem totalScore_nonneg (players : Nat) {scores : ScoreFn} (hnn : ∀ p < players, 0 ≤ scores p) :
    0 ≤ totalScore players scores :=
  foldl_scores_nonneg scores (List.range players) (fun p hp => hnn p (List.mem_range.mp hp))

theorem score_le_totalScore (players : Nat) {scores : ScoreFn}
    (hnn : ∀ p < players, 0 ≤ scores p) {player : Nat} (hp : player < players) :
    scores player ≤ totalScore players scores := by
  unfold totalScore
  suffices h : ∀ (l : List Nat), (∀ q ∈ l, 0 ≤ scores q) → player ∈ l →
      scores player ≤ l.foldl (fun acc p => acc + scores p) 0 from
    h (List.range players) (fun q hq => hnn q (List.mem_range.mp hq)) (List.mem_range.mpr hp)
  intro l hl hmem; induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]; rw [foldl_int_add_shift xs scores (scores x)]
    have hxs_nn : ∀ q ∈ xs, 0 ≤ scores q := fun q hq => hl q (List.mem_cons_of_mem x hq)
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hrest := foldl_scores_nonneg scores xs hxs_nn; omega
    · have hx := hl x (List.mem_cons_self ..); have hih := ih hxs_nn hmem'; omega

@[simp] theorem maxScoreList_nil (scores : ScoreFn) : maxScoreList scores [] = 0 := rfl
@[simp] theorem maxScoreList_cons (scores : ScoreFn) (p : Nat) (ps : List Nat) :
    maxScoreList scores (p :: ps) = max (scores p) (maxScoreList scores ps) := rfl
theorem maxScoreList_nonneg (scores : ScoreFn) (l : List Nat) : 0 ≤ maxScoreList scores l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons p ps ih => exact Int.le_trans ih (Int.le_max_right (scores p) (maxScoreList scores ps))
theorem le_maxScoreList_of_mem {scores : ScoreFn} {l : List Nat} {p : Nat} (hp : p ∈ l) :
    scores p ≤ maxScoreList scores l := by
  induction l with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Int.le_max_left _ _
    · exact Int.le_trans (ih hp') (Int.le_max_right _ _)
theorem maxScoreList_le {scores : ScoreFn} {l : List Nat} {bound : Int}
    (h0 : 0 ≤ bound) (hbound : ∀ p ∈ l, scores p ≤ bound) : maxScoreList scores l ≤ bound := by
  induction l with
  | nil => exact h0
  | cons p ps ih =>
    have hp := hbound p (List.mem_cons_self ..)
    have hps := ih (fun q hq => hbound q (List.mem_cons_of_mem p hq))
    simp only [maxScoreList]; unfold max
    change (if scores p ≤ maxScoreList scores ps then maxScoreList scores ps else scores p) ≤ bound
    split <;> assumption
theorem maxScoreList_le_iff {scores : ScoreFn} {l : List Nat} {bound : Int} :
    maxScoreList scores l ≤ bound ↔ 0 ≤ bound ∧ ∀ p ∈ l, scores p ≤ bound :=
  ⟨fun h => ⟨Int.le_trans (maxScoreList_nonneg scores l) h,
             fun _ hp => Int.le_trans (le_maxScoreList_of_mem hp) h⟩,
   fun ⟨h0, hb⟩ => maxScoreList_le h0 hb⟩
theorem marbleGameMaxScore_nonneg (players last_points : Nat) :
    0 ≤ marbleGameMaxScore players last_points := maxScoreList_nonneg _ _

/-! ### Pure Ring & Score Invariants Across `marbleStep` and `runMarbleGame` -/

/-- Structural invariant on `(ring, marble)`: `1 ≤ ring.length`, `marble % 23 ≠ 1 → 2 ≤ ring.length`
    (so `2 ≤ ring.length` whenever `marble % 23 = 0`!), and every `x ∈ ring` satisfies `0 ≤ x < marble`. -/
def MarbleRingInv (ring : List Int) (marble : Nat) : Prop :=
  1 ≤ marble ∧ 1 ≤ ring.length ∧ (marble % 23 ≠ 1 → 2 ≤ ring.length) ∧
  (∀ x ∈ ring, 0 ≤ x ∧ x < (marble : Int))

/-- Structural invariant on `scores` at round `marble`: all scores `≥ 0`, OOB scores `= 0`,
    and `totalScore players scores ≤ (marble - 1) * marble`. -/
def MarbleScoresInv (players : Nat) (scores : ScoreFn) (marble : Nat) : Prop :=
  (∀ p, 0 ≤ scores p) ∧ (∀ p, players ≤ p → scores p = 0) ∧
  totalScore players scores ≤ ((marble - 1 : Nat) : Int) * (marble : Int)

theorem MarbleRingInv.two_le_length_of_mod23 {ring : List Int} {marble : Nat}
    (hinv : MarbleRingInv ring marble) (hmod : marble % 23 = 0) : 2 ≤ ring.length :=
  hinv.2.2.1 (by omega)

theorem marbleGame_init_inv (players : Nat) :
    MarbleRingInv [0] 1 ∧ MarbleScoresInv players zeroScores 1 := by
  refine ⟨⟨by omega, by simp, fun h => False.elim (h rfl), ?_⟩,
          ⟨fun _ => Int.le_refl 0, fun _ _ => rfl, by simp [totalScore_zero]⟩⟩
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega

private theorem int_pred_mul_add_two (m : Nat) (hm : 1 ≤ m) :
    ((m - 1 : Nat) : Int) * (m : Int) + 2 * (m : Int) = (m : Int) * ((m + 1 : Nat) : Int) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [show ((k + 1 - 1 : Nat) : Int) = (k : Int) by omega,
        show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega,
        show ((k + 1 + 1 : Nat) : Int) = (k : Int) + 2 by omega,
        ← Int.add_mul, Int.mul_comm ((k : Int) + 2) ((k : Int) + 1)]

private theorem int_pred_mul_mono (m : Nat) (hm : 1 ≤ m) :
    ((m - 1 : Nat) : Int) * (m : Int) ≤ ((m : Nat) : Int) * ((m + 1 : Nat) : Int) := by
  have := int_pred_mul_add_two m hm; omega

theorem marbleStep_preserves_inv (players : Nat) (ring : List Int) (scores : ScoreFn)
    (marble player : Nat) (hp : player < players)
    (hring : MarbleRingInv ring marble) (hscores : MarbleScoresInv players scores marble) :
    let (ring', scores') := marbleStep players ring scores marble player
    MarbleRingInv ring' (marble + 1) ∧ MarbleScoresInv players scores' (marble + 1) := by
  obtain ⟨hm1, hlen1, hlen2, helts⟩ := hring
  obtain ⟨hnn, hoob, htot⟩ := hscores
  unfold marbleStep
  by_cases hmod : marble % 23 = 0
  · simp only [hmod, ↓reduceIte]
    have h2 : 2 ≤ (rotateCCWN 7 ring).length := by rw [rotateCCWN_length]; exact hlen2 (by omega)
    rcases hrot : rotateCCWN 7 ring with _ | ⟨removed, rest⟩
    · rw [hrot] at h2; simp at h2
    · obtain ⟨hrem_nn, hrem_lt⟩ := helts removed
        ((rotateCCWN_mem (k := 7)).mp (by rw [hrot]; exact List.mem_cons_self ..))
      have hrest_len : 1 ≤ rest.length := by rw [hrot] at h2; simp at h2; omega
      refine ⟨⟨by omega, hrest_len, fun hn => False.elim (hn (by omega)), fun x hx => ?_⟩,
              ⟨updateScore_nonneg hnn player (by omega), updateScore_out_of_bounds hoob hp _, ?_⟩⟩
      · obtain ⟨hx0, hx1⟩ := helts x
          ((rotateCCWN_mem (k := 7)).mp (by rw [hrot]; exact List.mem_cons_of_mem removed hx))
        exact ⟨hx0, by omega⟩
      · rw [totalScore_updateScore players scores player ((marble : Int) + removed) hp,
            show (marble + 1 - 1 : Nat) = marble by omega]
        have := int_pred_mul_add_two marble hm1; omega
  · simp only [hmod, ↓reduceIte]
    refine ⟨⟨by omega, by simp, fun _ => by simp; omega, fun x hx => ?_⟩, ⟨hnn, hoob, ?_⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · obtain ⟨hx0, hx1⟩ := helts x (rotateCW_mem.mp (rotateCW_mem.mp hx'))
        exact ⟨hx0, by omega⟩
    · rw [show (marble + 1 - 1 : Nat) = marble by omega]
      exact Int.le_trans htot (int_pred_mul_mono marble hm1)

theorem runMarbleGame_preserves_inv (players : Nat) (hplayers : 0 < players)
    (ring : List Int) (scores : ScoreFn) (marble player remaining : Nat) (hp : player < players)
    (hring : MarbleRingInv ring marble) (hscores : MarbleScoresInv players scores marble) :
    let (finalRing, finalScores) := runMarbleGame players ring scores marble player remaining
    MarbleRingInv finalRing (marble + remaining) ∧
    MarbleScoresInv players finalScores (marble + remaining) := by
  induction remaining generalizing ring scores marble player with
  | zero => simpa [runMarbleGame] using And.intro hring hscores
  | succ rem ih =>
    simp only [runMarbleGame]
    have hstep := marbleStep_preserves_inv players ring scores marble player hp hring hscores
    rcases hms : marbleStep players ring scores marble player with ⟨ring', scores'⟩
    rw [hms] at hstep
    have hih := ih ring' scores' (marble + 1) ((player + 1) % players)
      (Nat.mod_lt _ hplayers) hstep.1 hstep.2
    rwa [show marble + 1 + rem = marble + (rem + 1) by omega] at hih

theorem runMarbleGame_init_scores_nonneg {players : Nat} (hplayers : 0 < players)
    (last_points : Nat) :
    ∀ p, 0 ≤ (runMarbleGame players [0] zeroScores 1 0 last_points).2 p := by
  obtain ⟨hr0, hs0⟩ := marbleGame_init_inv players
  have hinv := runMarbleGame_preserves_inv players hplayers [0] zeroScores 1 0 last_points
    hplayers hr0 hs0
  rcases hrun : runMarbleGame players [0] zeroScores 1 0 last_points with ⟨_, _⟩
  rw [hrun] at hinv; exact hinv.2.1

/-! ## Section 3: Exact Two-`VecDeque` Zipper Representation Invariant & Step Lemmas -/

/-- Clockwise marble circle represented by the two-`VecDeque` zipper `(left, right)`:
    `right` holds the clockwise segment starting at the current marble (front to back),
    and `left` holds the remaining clockwise segment leading back up to `right` (front to back).
    Neither deque is reversed, so `std::mem::swap(&mut left, &mut right)` without reversing
    preserves `toRing` whenever `left = []` or `right = []`! -/
def toRing {α : Type} (left right : List α) : List α := right ++ left

@[simp] theorem toRing_init : toRing ([] : List Int) [0] = [0] := rfl
@[simp] theorem toRing_length {α : Type} (left right : List α) :
    (toRing left right).length = right.length + left.length := List.length_append
theorem left_append_right_ne_nil_iff {α : Type} (left right : List α) :
    left ++ right ≠ [] ↔ right ++ left ≠ [] := by cases left <;> cases right <;> simp
theorem toRing_ne_nil_iff {α : Type} (left right : List α) :
    toRing left right ≠ [] ↔ left ++ right ≠ [] := (left_append_right_ne_nil_iff left right).symm
theorem mem_toRing_iff {α : Type} {left right : List α} {x : α} :
    x ∈ toRing left right ↔ x ∈ right ∨ x ∈ left := List.mem_append
theorem toRing_swap_of_right_nil {α : Type} (left : List α) :
    toRing ([] : List α) left = toRing left [] := by simp [toRing]
theorem toRing_swap_of_left_nil {α : Type} (right : List α) :
    toRing right ([] : List α) = toRing [] right := by simp [toRing]

/-- Imperative Rust clockwise zipper step (`swap` if `right = []`, then `left.push_back(right.pop_front())`). -/
def zipperStepCW (left right : List Int) : List Int × List Int :=
  let (l1, r1) := if right = [] then (right, left) else (left, right)
  (l1 ++ [r1.head!], r1.tail)

/-- Exact CW zipper step theorem: whenever `left ++ right ≠ []` (`right ++ left ≠ []`),
    `let (l1, r1) := if right = [] then (right, left) else (left, right)` satisfies `r1 ≠ []`,
    `r1.head? = some r1.head!`, `(l1 ++ [r1.head!], r1.tail)` represents `rotateCW (right ++ left)`,
    and the updated zipper remains non-empty. -/
theorem zipper_cw_step_spec (left right : List Int) (hne : left ++ right ≠ []) :
    let p := if right = [] then (right, left) else (left, right)
    p.2 ≠ [] ∧ p.2.head? = some p.2.head! ∧
    toRing (p.1 ++ [p.2.head!]) p.2.tail = rotateCW (right ++ left) ∧
    (p.1 ++ [p.2.head!]) ++ p.2.tail ≠ [] ∧ toRing (p.1 ++ [p.2.head!]) p.2.tail ≠ [] := by
  by_cases hr : right = []
  · subst hr; rcases left with _ | ⟨x, xs⟩
    · exact False.elim (hne rfl)
    · simp [toRing, rotateCW, List.head!]
  · rcases right with _ | ⟨x, xs⟩
    · exact False.elim (hr rfl)
    · simp [toRing, rotateCW, List.head!]

theorem toRing_zipperStepCW (left right : List Int) (hne : left ++ right ≠ []) :
    toRing (zipperStepCW left right).1 (zipperStepCW left right).2 = rotateCW (toRing left right) :=
  (zipper_cw_step_spec left right hne).2.2.1
theorem zipperStepCW_ne_nil (left right : List Int) (hne : left ++ right ≠ []) :
    (zipperStepCW left right).1 ++ (zipperStepCW left right).2 ≠ [] :=
  (zipper_cw_step_spec left right hne).2.2.2.1
theorem zipperStepCW_isEmpty_eq (left right : List Int) :
    (if right.isEmpty then (right, left) else (left, right)) =
      (if right = [] then (right, left) else (left, right)) := by cases right <;> rfl

/-- Complete non-`23` round lemma (`marble % 23 ≠ 0`):
    two CW zipper steps followed by `right.push_front(marble)` produce `marbleStep` and length `≥ 2`. -/
theorem zipper_non23_round_spec (players : Nat) (left right : List Int)
    (scores : ScoreFn) (marble player : Nat) (hne : left ++ right ≠ []) (hmod : marble % 23 ≠ 0) :
    let (l2, r2) := zipperStepCW left right
    let (l4, r4) := zipperStepCW l2 r2
    let r5 := (marble : Int) :: r4
    l2 ++ r2 ≠ [] ∧ toRing l4 r5 = (marble : Int) :: rotateCW (rotateCW (toRing left right)) ∧
    marbleStep players (toRing left right) scores marble player = (toRing l4 r5, scores) ∧
    2 ≤ (toRing l4 r5).length ∧ l4 ++ r5 ≠ [] := by
  have hcw1_ring := toRing_zipperStepCW left right hne
  have hcw1_ne := zipperStepCW_ne_nil left right hne
  rcases h1 : zipperStepCW left right with ⟨l2, r2⟩
  rw [h1] at hcw1_ring hcw1_ne; dsimp only at hcw1_ring hcw1_ne ⊢
  have hcw2_ring := toRing_zipperStepCW l2 r2 hcw1_ne
  rcases h2 : zipperStepCW l2 r2 with ⟨l4, r4⟩
  rw [h2] at hcw2_ring; dsimp only at hcw2_ring ⊢
  have hring5 : toRing l4 ((marble : Int) :: r4) =
      (marble : Int) :: rotateCW (rotateCW (toRing left right)) := by
    change ((marble : Int) :: r4) ++ l4 = _; rw [List.cons_append]
    change (marble : Int) :: toRing l4 r4 = _; rw [hcw2_ring, hcw1_ring]
  have hlen1 : 1 ≤ (toRing left right).length :=
    Nat.pos_of_ne_zero fun h0 =>
      ((toRing_ne_nil_iff left right).mpr hne) (List.eq_nil_of_length_eq_zero h0)
  have hlen5 : 2 ≤ (toRing l4 ((marble : Int) :: r4)).length := by
    rw [hring5]; simp only [List.length_cons, rotateCW_length]; omega
  exact ⟨hcw1_ne, hring5, by simp only [marbleStep, hmod, ↓reduceIte, hring5], hlen5, by simp⟩

/-- Imperative Rust CCW zipper step (`swap` if `left = []`, then `right.push_front(left.pop_back())`). -/
def zipperStepCCW (left right : List Int) : List Int × List Int :=
  let (l1, r1) := if left = [] then (right, left) else (left, right)
  (l1.dropLast, l1.getLast! :: r1)

/-- Exact CCW zipper step theorem: whenever `left ++ right ≠ []` (`right ++ left ≠ []`),
    `let (l1, r1) := if left = [] then (right, left) else (left, right)` satisfies `l1 ≠ []`,
    `l1.getLast? = some l1.getLast!`, `(l1.dropLast, l1.getLast! :: r1)` represents
    `rotateCCW (right ++ left)`, `l1.getLast! :: r1 ≠ []`, and the updated zipper remains non-empty. -/
theorem zipper_ccw_step_spec (left right : List Int) (hne : left ++ right ≠ []) :
    let p := if left = [] then (right, left) else (left, right)
    p.1 ≠ [] ∧ p.1.getLast? = some p.1.getLast! ∧
    toRing p.1.dropLast (p.1.getLast! :: p.2) = rotateCCW (right ++ left) ∧
    p.1.getLast! :: p.2 ≠ [] ∧ p.1.dropLast ++ (p.1.getLast! :: p.2) ≠ [] ∧
    toRing p.1.dropLast (p.1.getLast! :: p.2) ≠ [] := by
  by_cases hl : left = []
  · subst hl; have hr : right ≠ [] := by simpa using hne
    obtain ⟨hr_eq, hr_last⟩ := eq_dropLast_append_getLast! hr
    dsimp only; simp only [↓reduceIte]
    refine ⟨hr, hr_last, ?_, List.cons_ne_nil _ _,
            fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2, by simp [toRing]⟩
    simp only [toRing, List.append_nil, List.cons_append, List.nil_append]
    conv => rhs; rw [hr_eq]
    exact (rotateCCW_snoc _ _).symm
  · obtain ⟨hl_eq, hl_last⟩ := eq_dropLast_append_getLast! hl
    dsimp only; simp only [hl, ↓reduceIte]
    refine ⟨hl, hl_last, ?_, List.cons_ne_nil _ _,
            fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2, by simp [toRing]⟩
    simp only [toRing, List.cons_append]
    conv => rhs; rw [hl_eq, ← List.append_assoc]
    exact (rotateCCW_snoc _ _).symm

theorem toRing_zipperStepCCW (left right : List Int) (hne : left ++ right ≠ []) :
    toRing (zipperStepCCW left right).1 (zipperStepCCW left right).2 = rotateCCW (toRing left right) :=
  (zipper_ccw_step_spec left right hne).2.2.1
theorem zipperStepCCW_right_ne_nil (left right : List Int) : (zipperStepCCW left right).2 ≠ [] :=
  List.cons_ne_nil _ _
theorem zipperStepCCW_ne_nil (left right : List Int) (hne : left ++ right ≠ []) :
    (zipperStepCCW left right).1 ++ (zipperStepCCW left right).2 ≠ [] :=
  (zipper_ccw_step_spec left right hne).2.2.2.2.1
theorem zipperStepCCW_isEmpty_eq (left right : List Int) :
    (if left.isEmpty then (right, left) else (left, right)) =
      (if left = [] then (right, left) else (left, right)) := by cases left <;> rfl

/-- Iterate `k` imperative counter-clockwise zipper steps. -/
def zipperStepCCWN : Nat → List Int → List Int → List Int × List Int
  | 0, left, right => (left, right)
  | k + 1, left, right =>
    let (left', right') := zipperStepCCW left right
    zipperStepCCWN k left' right'

theorem zipperStepCCWN_spec (k : Nat) (left right : List Int) (hne : left ++ right ≠ []) :
    let (left', right') := zipperStepCCWN k left right
    toRing left' right' = rotateCCWN k (toRing left right) ∧
    left' ++ right' ≠ [] ∧ (1 ≤ k → right' ≠ []) := by
  induction k generalizing left right with
  | zero => simp [zipperStepCCWN, hne]
  | succ k ih =>
    simp only [zipperStepCCWN]
    have hstep_ring := toRing_zipperStepCCW left right hne
    have hstep_ne := zipperStepCCW_ne_nil left right hne
    have hstep_r := zipperStepCCW_right_ne_nil left right
    rcases hs : zipperStepCCW left right with ⟨l1, r1⟩
    rw [hs] at hstep_ring hstep_ne hstep_r
    have hih := ih l1 r1 hstep_ne
    rcases hkn : zipperStepCCWN k l1 r1 with ⟨lk, rk⟩
    rw [hkn] at hih
    refine ⟨by rw [hih.1, hstep_ring, rotateCCWN_succ], hih.2.1, fun _ => ?_⟩
    cases k with
    | zero => simp only [zipperStepCCWN, Prod.mk.injEq] at hkn; rw [← hkn.2]; exact hstep_r
    | succ _ => exact hih.2.2 (by omega)

/-- Counting-up loop invariant for `for _ in 0..7` (`i = 0 .. 7`). -/
def CCWLoopInv (left₀ right₀ l r : List Int) (i : Nat) : Prop :=
  i ≤ 7 ∧ toRing l r = rotateCCWN i (toRing left₀ right₀) ∧ l ++ r ≠ [] ∧ (0 < i → r ≠ [])

theorem ccwLoopInv_zero (left₀ right₀ : List Int) (hne : left₀ ++ right₀ ≠ []) :
    CCWLoopInv left₀ right₀ left₀ right₀ 0 := ⟨by omega, rfl, hne, fun h => by omega⟩

theorem ccwLoopInv_step {left₀ right₀ l r : List Int} {i : Nat}
    (hinv : CCWLoopInv left₀ right₀ l r i) (hilt : i < 7) :
    let (l', r') := zipperStepCCW l r
    CCWLoopInv left₀ right₀ l' r' (i + 1) := by
  obtain ⟨_, hrot, hne, _⟩ := hinv
  have hstep_ring := toRing_zipperStepCCW l r hne
  have hstep_ne := zipperStepCCW_ne_nil l r hne
  have hstep_r := zipperStepCCW_right_ne_nil l r
  rcases hs : zipperStepCCW l r with ⟨l', r'⟩
  rw [hs] at hstep_ring hstep_ne hstep_r
  exact ⟨by omega, by rw [hstep_ring, hrot, ← rotateCCWN_succ_outer], hstep_ne, fun _ => hstep_r⟩

/-- Exact **7-step CCW loop + pop current** theorem (`marble % 23 == 0` branch):
    whenever `2 ≤ (toRing left right).length`, after `7` CCW steps producing `(left7, right7)`
    with `right7 ≠ []`: `right.pop_front().unwrap()` succeeds, `rotateCCWN 7 (toRing left right) =
    right7.head! :: toRing left7 right7.tail`, `right7.tail ++ left7` remains non-empty (`length ≥ 1`),
    and `marbleStep` updates `(toRing left right, scores)` to `(toRing left7 right7.tail, updateScore ...)`. -/
theorem zipper_ccw7_pop_of_rot (players : Nat) (left right left7 right7 : List Int)
    (scores : ScoreFn) (marble player : Nat) (hlen2 : 2 ≤ (toRing left right).length)
    (hrot7 : toRing left7 right7 = rotateCCWN 7 (toRing left right)) (hr7_ne : right7 ≠ []) :
    right7.head? = some right7.head! ∧
    rotateCCWN 7 (toRing left right) = right7.head! :: toRing left7 right7.tail ∧
    right7.head! ∈ toRing left right ∧ 1 ≤ (toRing left7 right7.tail).length ∧
    toRing left7 right7.tail ≠ [] ∧ left7 ++ right7.tail ≠ [] ∧
    (marble % 23 = 0 → marbleStep players (toRing left right) scores marble player =
      (toRing left7 right7.tail, updateScore scores player ((marble : Int) + right7.head!))) := by
  rcases right7 with _ | ⟨removed, rrest⟩
  · exact False.elim (hr7_ne rfl)
  · have hcons : rotateCCWN 7 (toRing left right) = removed :: toRing left7 rrest := hrot7.symm
    have hlen_eq : (rotateCCWN 7 (toRing left right)).length = (toRing left right).length :=
      rotateCCWN_length 7 _
    rw [hcons, List.length_cons] at hlen_eq
    have hlen_tail : 1 ≤ (toRing left7 rrest).length := by omega
    have htail_ne : toRing left7 rrest ≠ [] := fun hnil => by rw [hnil] at hlen_tail; simp at hlen_tail
    have hmem : removed ∈ toRing left right :=
      (rotateCCWN_mem (k := 7)).mp (by rw [hcons]; exact List.mem_cons_self ..)
    exact ⟨rfl, hcons, hmem, hlen_tail, htail_ne, (toRing_ne_nil_iff left7 rrest).mp htail_ne,
           fun hmod => by simp [marbleStep, hmod, hcons, List.head!]⟩

/-- Direct corollary of `zipper_ccw7_pop_of_rot` for `zipperStepCCWN 7 left right`. -/
theorem zipper_ccw7_pop_spec (players : Nat) (left right : List Int)
    (scores : ScoreFn) (marble player : Nat) (hlen2 : 2 ≤ (toRing left right).length) :
    let (left7, right7) := zipperStepCCWN 7 left right
    right7 ≠ [] ∧ right7.head? = some right7.head! ∧
    rotateCCWN 7 (toRing left right) = right7.head! :: toRing left7 right7.tail ∧
    right7.head! ∈ toRing left right ∧ 1 ≤ (toRing left7 right7.tail).length ∧
    toRing left7 right7.tail ≠ [] ∧ left7 ++ right7.tail ≠ [] ∧
    (marble % 23 = 0 → marbleStep players (toRing left right) scores marble player =
      (toRing left7 right7.tail, updateScore scores player ((marble : Int) + right7.head!))) := by
  have hring_ne : toRing left right ≠ [] := fun hnil => by rw [hnil] at hlen2; simp at hlen2
  have h7 := zipperStepCCWN_spec 7 left right ((toRing_ne_nil_iff left right).mp hring_ne)
  rcases heq : zipperStepCCWN 7 left right with ⟨left7, right7⟩
  rw [heq] at h7; have hr7_ne : right7 ≠ [] := h7.2.2 (by omega)
  exact ⟨hr7_ne, zipper_ccw7_pop_of_rot players left right left7 right7 scores marble player
    hlen2 h7.1 hr7_ne⟩

/-! ## Section 4: Association-List & Bucketed Score-Map Equivalence -/

/-! ### 4A. Association-List Score Map (`List (Int × Int)`) -/

/-- Distinct keys invariant on an association list `entries : List (Int × Int)`. -/
def NoDupKeys (entries : List (Int × Int)) : Prop := (entries.map Prod.fst).Nodup

@[simp] theorem noDupKeys_nil : NoDupKeys [] := List.nodup_nil

/-- Lookup key `k` in an association list `entries`. -/
def assocLookup (k : Int) : List (Int × Int) → Option Int
  | [] => none
  | (k', v') :: rest => if k' = k then some v' else assocLookup k rest
/-- Lookup key `k` defaulting to `0` (`*scores.entry(k).or_default()`). -/
def assocGetD (k : Int) (entries : List (Int × Int)) : Int := (assocLookup k entries).getD 0
/-- Update existing key `k` to `v` in place, or append `(k, v)` if absent. -/
def assocInsert (k v : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' = k then (k, v) :: rest else (k', v') :: assocInsert k v rest
/-- Add `delta` to `k`'s current score (defaulting to `0` if absent). -/
def assocAddDelta (k delta : Int) (entries : List (Int × Int)) : List (Int × Int) :=
  assocInsert k (assocGetD k entries + delta) entries
/-- Single-pass recursive version of `assocAddDelta`. -/
def assocModifyOrInsert (k delta : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(k, delta)]
  | (k', v') :: rest =>
    if k' = k then (k, v' + delta) :: rest else (k', v') :: assocModifyOrInsert k delta rest

theorem assocAddDelta_eq_modifyOrInsert (k delta : Int) (entries : List (Int × Int)) :
    assocAddDelta k delta entries = assocModifyOrInsert k delta entries := by
  unfold assocAddDelta assocGetD
  induction entries with
  | nil => simp [assocLookup, assocInsert, assocModifyOrInsert]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [assocLookup, assocInsert, assocModifyOrInsert]
    by_cases h : k' = k <;> simp [h, ← ih]

/-- Pure association-list split around key `k` (matching Aeneas `assocSplitPure`). -/
def assocSplit (k : Int) : List (Int × Int) → List (Int × Int) × Option Int × List (Int × Int)
  | [] => ([], none, [])
  | (k', v') :: rest =>
    if k' = k then ([], some v', rest)
    else let (before, cur, after) := assocSplit k rest; ((k', v') :: before, cur, after)

theorem assocSplit_eq_assocInsert (k v : Int) (entries : List (Int × Int)) :
    let (before, _, after) := assocSplit k entries
    before ++ [(k, v)] ++ after = assocInsert k v entries := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [assocSplit, assocInsert]
    by_cases h : k' = k
    · subst h; simp
    · simp only [h, ↓reduceIte]; rcases hs : assocSplit k rest with ⟨b, c, a⟩
      rw [hs] at ih; simpa using congrArg ((k', v') :: ·) ih

/-- Imperative `Vec` bridge (found case): updating `entries` at the first matching index `i`. -/
theorem set_eq_assocInsert (entries : List (Int × Int)) {i : Nat} (hi : i < entries.length)
    (k v : Int) (hkey : (entries[i]'hi).1 = k)
    (hfirst : ∀ j (hj : j < i), (entries[j]'(Nat.lt_trans hj hi)).1 ≠ k) :
    (entries[i]'hi).2 = assocGetD k entries ∧ entries.set i (k, v) = assocInsert k v entries := by
  induction entries generalizing i with
  | nil => simp at hi
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hkey ⊢
      subst hkey; simp [assocGetD, assocLookup, assocInsert]
    | succ i' =>
      have hne0 : k' ≠ k := hfirst 0 (Nat.zero_lt_succ i')
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have ⟨hget, hset⟩ := ih hi' hkey (fun j hj => hfirst (j + 1) (Nat.succ_lt_succ hj))
      simp [assocGetD, assocLookup, assocInsert, hne0, hget, hset]

/-- Imperative `Vec` bridge (missing-key case): appending `(k, v)` when `k` is absent. -/
theorem append_singleton_eq_assocInsert (entries : List (Int × Int)) (k v : Int)
    (hmiss : ∀ p ∈ entries, p.1 ≠ k) :
    assocLookup k entries = none ∧ assocGetD k entries = 0 ∧
    entries ++ [(k, v)] = assocInsert k v entries := by
  induction entries with
  | nil => simp [assocLookup, assocGetD, assocInsert]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    have hne : k' ≠ k := hmiss (k', v') (List.mem_cons_self ..)
    have ⟨hlu, _, happ⟩ := ih (fun q hq => hmiss q (List.mem_cons_of_mem _ hq))
    simp [assocLookup, assocGetD, assocInsert, hne, hlu, happ]

theorem assocLookup_eq_none_of_not_mem_keys {k : Int} {entries : List (Int × Int)}
    (hnot : k ∉ entries.map Prod.fst) : assocLookup k entries = none := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp [assocLookup, show k' ≠ k from fun h => hnot.1 h.symm, ih hnot.2]
theorem mem_of_assocLookup_eq_some {k v : Int} {entries : List (Int × Int)}
    (h : assocLookup k entries = some v) : (k, v) ∈ entries := by
  induction entries with
  | nil => simp [assocLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [assocLookup] at h
    by_cases hk : k' = k
    · subst hk; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
    · simp only [hk, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)
theorem assocLookup_eq_some_of_mem {k v : Int} {entries : List (Int × Int)}
    (hnd : NoDupKeys entries) (hmem : (k, v) ∈ entries) : assocLookup k entries = some v := by
  induction entries with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; unfold NoDupKeys at hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; simp [assocLookup]
    · have hne : k' ≠ k := fun heq => by subst heq; exact hnd.1 (List.mem_map.mpr ⟨(k', v), htail, rfl⟩)
      simp [assocLookup, hne, ih hnd.2 htail]

theorem mem_assocInsert_iff {k v : Int} {entries : List (Int × Int)}
    (hnd : NoDupKeys entries) {p : Int × Int} :
    p ∈ assocInsert k v entries ↔ (p = (k, v) ∨ (p.1 ≠ k ∧ p ∈ entries)) := by
  induction entries with
  | nil => simp [assocInsert]
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩; unfold NoDupKeys at hnd
    simp only [List.map_cons, List.nodup_cons] at hnd; simp only [assocInsert]
    by_cases hk : k' = k
    · subst hk; simp only [↓reduceIte, List.mem_cons]; refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hpk => hnd.1 (List.mem_map.mpr ⟨p, hrest, hpk⟩), Or.inr hrest⟩
      · rcases h with rfl | ⟨hne, rfl | hrest⟩
        · exact Or.inl rfl
        · exact False.elim (hne rfl)
        · exact Or.inr hrest
    · simp only [hk, ↓reduceIte, List.mem_cons, ih hnd.2]; refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with rfl | rfl | ⟨hne, hr⟩
        · exact Or.inr ⟨hk, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Or.inr hr⟩
      · rcases h with rfl | ⟨hne, rfl | hr⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hne, hr⟩)

theorem assocInsert_preserves_noDupKeys (k v : Int) {entries : List (Int × Int)}
    (hnd : NoDupKeys entries) : NoDupKeys (assocInsert k v entries) := by
  induction entries with
  | nil => simp [assocInsert, NoDupKeys]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; unfold NoDupKeys at hnd ⊢
    simp only [List.map_cons, List.nodup_cons] at hnd; simp only [assocInsert]
    by_cases hk : k' = k
    · subst hk; simp [List.nodup_cons, hnd.1, hnd.2]
    · simp only [hk, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2⟩
      obtain ⟨q, hq_mem, hq_fst⟩ := List.mem_map.mp hmem
      rcases (mem_assocInsert_iff hnd.2).mp hq_mem with rfl | ⟨_, hq_rest⟩
      · exact hk hq_fst.symm
      · exact hnd.1 (List.mem_map.mpr ⟨q, hq_rest, hq_fst⟩)
/-- Representation invariant relating `entries : List (Int × Int)` to `scores : ScoreFn` over `0..players-1`. -/
def AssocScoresMatch (entries : List (Int × Int)) (players : Nat) (scores : ScoreFn) : Prop :=
  NoDupKeys entries ∧
  (∀ kv ∈ entries, 0 ≤ kv.1 ∧ kv.1.toNat < players ∧ kv.2 = scores kv.1.toNat) ∧
  (∀ p < players, (p : Int) ∉ entries.map Prod.fst → scores p = 0)
theorem assocScoresMatch_nil (players : Nat) : AssocScoresMatch [] players zeroScores :=
  ⟨noDupKeys_nil, fun _ h => False.elim (List.not_mem_nil h), fun _ _ _ => rfl⟩

theorem assocScoresMatch_getD {entries : List (Int × Int)} {players : Nat} {scores : ScoreFn}
    (hm : AssocScoresMatch entries players scores) {k : Int} (hk0 : 0 ≤ k) (hk : k.toNat < players) :
    assocGetD k entries = scores k.toNat := by
  obtain ⟨hnd, hkv, hmiss⟩ := hm; unfold assocGetD
  rcases hlu : assocLookup k entries with _ | v
  · dsimp only [Option.getD]
    have hnot : (k.toNat : Int) ∉ entries.map Prod.fst := by
      rw [Int.toNat_of_nonneg hk0]; intro hmem
      obtain ⟨⟨k', v'⟩, hmem_kv, hfst⟩ := List.mem_map.mp hmem
      dsimp only at hfst; subst hfst
      have hsome := assocLookup_eq_some_of_mem hnd hmem_kv
      rw [hlu] at hsome; cases hsome
    exact (hmiss k.toNat hk hnot).symm
  · exact (hkv (k, v) (mem_of_assocLookup_eq_some hlu)).2.2

/-- Generic key-replacement preservation for `AssocScoresMatch` (shared by flat and bucketed maps). -/
private theorem assocScoresMatch_of_mem_update
    {entries entries' : List (Int × Int)} {players : Nat} {scores : ScoreFn}
    (hm : AssocScoresMatch entries players scores) (hnd' : NoDupKeys entries')
    {k : Int} (hk0 : 0 ≤ k) (hk : k.toNat < players)
    (v' delta : Int) (hv' : v' = scores k.toNat + delta)
    (hiff : ∀ p : Int × Int, p ∈ entries' ↔ (p = (k, v') ∨ (p.1 ≠ k ∧ p ∈ entries))) :
    AssocScoresMatch entries' players (updateScore scores k.toNat delta) := by
  obtain ⟨_, hkv, hmiss⟩ := hm
  refine ⟨hnd', fun p hp => ?_, fun p hp hnot => ?_⟩
  · rcases (hiff p).mp hp with rfl | ⟨hne, hp_orig⟩
    · exact ⟨hk0, hk, by simp [updateScore, hv']⟩
    · obtain ⟨hp0, hplt, hpv⟩ := hkv p hp_orig
      exact ⟨hp0, hplt, by simp [updateScore, show p.1.toNat ≠ k.toNat by omega, hpv]⟩
  · have hp_ne_k : (p : Int) ≠ k :=
      fun heq => hnot (List.mem_map.mpr ⟨(k, v'), (hiff _).mpr (Or.inl rfl), heq.symm⟩)
    have hnot_orig : (p : Int) ∉ entries.map Prod.fst := fun hmem => by
      obtain ⟨q, hq_mem, hq_fst⟩ := List.mem_map.mp hmem
      exact hnot (List.mem_map.mpr
        ⟨q, (hiff q).mpr (Or.inr ⟨by rw [hq_fst]; exact hp_ne_k, hq_mem⟩), hq_fst⟩)
    rw [updateScore_ne scores delta (by omega)]; exact hmiss p hp hnot_orig

theorem assocScoresMatch_insert {entries : List (Int × Int)} {players : Nat} {scores : ScoreFn}
    (hm : AssocScoresMatch entries players scores) {k : Int} (hk0 : 0 ≤ k) (hk : k.toNat < players)
    (v' delta : Int) (hv' : v' = scores k.toNat + delta) :
    AssocScoresMatch (assocInsert k v' entries) players (updateScore scores k.toNat delta) :=
  assocScoresMatch_of_mem_update hm (assocInsert_preserves_noDupKeys k v' hm.1) hk0 hk v' delta hv'
    (fun _ => mem_assocInsert_iff hm.1)

theorem assocScoresMatch_addDelta {entries : List (Int × Int)} {players : Nat} {scores : ScoreFn}
    (hm : AssocScoresMatch entries players scores) {k : Int} (hk0 : 0 ≤ k) (hk : k.toNat < players)
    (delta : Int) :
    AssocScoresMatch (assocAddDelta k delta entries) players (updateScore scores k.toNat delta) :=
  assocScoresMatch_insert hm hk0 hk _ delta (by rw [assocScoresMatch_getD hm hk0 hk])

/-- Fold `max` over all stored `(player, score)` pairs starting from `0`. -/
def assocFoldMax (entries : List (Int × Int)) : Int :=
  entries.foldl (fun acc kv => max acc kv.2) 0

@[simp] theorem assocFoldMax_nil : assocFoldMax [] = 0 := rfl

private theorem int_max_assoc (a b c : Int) : max (max a b) c = max a (max b c) := by
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    (unfold max; change (if (if a ≤ b then b else a) ≤ c then c else (if a ≤ b then b else a)) =
      (if a ≤ (if b ≤ c then c else b) then (if b ≤ c then c else b) else a);
     simp [h1, h2, h3]; try omega)
private theorem int_max_zero_absorb {a : Int} (ha : 0 ≤ a) (x : Int) :
    max a (max 0 x) = max a x := by
  by_cases h1 : 0 ≤ x <;> by_cases h2 : a ≤ x <;>
    (unfold max; change (if a ≤ (if 0 ≤ x then x else 0) then (if 0 ≤ x then x else 0) else a) =
      (if a ≤ x then x else a); simp [h1, h2]; try omega)

theorem foldl_max_shift_zero (entries : List (Int × Int)) {a : Int} (ha : 0 ≤ a) :
    entries.foldl (fun acc kv => max acc kv.2) a =
      max a (entries.foldl (fun acc kv => max acc kv.2) 0) := by
  induction entries generalizing a with
  | nil =>
    simp only [List.foldl_nil]; unfold max; change a = if a ≤ 0 then 0 else a; split <;> omega
  | cons kv rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Int.le_trans ha (Int.le_max_left a kv.2)), ih (Int.le_max_left 0 kv.2),
        ← int_max_assoc, int_max_zero_absorb ha kv.2]

/-- Imperative conditional helpers matching `if s > max_score { max_score = s }`. -/
theorem ite_gt_eq_max (acc s : Int) : (if s > acc then s else acc) = max acc s := by
  unfold max; change (if acc < s then s else acc) = (if acc ≤ s then s else acc); split <;> split <;> omega
theorem ite_le_eq_max (acc s : Int) : (if s ≤ acc then acc else s) = max acc s := by
  unfold max; change (if s ≤ acc then acc else s) = (if acc ≤ s then s else acc); split <;> split <;> omega
theorem ite_add_one_le_eq_max (acc s : Int) : (if acc + 1 ≤ s then s else acc) = max acc s := by
  unfold max; change (if acc + 1 ≤ s then s else acc) = (if acc ≤ s then s else acc); split <;> split <;> omega

theorem assocFoldMax_nonneg (entries : List (Int × Int)) : 0 ≤ assocFoldMax entries := by
  unfold assocFoldMax
  suffices h : ∀ (l : List (Int × Int)) (acc : Int), 0 ≤ acc →
      0 ≤ l.foldl (fun a kv => max a kv.2) acc from h entries 0 (Int.le_refl 0)
  intro l acc hacc; induction l generalizing acc with
  | nil => exact hacc
  | cons kv _ ih => exact ih _ (Int.le_trans hacc (Int.le_max_left acc kv.2))

theorem le_assocFoldMax_of_mem {entries : List (Int × Int)} {kv : Int × Int} (hmem : kv ∈ entries) :
    kv.2 ≤ assocFoldMax entries := by
  unfold assocFoldMax; induction entries with
  | nil => cases hmem
  | cons q rest ih =>
    simp only [List.foldl_cons]; rw [foldl_max_shift_zero rest (Int.le_max_left 0 q.2)]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Int.le_trans (Int.le_max_right 0 kv.2) (Int.le_max_left _ _)
    · exact Int.le_trans (ih hrest) (Int.le_max_right _ _)

theorem assocFoldMax_le {entries : List (Int × Int)} {bound : Int}
    (h0 : 0 ≤ bound) (hbound : ∀ kv ∈ entries, kv.2 ≤ bound) : assocFoldMax entries ≤ bound := by
  unfold assocFoldMax
  suffices h : ∀ (l : List (Int × Int)) (acc : Int), acc ≤ bound →
      (∀ kv ∈ l, kv.2 ≤ bound) → l.foldl (fun a kv => max a kv.2) acc ≤ bound from
    h entries 0 h0 hbound
  intro l acc hacc hl; induction l generalizing acc with
  | nil => exact hacc
  | cons kv rest ih =>
    have hkv := hl kv (List.mem_cons_self ..)
    have hmax : max acc kv.2 ≤ bound := by
      unfold max; change (if acc ≤ kv.2 then kv.2 else acc) ≤ bound; split <;> assumption
    exact ih _ hmax (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- **Main Association-List Score-Map Equivalence**:
    Under `AssocScoresMatch entries players scores`, folding `max` over `entries` starting from `0`
    equals `maxScoreList scores (List.range players)`. -/
theorem assocFoldMax_eq_maxScoreList {entries : List (Int × Int)} {players : Nat} {scores : ScoreFn}
    (hm : AssocScoresMatch entries players scores) :
    assocFoldMax entries = maxScoreList scores (List.range players) := by
  apply Int.le_antisymm
  · refine assocFoldMax_le (maxScoreList_nonneg scores (List.range players)) fun kv hmem => ?_
    obtain ⟨_, hlt, hval⟩ := hm.2.1 kv hmem
    rw [hval]; exact le_maxScoreList_of_mem (List.mem_range.mpr hlt)
  · refine maxScoreList_le (assocFoldMax_nonneg entries) fun p hp => ?_
    have hlt : p < players := List.mem_range.mp hp
    by_cases hmem_key : (p : Int) ∈ entries.map Prod.fst
    · obtain ⟨⟨k, v⟩, hkv_mem, hfst⟩ := List.mem_map.mp hmem_key
      dsimp only at hfst; subst hfst
      have hv_eq : v = scores p := by simpa using (hm.2.1 ((p : Int), v) hkv_mem).2.2
      rw [← hv_eq]; exact le_assocFoldMax_of_mem hkv_mem
    · rw [hm.2.2 p hlt hmem_key]; exact assocFoldMax_nonneg entries

theorem assocFoldMax_take_zero (entries : List (Int × Int)) : assocFoldMax (entries.take 0) = 0 := rfl
theorem assocFoldMax_take_succ (entries : List (Int × Int)) {i : Nat} (hi : i < entries.length) :
    assocFoldMax (entries.take (i + 1)) = max (assocFoldMax (entries.take i)) (entries[i]'hi).2 := by
  unfold assocFoldMax
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem assocFoldMax_take_length (entries : List (Int × Int)) :
    assocFoldMax (entries.take entries.length) = assocFoldMax entries := by simp

/-! ### 4B. Bucketed Score Map (`List (List (Int × Int))`) -/

/-- Standard modulo bucket index `(k % numBuckets).toNat` for non-negative keys `k : Int`. -/
def modBucketIdx (numBuckets : Nat) (k : Int) : Nat := (k % (numBuckets : Int)).toNat

theorem modBucketIdx_lt {numBuckets : Nat} (hpos : 0 < numBuckets) {k : Int} :
    modBucketIdx numBuckets k < numBuckets := by
  unfold modBucketIdx
  have hlo := Int.emod_nonneg k (show (numBuckets : Int) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos k (show (0 : Int) < (numBuckets : Int) by omega)
  omega

/-- Empty bucketed hash map with `numBuckets` empty buckets. -/
def emptyBuckets (numBuckets : Nat) : List (List (Int × Int)) := List.replicate numBuckets []

/-- Well-formedness of a bucketed hash map `buckets : List (List (Int × Int))` routed by `hashIdx`. -/
def BucketMapWF (hashIdx : Int → Nat) (buckets : List (List (Int × Int))) : Prop :=
  0 < buckets.length ∧ (∀ k, 0 ≤ k → hashIdx k < buckets.length) ∧
  (∀ i (hi : i < buckets.length),
    NoDupKeys (buckets[i]'hi) ∧ ∀ kv ∈ (buckets[i]'hi), 0 ≤ kv.1 ∧ hashIdx kv.1 = i)

/-- Lookup key `k` (defaulting to `0`) in its target bucket `buckets[hashIdx k]`. -/
def bucketGetD (hashIdx : Int → Nat) (k : Int) (buckets : List (List (Int × Int))) : Int :=
  if h : hashIdx k < buckets.length then assocGetD k (buckets[hashIdx k]'h) else 0
/-- Insert/overwrite `(k, v)` in bucket `hashIdx k`. -/
def bucketInsert (hashIdx : Int → Nat) (k v : Int)
    (buckets : List (List (Int × Int))) : List (List (Int × Int)) :=
  if h : hashIdx k < buckets.length then
    buckets.set (hashIdx k) (assocInsert k v (buckets[hashIdx k]'h))
  else buckets
/-- Add `delta` to `k`'s score (defaulting to `0`) in bucket `hashIdx k`. -/
def bucketAddDelta (hashIdx : Int → Nat) (k delta : Int)
    (buckets : List (List (Int × Int))) : List (List (Int × Int)) :=
  if h : hashIdx k < buckets.length then
    buckets.set (hashIdx k) (assocAddDelta k delta (buckets[hashIdx k]'h))
  else buckets
/-- Fold `max` across all buckets and their `(player, score)` entries starting from `0`. -/
def bucketFoldMax (buckets : List (List (Int × Int))) : Int :=
  buckets.foldl (fun acc b => b.foldl (fun acc2 kv => max acc2 kv.2) acc) 0

private theorem list_eq_take_cons_drop {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    l = l.take i ++ (l[i]'hi) :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x _ ih => cases i with | zero => simp | succ _ => exact congrArg (x :: ·) (ih (by simpa using hi))
private theorem list_set_eq_take_cons_drop {α : Type} (l : List α) {i : Nat}
    (hi : i < l.length) (v : α) : l.set i v = l.take i ++ v :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x _ ih => cases i with | zero => simp | succ _ => exact congrArg (x :: ·) (ih (by simpa using hi))
private theorem mem_take_flatten_bucket {buckets : List (List (Int × Int))} {i : Nat}
    (hi : i ≤ buckets.length) {kv : Int × Int} (hmem : kv ∈ (buckets.take i).flatten) :
    ∃ j : Nat, ∃ hj : j < buckets.length, j < i ∧ kv ∈ (buckets[j]'hj) := by
  obtain ⟨b, hb_mem, hkv_mem⟩ := List.mem_flatten.mp hmem
  obtain ⟨j, hj_take, rfl⟩ := List.getElem_of_mem hb_mem
  have hj_lt_i : j < i := by simp at hj_take; omega
  exact ⟨j, by omega, hj_lt_i, by simpa [List.getElem_take] using hkv_mem⟩
private theorem mem_drop_flatten_bucket {buckets : List (List (Int × Int))} {i : Nat}
    {kv : Int × Int} (hmem : kv ∈ (buckets.drop (i + 1)).flatten) :
    ∃ j : Nat, ∃ hj : j < buckets.length, i < j ∧ kv ∈ (buckets[j]'hj) := by
  obtain ⟨b, hb_mem, hkv_mem⟩ := List.mem_flatten.mp hmem
  obtain ⟨d, hd_drop, rfl⟩ := List.getElem_of_mem hb_mem
  have hj_lt_len : i + 1 + d < buckets.length := by simp at hd_drop; omega
  exact ⟨i + 1 + d, hj_lt_len, by omega, by simpa [List.getElem_drop] using hkv_mem⟩

/-- Every well-formed bucketed map flattens to an association list with `NoDupKeys`. -/
theorem BucketMapWF.flatten_noDupKeys {hashIdx : Int → Nat} {buckets : List (List (Int × Int))}
    (hwf : BucketMapWF hashIdx buckets) : NoDupKeys buckets.flatten := by
  suffices h : ∀ (n : Nat) (hn : n ≤ buckets.length), NoDupKeys (buckets.take n).flatten by
    simpa [List.take_of_length_le (Nat.le_refl buckets.length)] using h buckets.length (Nat.le_refl _)
  intro n hn; induction n with
  | zero => simp [NoDupKeys]
  | succ m ih =>
    have hm : m < buckets.length := Nat.lt_of_succ_le hn
    rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
        List.flatten_append, List.flatten_singleton]
    unfold NoDupKeys; rw [List.map_append, List.nodup_append]
    refine ⟨ih (Nat.le_of_lt hm), (hwf.2.2 m hm).1, fun k₁ hk₁ k₂ hk₂ heq => ?_⟩
    subst heq
    obtain ⟨kv₁, hkv₁_mem, rfl⟩ := List.mem_map.mp hk₁
    obtain ⟨kv₂, hkv₂_mem, hfst⟩ := List.mem_map.mp hk₂
    obtain ⟨j, hj, hj_lt, hkv₁_j⟩ := mem_take_flatten_bucket (Nat.le_of_lt hm) hkv₁_mem
    have hhash₁ := ((hwf.2.2 j hj).2 kv₁ hkv₁_j).2
    have hhash₂ : hashIdx kv₁.1 = m := by rw [← hfst]; exact ((hwf.2.2 m hm).2 kv₂ hkv₂_mem).2
    omega

/-- Representation invariant relating a bucketed hash map `buckets` to `scores : ScoreFn`. -/
def BucketScoresMatch (hashIdx : Int → Nat) (buckets : List (List (Int × Int)))
    (players : Nat) (scores : ScoreFn) : Prop :=
  BucketMapWF hashIdx buckets ∧ AssocScoresMatch buckets.flatten players scores

@[simp] private theorem replicate_nil_flatten {α : Type} (n : Nat) :
    (List.replicate n ([] : List α)).flatten = [] := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]

theorem bucketScoresMatch_empty {hashIdx : Int → Nat} {numBuckets : Nat}
    (hpos : 0 < numBuckets) (hhash : ∀ k, 0 ≤ k → hashIdx k < numBuckets) (players : Nat) :
    BucketScoresMatch hashIdx (emptyBuckets numBuckets) players zeroScores := by
  refine ⟨⟨by simp [emptyBuckets, hpos], fun k hk => by simpa [emptyBuckets] using hhash k hk, ?_⟩,
          by rw [emptyBuckets, replicate_nil_flatten]; exact assocScoresMatch_nil players⟩
  intro i hi; have hbi : (emptyBuckets numBuckets)[i]'hi = [] := by simp [emptyBuckets]
  rw [hbi]; exact ⟨noDupKeys_nil, fun _ h => False.elim (List.not_mem_nil h)⟩

theorem bucketScoresMatch_empty_mod {numBuckets : Nat} (hpos : 0 < numBuckets) (players : Nat) :
    BucketScoresMatch (modBucketIdx numBuckets) (emptyBuckets numBuckets) players zeroScores :=
  bucketScoresMatch_empty hpos (fun _ _ => modBucketIdx_lt hpos) players

private theorem assocLookup_append_of_not_mem {k : Int} {xs ys : List (Int × Int)}
    (hnot : k ∉ xs.map Prod.fst) : assocLookup k (xs ++ ys) = assocLookup k ys := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp [assocLookup, show k' ≠ k from fun h => hnot.1 h.symm, ih hnot.2]
private theorem assocLookup_append_right_of_not_mem {k : Int} {xs ys : List (Int × Int)}
    (hnot : k ∉ ys.map Prod.fst) : assocLookup k (xs ++ ys) = assocLookup k xs := by
  induction xs with
  | nil => simpa [assocLookup] using assocLookup_eq_none_of_not_mem_keys hnot
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [List.cons_append, assocLookup]
    by_cases hk : k' = k <;> simp [hk, ih]

theorem bucketScoresMatch_getD {hashIdx : Int → Nat} {buckets : List (List (Int × Int))}
    {players : Nat} {scores : ScoreFn} (hm : BucketScoresMatch hashIdx buckets players scores)
    {k : Int} (hk0 : 0 ≤ k) (hk : k.toNat < players) :
    bucketGetD hashIdx k buckets = scores k.toNat := by
  obtain ⟨hwf, hassoc⟩ := hm
  have hi : hashIdx k < buckets.length := hwf.2.1 k hk0
  unfold bucketGetD; simp only [hi, ↓reduceDIte]
  rw [← assocScoresMatch_getD hassoc hk0 hk]; unfold assocGetD; apply congrArg (Option.getD · 0)
  conv => rhs; rw [list_eq_take_cons_drop buckets hi]
  rw [List.flatten_append, List.flatten_cons]
  have hnot_before : k ∉ (buckets.take (hashIdx k)).flatten.map Prod.fst := fun hmem => by
    obtain ⟨kv, hkv_mem, hfst⟩ := List.mem_map.mp hmem
    obtain ⟨j, hj, hj_lt, hkv_j⟩ := mem_take_flatten_bucket (Nat.le_of_lt hi) hkv_mem
    have hhash := ((hwf.2.2 j hj).2 kv hkv_j).2; rw [hfst] at hhash; omega
  have hnot_after : k ∉ (buckets.drop (hashIdx k + 1)).flatten.map Prod.fst := fun hmem => by
    obtain ⟨kv, hkv_mem, hfst⟩ := List.mem_map.mp hmem
    obtain ⟨j, hj, hj_gt, hkv_j⟩ := mem_drop_flatten_bucket hkv_mem
    have hhash := ((hwf.2.2 j hj).2 kv hkv_j).2; rw [hfst] at hhash; omega
  rw [assocLookup_append_of_not_mem hnot_before, assocLookup_append_right_of_not_mem hnot_after]

theorem bucketScoresMatch_insert {hashIdx : Int → Nat} {buckets : List (List (Int × Int))}
    {players : Nat} {scores : ScoreFn} (hm : BucketScoresMatch hashIdx buckets players scores)
    {k : Int} (hk0 : 0 ≤ k) (hk : k.toNat < players)
    (v' delta : Int) (hv' : v' = scores k.toNat + delta) :
    BucketScoresMatch hashIdx (bucketInsert hashIdx k v' buckets) players
      (updateScore scores k.toNat delta) := by
  obtain ⟨hwf, hassoc⟩ := hm
  have hi : hashIdx k < buckets.length := hwf.2.1 k hk0
  unfold bucketInsert; simp only [hi, ↓reduceDIte]
  let b := buckets[hashIdx k]'hi; let b' := assocInsert k v' b
  have hb_nd : NoDupKeys b := (hwf.2.2 (hashIdx k) hi).1
  have hwf' : BucketMapWF hashIdx (buckets.set (hashIdx k) b') := by
    refine ⟨by simp [hwf.1], fun k' hk' => by simp [hwf.2.1 k' hk'], fun j hj => ?_⟩
    by_cases hji : j = hashIdx k
    · subst hji; simp only [List.getElem_set_self]
      refine ⟨assocInsert_preserves_noDupKeys k v' hb_nd, fun kv hkv => ?_⟩
      rcases (mem_assocInsert_iff hb_nd).mp hkv with rfl | ⟨_, hkv_orig⟩
      · exact ⟨hk0, rfl⟩
      · exact (hwf.2.2 (hashIdx k) hi).2 kv hkv_orig
    · simp only [List.getElem_set_ne (fun h => hji h.symm)]; exact hwf.2.2 j (by simpa using hj)
  refine ⟨hwf', assocScoresMatch_of_mem_update hassoc hwf'.flatten_noDupKeys hk0 hk v' delta hv' ?_⟩
  intro kv
  rw [list_set_eq_take_cons_drop buckets hi b', List.flatten_append, List.flatten_cons]
  conv => rhs; arg 2; arg 2; rw [list_eq_take_cons_drop buckets hi, List.flatten_append, List.flatten_cons]
  dsimp only [b']
  simp only [List.mem_append, mem_assocInsert_iff hb_nd]
  constructor
  · rintro (hbefore | (rfl | ⟨hne, hb⟩) | hafter)
    · obtain ⟨j, hj, hj_lt, hkv_j⟩ := mem_take_flatten_bucket (Nat.le_of_lt hi) hbefore
      have hhash := ((hwf.2.2 j hj).2 kv hkv_j).2
      exact Or.inr ⟨fun h => by rw [h] at hhash; omega, Or.inl hbefore⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, Or.inr (Or.inl hb)⟩
    · obtain ⟨j, hj, hj_gt, hkv_j⟩ := mem_drop_flatten_bucket hafter
      have hhash := ((hwf.2.2 j hj).2 kv hkv_j).2
      exact Or.inr ⟨fun h => by rw [h] at hhash; omega, Or.inr (Or.inr hafter)⟩
  · rintro (rfl | ⟨hne, hbefore | hb | hafter⟩)
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inl hbefore
    · exact Or.inr (Or.inl (Or.inr ⟨hne, hb⟩))
    · exact Or.inr (Or.inr hafter)

theorem bucketScoresMatch_addDelta {hashIdx : Int → Nat} {buckets : List (List (Int × Int))}
    {players : Nat} {scores : ScoreFn} (hm : BucketScoresMatch hashIdx buckets players scores)
    {k : Int} (hk0 : 0 ≤ k) (hk : k.toNat < players) (delta : Int) :
    BucketScoresMatch hashIdx (bucketAddDelta hashIdx k delta buckets) players
      (updateScore scores k.toNat delta) := by
  have hi : hashIdx k < buckets.length := hm.1.2.1 k hk0
  have hget := bucketScoresMatch_getD hm hk0 hk
  unfold bucketGetD at hget; simp only [hi, ↓reduceDIte] at hget
  have heq : bucketAddDelta hashIdx k delta buckets =
      bucketInsert hashIdx k (assocGetD k (buckets[hashIdx k]'hi) + delta) buckets := by
    simp [bucketAddDelta, bucketInsert, hi, assocAddDelta]
  rw [heq]; exact bucketScoresMatch_insert hm hk0 hk _ delta (by rw [hget])

theorem bucketFoldMax_eq_assocFoldMax_flatten (buckets : List (List (Int × Int))) :
    bucketFoldMax buckets = assocFoldMax buckets.flatten := by
  unfold bucketFoldMax assocFoldMax
  suffices h : ∀ (bs : List (List (Int × Int))) (acc : Int),
      bs.foldl (fun a b => b.foldl (fun a2 kv => max a2 kv.2) a) acc =
        bs.flatten.foldl (fun a kv => max a kv.2) acc from h buckets 0
  intro bs acc; induction bs generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [List.flatten_cons, List.foldl_append, ih]

/-- **Main Bucketed Score-Map Equivalence**:
    Under `BucketScoresMatch hashIdx buckets players scores`, folding `max` across all buckets
    starting from `0` equals `maxScoreList scores (List.range players)`. -/
theorem bucketFoldMax_eq_maxScoreList {hashIdx : Int → Nat} {buckets : List (List (Int × Int))}
    {players : Nat} {scores : ScoreFn} (hm : BucketScoresMatch hashIdx buckets players scores) :
    bucketFoldMax buckets = maxScoreList scores (List.range players) := by
  rw [bucketFoldMax_eq_assocFoldMax_flatten]; exact assocFoldMax_eq_maxScoreList hm.2

theorem bucketFoldMax_take_zero (buckets : List (List (Int × Int))) :
    bucketFoldMax (buckets.take 0) = 0 := rfl
theorem bucketFoldMax_take_succ (buckets : List (List (Int × Int))) {i : Nat}
    (hi : i < buckets.length) :
    bucketFoldMax (buckets.take (i + 1)) =
      (buckets[i]'hi).foldl (fun acc kv => max acc kv.2) (bucketFoldMax (buckets.take i)) := by
  unfold bucketFoldMax
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem bucketFoldMax_take_length (buckets : List (List (Int × Int))) :
    bucketFoldMax (buckets.take buckets.length) = bucketFoldMax buckets := by simp

/-! ## Section 5: `Int`-Indexed Arithmetic & Outer-Loop Bridge Lemmas for `LLBC` `play` -/

theorem playSpec_ofNat (players last_points : Nat) :
    playSpec (players : Int) (last_points : Int) = marbleGameMaxScore players last_points := by
  simp [playSpec]
theorem int_emod_23_eq_zero_iff {m : Int} (hm : 0 ≤ m) : m % 23 = 0 ↔ m.toNat % 23 = 0 := by
  have hto : ((m.toNat : Nat) : Int) = m := Int.toNat_of_nonneg hm
  conv => lhs; rw [← hto]
  change ((m.toNat : Int) % ((23 : Nat) : Int) = 0) ↔ m.toNat % 23 = 0
  rw [← Int.natCast_emod]; omega
theorem int_next_player_bounds (cp : Int) {players : Int} (hp : 0 < players) :
    0 ≤ (cp + 1) % players ∧ (cp + 1) % players < players :=
  ⟨Int.emod_nonneg (cp + 1) (by omega), Int.emod_lt_of_pos (cp + 1) hp⟩
theorem int_next_player_toNat {cp players : Int} (hcp : 0 ≤ cp) (hp : 0 < players) :
    ((cp + 1) % players).toNat = (cp.toNat + 1) % players.toNat := by
  have hcp_eq : ((cp.toNat + 1 : Nat) : Int) = cp + 1 := by omega
  have hp_eq : ((players.toNat : Nat) : Int) = players := Int.toNat_of_nonneg (by omega)
  conv => lhs; rw [← hcp_eq, ← hp_eq, ← Int.natCast_emod]
  rfl
theorem runMarbleGame_unfold_step (players : Nat) (ring : List Int) (scores : ScoreFn)
    {marble player last_points : Nat} (hle : marble ≤ last_points) :
    runMarbleGame players ring scores marble player (last_points + 1 - marble) =
      let (ring', scores') := marbleStep players ring scores marble player
      runMarbleGame players ring' scores' (marble + 1) ((player + 1) % players)
        (last_points + 1 - (marble + 1)) := by
  have hrem : last_points + 1 - marble = (last_points + 1 - (marble + 1)) + 1 := by omega
  conv => lhs; rw [hrem]
  rfl
theorem runMarbleGame_done (players : Nat) (ring : List Int) (scores : ScoreFn)
    (last_points player : Nat) :
    runMarbleGame players ring scores (last_points + 1) player
      (last_points + 1 - (last_points + 1)) = (ring, scores) := by simp [runMarbleGame]

/-! ## Section 6: Canonical Advent of Code 2018 Day 09 Worked Examples -/

/-- Canonical AoC 2018 Day 09 worked example: `9` players, last marble `25` points → high score `32`. -/
theorem marbleGameMaxScore_9_25 : marbleGameMaxScore 9 25 = 32 := by decide
/-- `10` players, last marble `25` points → high score `32` (player `3` scores `23 + 9 = 32`). -/
theorem marbleGameMaxScore_10_25 : marbleGameMaxScore 10 25 = 32 := by decide
/-- `< 23` edge case: `9` players, last marble `22` points → no scoring round occurs, high score `0`. -/
theorem marbleGameMaxScore_9_22 : marbleGameMaxScore 9 22 = 0 := by decide
/-- First scoring threshold: `9` players, last marble `23` points → high score `32`. -/
theorem marbleGameMaxScore_9_23 : marbleGameMaxScore 9 23 = 32 := by decide
/-- `Int`-indexed `playSpec` worked example (`playSpec 9 25 = 32`). -/
theorem playSpec_9_25 : playSpec 9 25 = 32 := by decide

end LeanDev.LLBC.Aoc2018Day09
