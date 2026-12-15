import LeanDev.Examples.Aoc.IntArith

/-!
# Pure Mathematical Specification & Cache Invariants for Advent of Code 2024 Day 11 (`blink`)

Pure specification and loop/memoization-cache invariant library for AoC 2024 Day 11
(Plutonian Pebbles) over `LLBC`'s `Int` and `Vec` representations (`namespace LeanDev.LLBC.Aoc2024Day11`):

1. **Stone-Splitting Recurrence (`blinkSpec`)**:
   Exact `Nat` stone-count recurrence using `Nat.digits10Len` from `LeanDev.Examples.Aoc.IntArith`,
   positivity (`1 ≤ blinkSpec n i`), non-collision with the `-1` sentinel, and turnkey `Int`-indexed
   unfolding lemmas (`blinkSpec_int_zero`, `blinkSpec_int_stone_zero`, `blinkSpec_int_even`,
   `blinkSpec_int_odd`).
2. **Flat `fast_cache` (`List Int` of length `750000`, sentinel `-1`) Invariants**:
   Digit-length bound `lt_10000_of_digits10Len_lt_5`, flattened index bounds and injectivity
   (`fast_cache_idx_bounds`, `fast_cache_idx_inj`), `FastCacheValid`, initialization helpers
   (`FastCacheValid.replicate_neg_one`, `replicate_neg_one_push`), lookup (`FastCacheValid.lookup`),
   and update preservation (`FastCacheValid.set`).
3. **Bucketed `HashMap<(Int, Int), Int>` (`List (List ((Int × Int) × Int))`, `16` Buckets) Invariants**:
   `Key`, `Entry`, `pairHashBucket`, `Int` hash-bucket equivalence (`int_pair_bucket_eq`),
   `BucketValid` and `HashMapValid`, initialization helpers (`HashMapValid.empty`,
   `replicate_nil_push`), bucket lookup (`HashMapValid.mem_bucket`, `HashMapValid.getElem_bucket`),
   and overwrite/append preservation (`HashMapValid.set_entry`, `HashMapValid.push_entry`).
4. **Multi-Stone List Total & Worked Examples**:
   `blinkTotalSpec`, `blinkTotalIntSpec`, `Int`-indexed accumulation loop step/completion lemmas,
   and kernel-checked worked examples (`blinkSpec 125 6 = 7`, `blinkSpec 17 6 = 15`,
   `blinkTotalIntSpec [125, 17] 6 = 22`).
-/

namespace LeanDev.LLBC.Aoc2024Day11

/-! ## 1. Stone-Splitting Recurrence (`blinkSpec`) -/

/-- Pure mathematical recurrence for AoC 2024 Day 11 `blink`.
    Returns the number of stones produced from a single stone `n` after `i` blinks:
    - If `i = 0`, returns `1`.
    - If `n = 0`, the stone becomes `1`.
    - If `n` has an even number of base-10 digits `ndigits = Nat.digits10Len n`, it splits into
      `n / 10 ^ (ndigits / 2)` and `n % 10 ^ (ndigits / 2)`.
    - Otherwise, the stone is multiplied by `2024`. -/
def blinkSpec (n : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 =>
    if n = 0 then blinkSpec 1 i
    else
      let ndigits := Nat.digits10Len n
      if ndigits % 2 = 0 then
        let m := 10 ^ (ndigits / 2)
        blinkSpec (n / m) i + blinkSpec (n % m) i
      else
        blinkSpec (n * 2024) i

@[simp]
theorem blinkSpec_zero (n : Nat) : blinkSpec n 0 = 1 := rfl

@[simp]
theorem blinkSpec_succ_zero (i : Nat) : blinkSpec 0 (i + 1) = blinkSpec 1 i := rfl

theorem blinkSpec_succ_even {n : Nat} (i : Nat) (hn : n ≠ 0)
    (heven : Nat.digits10Len n % 2 = 0) :
    blinkSpec n (i + 1) =
      blinkSpec (n / 10 ^ (Nat.digits10Len n / 2)) i +
        blinkSpec (n % 10 ^ (Nat.digits10Len n / 2)) i := by
  simp [blinkSpec, hn, heven]

theorem blinkSpec_succ_odd {n : Nat} (i : Nat) (hn : n ≠ 0)
    (hodd : Nat.digits10Len n % 2 ≠ 0) :
    blinkSpec n (i + 1) = blinkSpec (n * 2024) i := by
  simp [blinkSpec, hn, hodd]

/-- Every stone produces at least `1` stone after any number of blinks. -/
theorem blinkSpec_pos (n i : Nat) : 1 ≤ blinkSpec n i := by
  induction i generalizing n with
  | zero => simp [blinkSpec]
  | succ i ih =>
    dsimp only [blinkSpec]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact ih 1
    · simp only [hn, ↓reduceIte]
      by_cases heven : Nat.digits10Len n % 2 = 0
      · simp only [heven, ↓reduceIte]
        have h1 := ih (n / 10 ^ (Nat.digits10Len n / 2))
        have h2 := ih (n % 10 ^ (Nat.digits10Len n / 2))
        omega
      · simp only [heven, ↓reduceIte]
        exact ih (n * 2024)

theorem blinkSpec_int_pos (n i : Nat) : (1 : Int) ≤ (blinkSpec n i : Int) := by
  have := blinkSpec_pos n i
  omega

theorem blinkSpec_int_nonneg (n i : Nat) : (0 : Int) ≤ (blinkSpec n i : Int) := by
  have := blinkSpec_pos n i
  omega

/-- Because `1 ≤ blinkSpec n i`, `(blinkSpec n i : Int)` never collides with the `-1` sentinel
    used for uninitialized slots in `fast_cache`. -/
theorem blinkSpec_ne_neg_one (n i : Nat) : (blinkSpec n i : Int) ≠ -1 := by
  have := blinkSpec_pos n i
  omega

/-! ### `Int`-Indexed Unfolding & Arithmetic Side-Condition Helpers -/

theorem toNat_sub_one_lt {i : Int} (hi : 0 < i) : (i - 1).toNat < i.toNat := by
  omega

theorem toNat_eq_succ_sub_one {i : Int} (hi : 0 < i) : i.toNat = (i - 1).toNat + 1 := by
  omega

theorem digits10Len_int_nonneg_bounds {n d : Int}
    (hd : d = (Nat.digits10Len n.toNat : Int)) :
    1 ≤ d ∧ 0 ≤ d ∧ 0 ≤ d / 2 := by
  have hpos : 1 ≤ Nat.digits10Len n.toNat := Nat.digits10Len_pos n.toNat
  omega

/-- Base case `i = 0` for `Int`-indexed `blink`. -/
theorem blinkSpec_int_zero {n i : Int} (hi : i = 0) :
    (blinkSpec n.toNat i.toNat : Int) = 1 := by
  subst hi
  rfl

/-- Zero-stone step (`0 < i` and `n = 0`) for `Int`-indexed `blink`. -/
theorem blinkSpec_int_stone_zero {n i : Int} (hi : 0 < i) (hn : n = 0) :
    (blinkSpec n.toNat i.toNat : Int) = (blinkSpec 1 (i - 1).toNat : Int) := by
  subst hn
  have hi_eq : i.toNat = (i - 1).toNat + 1 := by omega
  rw [hi_eq]
  rfl

/-- Even-digit splitting step (`0 < i`, `0 < n`, `d % 2 = 0`, `m = 10 ^ (d / 2)`)
    for `Int`-indexed `blink`, discharging both the arithmetic preconditions for
    `int_div_mod(n, m)` / recursive `blink` calls and the exact `blinkSpec` recurrence equation. -/
theorem blinkSpec_int_even {n i d m : Int}
    (hi : 0 < i) (hn : 0 < n)
    (hd : d = (Nat.digits10Len n.toNat : Int))
    (heven : d % 2 = 0)
    (hm : m = (10 ^ (d / 2).toNat : Int)) :
    1 ≤ m ∧
      0 ≤ n / m ∧
      0 ≤ n % m ∧
      (blinkSpec n.toNat i.toNat : Int) =
        (blinkSpec (n / m).toNat (i - 1).toNat : Int) +
          (blinkSpec (n % m).toNat (i - 1).toNat : Int) := by
  let nd : Nat := Nat.digits10Len n.toNat
  let mNat : Nat := 10 ^ (nd / 2)
  have hd_eq : d = (nd : Int) := hd
  have hhalf_eq : (d / 2).toNat = nd / 2 := by omega
  have hm_pow : m = (10 : Int) ^ (nd / 2) := by
    rw [hm, hhalf_eq]
  have hm_cast : m = (mNat : Int) := by
    rw [hm_pow, Aoc.IntArith.int_pow10_eq_nat_pow10]
  have hm_pos : 1 ≤ m := by
    have hp : (0 : Int) < (10 : Int) ^ (nd / 2) := Aoc.IntArith.int_pow10_pos (nd / 2)
    omega
  have hdiv_nonneg : 0 ≤ n / m := Int.ediv_nonneg (by omega) (by omega)
  have hmod_nonneg : 0 ≤ n % m := Int.emod_nonneg n (by omega)
  have hn_cast : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
  have hdiv_toNat : (n / m).toNat = n.toNat / mNat := by
    calc
      (n / m).toNat = ((n.toNat : Int) / (mNat : Int)).toNat := by rw [hn_cast, hm_cast]
      _ = n.toNat / mNat := by rw [← Int.natCast_ediv, Int.toNat_natCast]
  have hmod_toNat : (n % m).toNat = n.toNat % mNat := by
    calc
      (n % m).toNat = ((n.toNat : Int) % (mNat : Int)).toNat := by rw [hn_cast, hm_cast]
      _ = n.toNat % mNat := by rw [← Int.natCast_emod, Int.toNat_natCast]
  have hi_eq : i.toNat = (i - 1).toNat + 1 := by omega
  have hn_ne : n.toNat ≠ 0 := by omega
  have hnd_even : nd % 2 = 0 := by omega
  refine ⟨hm_pos, hdiv_nonneg, hmod_nonneg, ?_⟩
  rw [hi_eq, hdiv_toNat, hmod_toNat, blinkSpec_succ_even (i - 1).toNat hn_ne hnd_even]
  exact Int.natCast_add _ _

/-- Odd-digit multiplication step (`0 < i`, `0 < n`, `d % 2 ≠ 0`) for `Int`-indexed `blink`. -/
theorem blinkSpec_int_odd {n i d : Int}
    (hi : 0 < i) (hn : 0 < n)
    (hd : d = (Nat.digits10Len n.toNat : Int))
    (hodd : d % 2 ≠ 0) :
    0 ≤ n * 2024 ∧
      (blinkSpec n.toNat i.toNat : Int) =
        (blinkSpec (n * 2024).toNat (i - 1).toNat : Int) := by
  have hmul_nonneg : 0 ≤ n * 2024 := by omega
  have hi_eq : i.toNat = (i - 1).toNat + 1 := by omega
  have hn_ne : n.toNat ≠ 0 := by omega
  have hnd_odd : Nat.digits10Len n.toNat % 2 ≠ 0 := by omega
  have hmul_toNat : (n * 2024).toNat = n.toNat * 2024 := by omega
  refine ⟨hmul_nonneg, ?_⟩
  rw [hi_eq, hmul_toNat, blinkSpec_succ_odd (i - 1).toNat hn_ne hnd_odd]

/-! ## 2. Digit-Bound & Flat `fast_cache` (`List Int` of Size `750000`, Sentinel `-1`) Invariants -/

private theorem pow10_mono {a b : Nat} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    omega

/-- Any natural number with fewer than `5` base-10 digits is strictly less than `10000`. -/
theorem lt_10000_of_digits10Len_lt_5 (n : Nat) (h : Nat.digits10Len n < 5) : n < 10000 := by
  have h1 : n < 10 ^ Nat.digits10Len n := Nat.lt_pow10_digits10Len n
  have h2 : 10 ^ Nat.digits10Len n ≤ 10 ^ 4 := pow10_mono (by omega)
  omega

theorem int_lt_10000_of_digits10Len_lt_5 {n : Int}
    (h : (Nat.digits10Len n.toNat : Int) < 5) :
    n < 10000 ∧ n.toNat < 10000 := by
  have hnat : n.toNat < 10000 := lt_10000_of_digits10Len_lt_5 n.toNat (by omega)
  exact ⟨by omega, hnat⟩

/-- `Nat` index bound for `fast_cache`: for `n < 10000` and `1 ≤ i ≤ 75`,
    `n * 75 + i - 1 < 750000`. -/
theorem fast_cache_idx_lt (n i : Nat) (hn : n < 10000) (hi1 : 1 ≤ i) (hi2 : i ≤ 75) :
    n * 75 + i - 1 < 750000 := by
  omega

/-- `Nat` version of `fast_cache_idx_bounds` from `Nat.digits10Len n < 5` and `1 ≤ i ≤ 75`. -/
theorem fast_cache_idx_nat_bounds (n i : Nat)
    (hd : Nat.digits10Len n < 5) (hi1 : 1 ≤ i) (hi2 : i ≤ 75) :
    n < 10000 ∧ n * 75 + i - 1 < 750000 := by
  have hn : n < 10000 := lt_10000_of_digits10Len_lt_5 n hd
  exact ⟨hn, fast_cache_idx_lt n i hn hi1 hi2⟩

/-- `Int` version of `fast_cache_idx_bounds`: for `0 < n`, `(Nat.digits10Len n.toNat : Int) < 5`,
    and `1 ≤ i ≤ 75`, the flattened `Int` index `n * 75 + i - 1` lies in `[0, 750000)` and its
    `.toNat` agrees with `n.toNat * 75 + i.toNat - 1`. -/
theorem fast_cache_idx_bounds {n i : Int}
    (hn : 0 < n) (hd : (Nat.digits10Len n.toNat : Int) < 5)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 75) :
    0 ≤ n * 75 + i - 1 ∧
      (n * 75 + i - 1).toNat < 750000 ∧
      (n * 75 + i - 1).toNat = n.toNat * 75 + i.toNat - 1 := by
  have hn_lt : n.toNat < 10000 := lt_10000_of_digits10Len_lt_5 n.toNat (by omega)
  omega

/-- The flattened index `(n, i) ↦ n * 75 + i - 1` is injective on `1 ≤ i ≤ 75`. -/
theorem fast_cache_idx_inj (n₁ i₁ n₂ i₂ : Nat)
    (hi1a : 1 ≤ i₁) (hi1b : i₁ ≤ 75) (hi2a : 1 ≤ i₂) (hi2b : i₂ ≤ 75)
    (heq : n₁ * 75 + i₁ - 1 = n₂ * 75 + i₂ - 1) :
    n₁ = n₂ ∧ i₁ = i₂ := by
  omega

/-- Representation invariant for the flat `Vec<Int>` `fast_cache` of length `750000`
    initialized with `-1`: every non-`-1` entry at `(n, i)` with `n < 10000` and `1 ≤ i ≤ 75`
    equals `(blinkSpec n i : Int)`. -/
def FastCacheValid (fc : List Int) : Prop :=
  fc.length = 750000 ∧
  ∀ (n i : Nat), n < 10000 → 1 ≤ i → i ≤ 75 →
    let v := fc.getD (n * 75 + i - 1) (-1)
    v ≠ -1 → v = (blinkSpec n i : Int)

theorem FastCacheValid.length {fc : List Int} (hfc : FastCacheValid fc) :
    fc.length = 750000 :=
  hfc.1

/-- Initialization loop push helper: appending `-1` extends `List.replicate k (-1)` to `k + 1`. -/
theorem replicate_neg_one_push (k : Nat) :
    List.replicate k (-1 : Int) ++ [-1] = List.replicate (k + 1) (-1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, ih]

/-- A vector of `750000` copies of `-1` satisfies `FastCacheValid`. -/
theorem FastCacheValid.replicate_neg_one :
    FastCacheValid (List.replicate 750000 (-1)) := by
  refine ⟨List.length_replicate, ?_⟩
  intro n i hn hi1 hi2 v hv
  have hlt : n * 75 + i - 1 < 750000 := fast_cache_idx_lt n i hn hi1 hi2
  have hv_eq : v = -1 := by
    dsimp only [v, List.getD]
    rw [List.getElem?_replicate]
    simp [hlt]
  exact absurd hv_eq hv

/-- Turnkey `Int`-indexed initialization loop step for building `List.replicate 750000 (-1)`. -/
theorem fast_cache_init_step {fc : List Int} {k : Int}
    (hk0 : 0 ≤ k) (hk_lt : k < 750000)
    (hinv : fc = List.replicate k.toNat (-1)) :
    0 ≤ k + 1 ∧ k + 1 ≤ 750000 ∧ fc ++ [-1] = List.replicate (k + 1).toNat (-1) := by
  have hto : (k + 1).toNat = k.toNat + 1 := by omega
  refine ⟨by omega, by omega, ?_⟩
  rw [hinv, hto, replicate_neg_one_push]

/-- Turnkey `Int`-indexed initialization loop exit establishing `FastCacheValid`. -/
theorem fast_cache_init_done {fc : List Int} {k : Int}
    (hk_le : k ≤ 750000) (hk_ge : 750000 ≤ k)
    (hinv : fc = List.replicate k.toNat (-1)) :
    FastCacheValid fc := by
  have hk : k.toNat = 750000 := by omega
  rw [hinv, hk]
  exact FastCacheValid.replicate_neg_one

theorem FastCacheValid.idx_lt {fc : List Int} {n i : Int} {idx : Nat}
    (hfc : FastCacheValid fc) (hn : 0 < n)
    (hd : (Nat.digits10Len n.toNat : Int) < 5)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 75)
    (hidx : idx = (n * 75 + i - 1).toNat) :
    idx < fc.length := by
  have ⟨_, hlt, _⟩ := fast_cache_idx_bounds hn hd hi1 hi2
  rw [hfc.length, hidx]
  exact hlt

/-- Lookup soundness for `fast_cache`: under `FastCacheValid fc`, `idx = (n * 75 + i - 1).toNat`
    is in bounds (`idx < fc.length`), and any cached value `fc[idx] ≠ -1` equals
    `(blinkSpec n.toNat i.toNat : Int)`. -/
theorem FastCacheValid.lookup {fc : List Int} {n i : Int} {idx : Nat}
    (hfc : FastCacheValid fc) (hn : 0 < n)
    (hd : (Nat.digits10Len n.toNat : Int) < 5)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 75)
    (hidx : idx = (n * 75 + i - 1).toNat) :
    idx < fc.length ∧
      (fc[idx]'(hfc.idx_lt hn hd hi1 hi2 hidx) ≠ -1 →
        fc[idx]'(hfc.idx_lt hn hd hi1 hi2 hidx) = (blinkSpec n.toNat i.toNat : Int)) := by
  have hlt : idx < fc.length := hfc.idx_lt hn hd hi1 hi2 hidx
  refine ⟨hlt, fun hne => ?_⟩
  have ⟨_, _, hidx_eq⟩ := fast_cache_idx_bounds hn hd hi1 hi2
  have hn_lt : n.toNat < 10000 := lt_10000_of_digits10Len_lt_5 n.toNat (by omega)
  have hi1_nat : 1 ≤ i.toNat := by omega
  have hi2_nat : i.toNat ≤ 75 := by omega
  have hspec := hfc.2 n.toNat i.toNat hn_lt hi1_nat hi2_nat
  have hgetD : fc.getD (n.toNat * 75 + i.toNat - 1) (-1) = fc[idx]'hlt := by
    have hidx' : n.toNat * 75 + i.toNat - 1 = idx := by omega
    simp only [hidx', List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  dsimp only at hspec
  rw [hgetD] at hspec
  exact hspec hne

theorem FastCacheValid.getElem?_eq {fc : List Int} {n i : Int} {idx : Nat}
    (hfc : FastCacheValid fc) (hn : 0 < n)
    (hd : (Nat.digits10Len n.toNat : Int) < 5)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 75)
    (hidx : idx = (n * 75 + i - 1).toNat) :
    fc[idx]? = some (fc[idx]'(hfc.idx_lt hn hd hi1 hi2 hidx)) :=
  List.getElem?_eq_getElem (hfc.idx_lt hn hd hi1 hi2 hidx)

/-- `Nat`-indexed update preservation for `FastCacheValid`. -/
theorem FastCacheValid.set_nat {fc : List Int} {n i idx : Nat} {s : Int}
    (hfc : FastCacheValid fc) (hn : n < 10000)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 75)
    (hidx : idx = n * 75 + i - 1)
    (hs : s = (blinkSpec n i : Int)) :
    FastCacheValid (fc.set idx s) := by
  refine ⟨by rw [List.length_set, hfc.length], ?_⟩
  intro n' i' hn' hi1' hi2' v hv
  have hidx_lt : idx < fc.length := by
    rw [hfc.length, hidx]
    exact fast_cache_idx_lt n i hn hi1 hi2
  let j := n' * 75 + i' - 1
  by_cases heq : idx = j
  · have hinj : n = n' ∧ i = i' :=
      fast_cache_idx_inj n i n' i' hi1 hi2 hi1' hi2' (by omega)
    rcases hinj with ⟨rfl, rfl⟩
    have hv_eq : v = s := by
      dsimp only [v, List.getD]
      change ((fc.set idx s)[j]?).getD (-1) = s
      rw [← heq, List.getElem?_set_self hidx_lt]
      rfl
    rw [hv_eq, hs]
  · have hv_eq : v = fc.getD j (-1) := by
      dsimp only [v, List.getD]
      change ((fc.set idx s)[j]?).getD (-1) = (fc[j]?).getD (-1)
      rw [List.getElem?_set_ne heq]
    rw [hv_eq] at hv ⊢
    exact hfc.2 n' i' hn' hi1' hi2' hv

/-- `Int`-indexed update preservation for `FastCacheValid`: storing
    `s = (blinkSpec n.toNat i.toNat : Int)` at `idx = (n * 75 + i - 1).toNat` preserves
    `FastCacheValid`. -/
theorem FastCacheValid.set {fc : List Int} {n i s : Int} {idx : Nat}
    (hfc : FastCacheValid fc) (hn : 0 < n)
    (hd : (Nat.digits10Len n.toNat : Int) < 5)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 75)
    (hidx : idx = (n * 75 + i - 1).toNat)
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    FastCacheValid (fc.set idx s) := by
  have ⟨_, _, hidx_eq⟩ := fast_cache_idx_bounds hn hd hi1 hi2
  have hn_lt : n.toNat < 10000 := lt_10000_of_digits10Len_lt_5 n.toNat (by omega)
  exact hfc.set_nat hn_lt (by omega) (by omega) (by omega) hs

/-! ## 3. Bucketed `HashMap<(Int, Int), Int>` (`16` Buckets) Invariants -/

/-- Memoization key `(stone, remaining_blinks)`. -/
abbrev Key : Type := Int × Int

/-- Bucket entry `((stone, remaining_blinks), count)`. -/
abbrev Entry : Type := Key × Int

/-- Pure bucket hash function `((|k.1| * 131 + |k.2|) % 16)` into `0..16`. -/
def pairHashBucket (k : Key) : Nat :=
  (k.1.natAbs * 131 + k.2.natAbs) % 16

theorem pairHashBucket_lt (k : Key) : pairHashBucket k < 16 := by
  unfold pairHashBucket
  omega

/-- For non-negative keys `0 ≤ k.1` and `0 ≤ k.2`, the `Int` bucket formula
    `((k.1 * 131 + k.2) % 16).toNat` agrees with `(k.1.toNat * 131 + k.2.toNat) % 16`. -/
theorem int_pair_bucket_eq {k : Key} (hk1 : 0 ≤ k.1) (hk2 : 0 ≤ k.2) :
    ((k.1 * 131 + k.2) % 16).toNat = (k.1.toNat * 131 + k.2.toNat) % 16 := by
  omega

/-- For non-negative keys `0 ≤ k.1` and `0 ≤ k.2`, `((k.1 * 131 + k.2) % 16).toNat`
    equals `pairHashBucket k`. -/
theorem int_pair_bucket_eq_pairHashBucket {k : Key} (hk1 : 0 ≤ k.1) (hk2 : 0 ≤ k.2) :
    ((k.1 * 131 + k.2) % 16).toNat = pairHashBucket k := by
  unfold pairHashBucket
  omega

/-- Turnkey non-negativity and `< 16` bounds for computing `b = int_mod(k.1 * 131 + k.2, 16)`
    on non-negative keys `0 ≤ k.1` and `0 ≤ k.2`. -/
theorem int_pair_hash_bounds {k : Key} (hk1 : 0 ≤ k.1) (hk2 : 0 ≤ k.2) :
    0 ≤ k.1 * 131 + k.2 ∧
      0 ≤ (k.1 * 131 + k.2) % 16 ∧
      (k.1 * 131 + k.2) % 16 < 16 ∧
      ((k.1 * 131 + k.2) % 16).toNat < 16 := by
  omega

/-- Single-bucket validity predicate: every stored entry `((n, i), v)` has `0 ≤ n`, `0 ≤ i`,
    and `v = (blinkSpec n.toNat i.toNat : Int)`. -/
def BucketValid (bucket : List Entry) : Prop :=
  ∀ e ∈ bucket, 0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ e.2 = (blinkSpec e.1.1.toNat e.1.2.toNat : Int)

theorem BucketValid.nil : BucketValid [] := by
  intro _ h
  cases h

theorem BucketValid.mem {bucket : List Entry} (hB : BucketValid bucket)
    {e : Entry} (he : e ∈ bucket) :
    0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ e.2 = (blinkSpec e.1.1.toNat e.1.2.toNat : Int) :=
  hB e he

theorem BucketValid.getElem {bucket : List Entry} (hB : BucketValid bucket)
    {idx : Nat} (hidx : idx < bucket.length)
    {n i : Int} (hkey : bucket[idx].1 = (n, i)) :
    bucket[idx].2 = (blinkSpec n.toNat i.toNat : Int) := by
  have ⟨_, _, hval⟩ := hB bucket[idx] (List.getElem_mem hidx)
  have h1 : bucket[idx].1.1 = n := by rw [hkey]
  have h2 : bucket[idx].1.2 = i := by rw [hkey]
  rw [h1, h2] at hval
  exact hval

theorem BucketValid.getElem_fst_snd {bucket : List Entry} (hB : BucketValid bucket)
    {idx : Nat} (hidx : idx < bucket.length)
    {n i : Int} (hk1 : bucket[idx].1.1 = n) (hk2 : bucket[idx].1.2 = i) :
    bucket[idx].2 = (blinkSpec n.toNat i.toNat : Int) :=
  hB.getElem hidx (Prod.ext hk1 hk2)

theorem BucketValid.set_entry {bucket : List Entry} (hB : BucketValid bucket)
    (idx : Nat) {n i s : Int} (hn : 0 ≤ n) (hi : 0 ≤ i)
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    BucketValid (bucket.set idx ((n, i), s)) := by
  intro e he
  rcases List.mem_or_eq_of_mem_set he with hmem | rfl
  · exact hB e hmem
  · exact ⟨hn, hi, hs⟩

theorem BucketValid.push_entry {bucket : List Entry} (hB : BucketValid bucket)
    {n i s : Int} (hn : 0 ≤ n) (hi : 0 ≤ i)
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    BucketValid (bucket ++ [((n, i), s)]) := by
  intro e he
  rw [List.mem_append, List.mem_singleton] at he
  rcases he with hmem | rfl
  · exact hB e hmem
  · exact ⟨hn, hi, hs⟩

/-- Representation invariant for the 16-bucket `HashMap<(Int, Int), Int>`:
    there are `16` buckets and every entry in every bucket has non-negative key `(n, i)`
    and value `(blinkSpec n.toNat i.toNat : Int)`. -/
def HashMapValid (buckets : List (List Entry)) : Prop :=
  buckets.length = 16 ∧
  ∀ b (hb : b < buckets.length) e, e ∈ buckets[b] →
    0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ e.2 = (blinkSpec e.1.1.toNat e.1.2.toNat : Int)

theorem HashMapValid.length {buckets : List (List Entry)} (hm : HashMapValid buckets) :
    buckets.length = 16 :=
  hm.1

theorem HashMapValid.bucket_lt {buckets : List (List Entry)} (hm : HashMapValid buckets)
    {b : Nat} (hb : b < 16) :
    b < buckets.length := by
  rw [hm.length]
  exact hb

theorem HashMapValid.bucketValid {buckets : List (List Entry)} (hm : HashMapValid buckets)
    {b : Nat} (hb : b < buckets.length) :
    BucketValid buckets[b] :=
  fun e he => hm.2 b hb e he

/-- Initialization loop push helper: appending `[]` extends `List.replicate k []` to `k + 1`. -/
theorem replicate_nil_push (k : Nat) :
    List.replicate k ([] : List Entry) ++ [[]] = List.replicate (k + 1) [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, ih]

/-- An empty 16-bucket table `List.replicate 16 []` satisfies `HashMapValid`. -/
theorem HashMapValid.empty : HashMapValid (List.replicate 16 []) := by
  refine ⟨List.length_replicate, ?_⟩
  intro b hb e he
  rw [List.getElem_replicate] at he
  cases he

/-- Turnkey `Int`-indexed initialization loop step for building `List.replicate 16 []`. -/
theorem hashmap_init_step {buckets : List (List Entry)} {b : Int}
    (hb0 : 0 ≤ b) (hb_lt : b < 16)
    (hinv : buckets = List.replicate b.toNat []) :
    0 ≤ b + 1 ∧ b + 1 ≤ 16 ∧ buckets ++ [[]] = List.replicate (b + 1).toNat [] := by
  have hto : (b + 1).toNat = b.toNat + 1 := by omega
  refine ⟨by omega, by omega, ?_⟩
  rw [hinv, hto, replicate_nil_push]

/-- Turnkey `Int`-indexed initialization loop exit establishing `HashMapValid`. -/
theorem hashmap_init_done {buckets : List (List Entry)} {b : Int}
    (hb_le : b ≤ 16) (hb_ge : 16 ≤ b)
    (hinv : buckets = List.replicate b.toNat []) :
    HashMapValid buckets := by
  have hb : b.toNat = 16 := by omega
  rw [hinv, hb]
  exact HashMapValid.empty

/-- Any entry `e ∈ buckets[b]` satisfies the `blinkSpec` value invariant. -/
theorem HashMapValid.mem_bucket {buckets : List (List Entry)}
    (hm : HashMapValid buckets) {b : Nat} (hb : b < buckets.length)
    {e : Entry} (he : e ∈ buckets[b]) :
    0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ e.2 = (blinkSpec e.1.1.toNat e.1.2.toNat : Int) :=
  hm.2 b hb e he

/-- Indexed bucket lookup soundness: if `buckets[b][idx].1 = (n, i)`, then
    `buckets[b][idx].2 = (blinkSpec n.toNat i.toNat : Int)`. -/
theorem HashMapValid.getElem_bucket {buckets : List (List Entry)}
    (hm : HashMapValid buckets) {b idx : Nat}
    (hb : b < buckets.length) (hidx : idx < buckets[b].length)
    {n i : Int} (hkey : buckets[b][idx].1 = (n, i)) :
    buckets[b][idx].2 = (blinkSpec n.toNat i.toNat : Int) :=
  (hm.bucketValid hb).getElem hidx hkey

/-- Coordinate-split variant of `HashMapValid.getElem_bucket` directly matching `LLBC`
    scalar comparisons `entry.1.1 = n` and `entry.1.2 = i`. -/
theorem HashMapValid.getElem_bucket_fst_snd {buckets : List (List Entry)}
    (hm : HashMapValid buckets) {b idx : Nat}
    (hb : b < buckets.length) (hidx : idx < buckets[b].length)
    {n i : Int} (hk1 : buckets[b][idx].1.1 = n) (hk2 : buckets[b][idx].1.2 = i) :
    buckets[b][idx].2 = (blinkSpec n.toNat i.toNat : Int) :=
  (hm.bucketValid hb).getElem_fst_snd hidx hk1 hk2

theorem HashMapValid.getElem?_bucket {buckets : List (List Entry)}
    (hm : HashMapValid buckets) {b : Nat} (hb : b < 16) :
    buckets[b]? = some (buckets[b]'(hm.bucket_lt hb)) :=
  List.getElem?_eq_getElem (hm.bucket_lt hb)

/-- Replacing bucket `b` with any `BucketValid` list `bucket'` preserves `HashMapValid`. -/
theorem HashMapValid.set_bucket {buckets : List (List Entry)}
    (hm : HashMapValid buckets) (b : Nat) {bucket' : List Entry}
    (hB : BucketValid bucket') :
    HashMapValid (buckets.set b bucket') := by
  refine ⟨by rw [List.length_set, hm.length], ?_⟩
  intro b' hb' e he
  by_cases heq : b = b'
  · subst heq
    rw [List.getElem_set_self hb'] at he
    exact hB e he
  · rw [List.getElem_set_ne heq] at he
    rw [List.length_set] at hb'
    exact hm.2 b' hb' e he

/-- Overwriting `buckets[b]` at `idx` with `((n, i), s)` where `0 ≤ n`, `0 ≤ i`, and
    `s = (blinkSpec n.toNat i.toNat : Int)` preserves `HashMapValid`. -/
theorem HashMapValid.set_entry {buckets : List (List Entry)}
    (hm : HashMapValid buckets) {b idx : Nat} (hb : b < buckets.length)
    {n i s : Int} (hn : 0 ≤ n) (hi : 0 ≤ i)
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    HashMapValid (buckets.set b (buckets[b].set idx ((n, i), s))) :=
  hm.set_bucket b ((hm.bucketValid hb).set_entry idx hn hi hs)

/-- Appending `((n, i), s)` to `buckets[b]` where `0 ≤ n`, `0 ≤ i`, and
    `s = (blinkSpec n.toNat i.toNat : Int)` preserves `HashMapValid`. -/
theorem HashMapValid.push_entry {buckets : List (List Entry)}
    (hm : HashMapValid buckets) {b : Nat} (hb : b < buckets.length)
    {n i s : Int} (hn : 0 ≤ n) (hi : 0 ≤ i)
    (hs : s = (blinkSpec n.toNat i.toNat : Int)) :
    HashMapValid (buckets.set b (buckets[b] ++ [((n, i), s)])) :=
  hm.set_bucket b ((hm.bucketValid hb).push_entry hn hi hs)

/-! ## 4. Multi-Stone List Total (`blinkTotalSpec`, `blinkTotalIntSpec`) & Loop Lemmas -/

/-- Total number of stones produced across all initial stones in `stones : List Nat`
    after `blinks : Nat` blinks. -/
def blinkTotalSpec (stones : List Nat) (blinks : Nat) : Nat :=
  (stones.map (fun s => blinkSpec s blinks)).sum

@[simp]
theorem blinkTotalSpec_nil (blinks : Nat) : blinkTotalSpec [] blinks = 0 := rfl

@[simp]
theorem blinkTotalSpec_cons (s : Nat) (ss : List Nat) (blinks : Nat) :
    blinkTotalSpec (s :: ss) blinks = blinkSpec s blinks + blinkTotalSpec ss blinks := by
  simp [blinkTotalSpec]

theorem blinkTotalSpec_append (xs ys : List Nat) (blinks : Nat) :
    blinkTotalSpec (xs ++ ys) blinks = blinkTotalSpec xs blinks + blinkTotalSpec ys blinks := by
  simp [blinkTotalSpec, List.map_append, List.sum_append]

@[simp]
theorem blinkTotalSpec_take_zero (stones : List Nat) (blinks : Nat) :
    blinkTotalSpec (stones.take 0) blinks = 0 := rfl

theorem blinkTotalSpec_take_succ (stones : List Nat) (blinks : Nat)
    {idx : Nat} (hidx : idx < stones.length) :
    blinkTotalSpec (stones.take (idx + 1)) blinks =
      blinkTotalSpec (stones.take idx) blinks + blinkSpec stones[idx] blinks := by
  rw [List.take_add_one, List.getElem?_eq_getElem hidx, Option.toList_some,
    blinkTotalSpec_append]
  simp [blinkTotalSpec]

theorem blinkTotalSpec_take_length (stones : List Nat) (blinks : Nat) :
    blinkTotalSpec (stones.take stones.length) blinks = blinkTotalSpec stones blinks := by
  simp

/-- `Int`-list bridge for `blinkTotalSpec`, matching `LLBC`'s `Vec<Int>` input list and
    `blinks : Int` parameter. -/
def blinkTotalIntSpec (stones : List Int) (blinks : Int) : Int :=
  (blinkTotalSpec (stones.map Int.toNat) blinks.toNat : Int)

@[simp]
theorem blinkTotalIntSpec_nil (blinks : Int) : blinkTotalIntSpec [] blinks = 0 := rfl

@[simp]
theorem blinkTotalIntSpec_cons (s : Int) (ss : List Int) (blinks : Int) :
    blinkTotalIntSpec (s :: ss) blinks =
      (blinkSpec s.toNat blinks.toNat : Int) + blinkTotalIntSpec ss blinks := by
  simp [blinkTotalIntSpec, Int.natCast_add]

theorem blinkTotalIntSpec_append (xs ys : List Int) (blinks : Int) :
    blinkTotalIntSpec (xs ++ ys) blinks =
      blinkTotalIntSpec xs blinks + blinkTotalIntSpec ys blinks := by
  simp [blinkTotalIntSpec, List.map_append, blinkTotalSpec_append, Int.natCast_add]

theorem blinkTotalIntSpec_eq_sum_map (stones : List Int) (blinks : Int) :
    blinkTotalIntSpec stones blinks =
      (stones.map (fun s => (blinkSpec s.toNat blinks.toNat : Int))).sum := by
  induction stones with
  | nil => rfl
  | cons s ss ih =>
    simp [blinkTotalIntSpec_cons, ih]

theorem blinkTotalIntSpec_nonneg (stones : List Int) (blinks : Int) :
    0 ≤ blinkTotalIntSpec stones blinks :=
  Int.natCast_nonneg _

@[simp]
theorem blinkTotalIntSpec_take_zero (stones : List Int) (blinks : Int) :
    blinkTotalIntSpec (stones.take 0) blinks = 0 := rfl

theorem blinkTotalIntSpec_take_succ (stones : List Int) (blinks : Int)
    {idx : Nat} (hidx : idx < stones.length) :
    blinkTotalIntSpec (stones.take (idx + 1)) blinks =
      blinkTotalIntSpec (stones.take idx) blinks +
        (blinkSpec stones[idx].toNat blinks.toNat : Int) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hidx, Option.toList_some,
    blinkTotalIntSpec_append]
  simp [blinkTotalIntSpec]

theorem stones_getElem_nonneg {stones : List Int}
    (hnonneg : ∀ s ∈ stones, 0 ≤ s) {idx : Int}
    (hidx0 : 0 ≤ idx) (hidx_lt : idx < (stones.length : Int)) :
    0 ≤ stones[idx.toNat]'(by omega) :=
  hnonneg _ (List.getElem_mem (by omega))

/-- Turnkey `Int`-indexed accumulation loop step for summing
    `total += blink(stones[idx], blinks, &mut cache, &mut fast_cache)` across `0 ≤ idx < stones.length`. -/
theorem blinkTotalIntSpec_loop_step (stones : List Int) (blinks : Int)
    {idx total c : Int}
    (hidx0 : 0 ≤ idx) (hidx_lt : idx < (stones.length : Int))
    (htotal : total = blinkTotalIntSpec (stones.take idx.toNat) blinks)
    (hc : c = (blinkSpec (stones[idx.toNat]'(by omega)).toNat blinks.toNat : Int)) :
    0 ≤ idx + 1 ∧
      idx + 1 ≤ (stones.length : Int) ∧
      total + c = blinkTotalIntSpec (stones.take (idx + 1).toNat) blinks := by
  have hlt_nat : idx.toNat < stones.length := by omega
  have hto : (idx + 1).toNat = idx.toNat + 1 := by omega
  refine ⟨by omega, by omega, ?_⟩
  rw [hto, blinkTotalIntSpec_take_succ stones blinks hlt_nat, ← htotal, ← hc]

/-- Turnkey `Int`-indexed accumulation loop exit establishing `total = blinkTotalIntSpec stones blinks`. -/
theorem blinkTotalIntSpec_loop_done (stones : List Int) (blinks : Int)
    {idx total : Int}
    (hidx_le : idx ≤ (stones.length : Int))
    (hidx_ge : (stones.length : Int) ≤ idx)
    (htotal : total = blinkTotalIntSpec (stones.take idx.toNat) blinks) :
    total = blinkTotalIntSpec stones blinks := by
  have hidx : idx.toNat = stones.length := by omega
  rw [htotal, hidx, List.take_length]

/-! ## 5. Concrete Worked Examples (Advent of Code 2024 Day 11 Problem Statement) -/

/-- From the AoC 2024 Day 11 example: stone `125` produces `7` stones after `6` blinks
    (`2097446912`, `14168`, `4048`, `2`, `0`, `2`, `4`). -/
theorem blinkSpec_125_6 : blinkSpec 125 6 = 7 := rfl

/-- From the AoC 2024 Day 11 example: stone `17` produces `15` stones after `6` blinks
    (`40`, `48`, `2024`, `40`, `48`, `80`, `96`, `2`, `8`, `6`, `7`, `6`, `0`, `3`, `2`). -/
theorem blinkSpec_17_6 : blinkSpec 17 6 = 15 := rfl

/-- Combined AoC 2024 Day 11 example after `6` blinks: `7 + 15 = 22` stones. -/
theorem blinkSpec_example_6 : blinkSpec 125 6 + blinkSpec 17 6 = 22 := rfl

theorem blinkTotalSpec_example_6 : blinkTotalSpec [125, 17] 6 = 22 := rfl

/-- `Int`-bridged AoC 2024 Day 11 worked example: `blinkTotalIntSpec [125, 17] 6 = 22`. -/
theorem blinkTotalIntSpec_example_6 : blinkTotalIntSpec [125, 17] 6 = 22 := by decide

end LeanDev.LLBC.Aoc2024Day11
