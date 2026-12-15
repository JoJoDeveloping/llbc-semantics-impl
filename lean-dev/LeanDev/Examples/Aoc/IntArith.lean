import LeanDev.Examples.Utils
import LeanDev.ITree.Iris.WeakestPre
import LeanDev.ITree.Iris.Tactics

/-!
# Safe Borrow-Checked `LLBC` Integer Arithmetic Library for Advent of Code

Because `LLBC` / `PL` only provides primitive `+`, `-`, `*`, `≤`, `=`, this module
implements and verifies a reusable 100% safe borrow-checked `LLBC` integer arithmetic
library (`namespace LeanDev.LLBC.Aoc.IntArith`) with zero external `PL` stubs:

1. `int_div_mod(n: Int, d: Int) -> (Int, Int)`:
   Asserts `0 ≤ n` and `1 ≤ d`, then computes `(n / d, n % d)` via an `O((log n)²)`
   nested binary-doubling Euclidean subtraction loop using zero division and zero allocation.
2. `int_div(n: Int, d: Int) -> Int` and `int_mod(n: Int, d: Int) -> Int`:
   Safe wrappers projecting `.fst` and `.snd` of `int_div_mod(n, d)`.
3. `div2(n: Int) -> Int` and `mod2(n: Int) -> Int`:
   Safe specializations calling `int_div(n, 2)` and `int_mod(n, 2)`.
4. `pow10(k: Int) -> Int`:
   Asserts `0 ≤ k` and computes `(10 ^ k.toNat : Int)` by iterative multiplication.
5. `num_digits10(n: Int) -> Int`:
   Asserts `1 ≤ n` and counts base-10 digits (`(Nat.digits10Len n.toNat : Int)`) by
   multiplying powers of `10` without division, uniquely characterized by
   `(10 : Int) ^ (d - 1) ≤ n ∧ n < (10 : Int) ^ d`.
6. `intArithDecls : List LLBC.FunDecl` (in dependency order for `intArithDecls ++ ...`),
   subprogram `BorrowChecksSem` lifting lemmas, and a closed end-to-end Iris `.NotStuck`
   adequacy theorem `int_arith_smoke_adequate`.
-/

/-! ## 1. Base-10 Digit Length (`Nat.digits10Len`) & Pure Characterizations -/

namespace Nat

/-- Fuel-bounded helper for `Nat.digits10Len` so concrete inputs reduce in `O(log₁₀ n)` steps
    directly in the Lean kernel (`rfl`). -/
def digits10LenAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 10 then 1 else digits10LenAux fuel (n / 10) + 1

/-- Number of base-10 digits of `n : Nat` (`digits10Len 0 = 1`, and for `1 ≤ n`,
    `10 ^ (digits10Len n - 1) ≤ n < 10 ^ digits10Len n`). -/
def digits10Len (n : Nat) : Nat :=
  digits10LenAux n n

private theorem digits10LenAux_congr :
    ∀ {f₁ f₂ n : Nat}, n ≤ f₁ → n ≤ f₂ → digits10LenAux f₁ n = digits10LenAux f₂ n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h₁, _ => by
    have hn : n < 10 := by omega
    simp [digits10LenAux, hn]
  | _ + 1, 0, n, _, h₂ => by
    have hn : n < 10 := by omega
    simp [digits10LenAux, hn]
  | f₁ + 1, f₂ + 1, n, h₁, h₂ => by
    dsimp only [digits10LenAux]
    by_cases hn : n < 10
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      rw [digits10LenAux_congr (f₁ := f₁) (f₂ := f₂) (by omega) (by omega)]

theorem digits10Len_eq (n : Nat) :
    digits10Len n = if n < 10 then 1 else digits10Len (n / 10) + 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only [digits10Len, digits10LenAux]
    by_cases h : m + 1 < 10
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [digits10LenAux_congr (f₁ := m) (f₂ := (m + 1) / 10) (by omega) (Nat.le_refl _)]

@[simp] theorem digits10Len_zero : digits10Len 0 = 1 := rfl

theorem digits10Len_of_lt_ten {n : Nat} (h : n < 10) : digits10Len n = 1 := by
  rw [digits10Len_eq]; simp [h]

theorem digits10Len_of_ten_le {n : Nat} (h : 10 ≤ n) :
    digits10Len n = digits10Len (n / 10) + 1 := by
  rw [digits10Len_eq]; simp [show ¬(n < 10) by omega]

theorem digits10Len_pos (n : Nat) : 1 ≤ digits10Len n := by
  rw [digits10Len_eq]; split <;> omega

private theorem pow10_pos (k : Nat) : 1 ≤ 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow10_mono {a b : Nat} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    omega

theorem pow10_pred_digits10Len_le : ∀ {n : Nat}, 1 ≤ n → 10 ^ (digits10Len n - 1) ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : n < 10
    · rw [digits10Len_of_lt_ten hlt]
      simpa using hn
    · have h10 : 10 ≤ n := by omega
      rw [digits10Len_of_ten_le h10, Nat.add_sub_cancel]
      have hdiv_pos : 1 ≤ n / 10 := by omega
      have hdiv_lt : n / 10 < n := by omega
      have hih := ih (n / 10) hdiv_lt hdiv_pos
      have hd_pos : 1 ≤ digits10Len (n / 10) := digits10Len_pos (n / 10)
      have hpow : 10 ^ digits10Len (n / 10) = 10 ^ (digits10Len (n / 10) - 1) * 10 := by
        conv => lhs; rw [show digits10Len (n / 10) = (digits10Len (n / 10) - 1) + 1 by omega]
        rw [Nat.pow_succ]
      rw [hpow]
      have hmul : 10 ^ (digits10Len (n / 10) - 1) * 10 ≤ (n / 10) * 10 :=
        Nat.mul_le_mul_right 10 hih
      omega

theorem lt_pow10_digits10Len : ∀ (n : Nat), n < 10 ^ digits10Len n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [digits10Len_of_lt_ten hlt]
      simpa using hlt
    · have h10 : 10 ≤ n := by omega
      rw [digits10Len_of_ten_le h10, Nat.pow_succ]
      have hdiv_lt : n / 10 < n := by omega
      have hih := ih (n / 10) hdiv_lt
      omega

theorem digits10Len_spec {n : Nat} (hn : 1 ≤ n) :
    10 ^ (digits10Len n - 1) ≤ n ∧ n < 10 ^ digits10Len n :=
  ⟨pow10_pred_digits10Len_le hn, lt_pow10_digits10Len n⟩

theorem digits10Len_eq_of_bounds {n d : Nat} (hd : 1 ≤ d)
    (hlo : 10 ^ (d - 1) ≤ n) (hhi : n < 10 ^ d) :
    digits10Len n = d := by
  have hn : 1 ≤ n := Nat.le_trans (pow10_pos (d - 1)) hlo
  have hlo₀ := pow10_pred_digits10Len_le hn
  have hhi₀ := lt_pow10_digits10Len n
  have hd₀ := digits10Len_pos n
  by_cases hlt : digits10Len n < d
  · have hle : 10 ^ digits10Len n ≤ 10 ^ (d - 1) := pow10_mono (by omega)
    omega
  · by_cases hgt : d < digits10Len n
    · have hle : 10 ^ d ≤ 10 ^ (digits10Len n - 1) := pow10_mono (by omega)
      omega
    · omega

theorem digits10Len_eq_iff {n d : Nat} (hn : 1 ≤ n) :
    digits10Len n = d ↔ 1 ≤ d ∧ 10 ^ (d - 1) ≤ n ∧ n < 10 ^ d := by
  constructor
  · rintro rfl
    exact ⟨digits10Len_pos n, pow10_pred_digits10Len_le hn, lt_pow10_digits10Len n⟩
  · rintro ⟨hd, hlo, hhi⟩
    exact digits10Len_eq_of_bounds hd hlo hhi

theorem digits10Len_pow10 (k : Nat) : digits10Len (10 ^ k) = k + 1 := by
  refine digits10Len_eq_of_bounds (by omega) (by simp) ?_
  rw [Nat.pow_succ]
  have hp := pow10_pos k
  omega

theorem digits10Len_mono {a b : Nat} (hab : a ≤ b) :
    digits10Len a ≤ digits10Len b := by
  by_cases ha : a = 0
  · subst ha; simpa using digits10Len_pos b
  · have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hlo_a := pow10_pred_digits10Len_le ha1
    have hhi_b := lt_pow10_digits10Len b
    by_cases hgt : digits10Len b < digits10Len a
    · have hpow : 10 ^ digits10Len b ≤ 10 ^ (digits10Len a - 1) := pow10_mono (by omega)
      omega
    · omega

end Nat

namespace LeanDev.LLBC.Aoc.IntArith

open LeanDev
open LeanDev.LLBC Ergonomics
open LeanDev.ITree LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 2. Pure `Int` Euclidean Division & Base-10 Digit Characterizations -/

theorem ediv_emod_eq_of_bounds {n d q rem : Int}
    (hd : 0 < d) (hrem_lo : 0 ≤ rem) (hrem_hi : rem < d) (heq : q * d + rem = n) :
    q = n / d ∧ rem = n % d := by
  have hne : d ≠ 0 := by omega
  have hn : n = rem + q * d := by omega
  have hq : n / d = q := by
    rw [hn, Int.add_mul_ediv_right _ _ hne, Int.ediv_eq_zero_of_lt hrem_lo hrem_hi, Int.zero_add]
  have hrem : n % d = rem := by
    rw [hn, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hrem_lo hrem_hi]
  exact ⟨hq.symm, hrem.symm⟩

theorem int_pow10_eq_nat_pow10 (k : Nat) :
    ((10 : Int) ^ k) = ((10 ^ k : Nat) : Int) :=
  (Int.natCast_pow 10 k).symm

theorem digits10Len_int_bounds {n : Int} (hn : 1 ≤ n) :
    (10 : Int) ^ (Nat.digits10Len n.toNat - 1) ≤ n ∧
      n < (10 : Int) ^ Nat.digits10Len n.toNat := by
  have hn_nat : 1 ≤ n.toNat := by omega
  have ⟨hlo, hhi⟩ := Nat.digits10Len_spec hn_nat
  have hto : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
  rw [int_pow10_eq_nat_pow10, int_pow10_eq_nat_pow10, ← hto]
  exact ⟨Int.ofNat_le.mpr hlo, Int.ofNat_lt.mpr hhi⟩

theorem eq_digits10Len_of_int_pow10_bounds {n : Int} {d : Nat}
    (hd : 1 ≤ d) (hlo : (10 : Int) ^ (d - 1) ≤ n) (hhi : n < (10 : Int) ^ d) :
    Nat.digits10Len n.toNat = d := by
  rw [int_pow10_eq_nat_pow10] at hlo hhi
  have hn_nonneg : 0 ≤ n := Int.le_trans (Int.natCast_nonneg _) hlo
  have hto : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn_nonneg
  rw [← hto] at hlo hhi
  exact Nat.digits10Len_eq_of_bounds hd (Int.ofNat_le.mp hlo) (Int.ofNat_lt.mp hhi)

theorem int_eq_digits10Len_iff {n d : Int} (hn : 1 ≤ n) :
    d = (Nat.digits10Len n.toNat : Int) ↔
      1 ≤ d ∧ (10 : Int) ^ (d.toNat - 1) ≤ n ∧ n < (10 : Int) ^ d.toNat := by
  constructor
  · rintro rfl
    have hd_pos : 1 ≤ Nat.digits10Len n.toNat := Nat.digits10Len_pos n.toNat
    have ⟨hlo, hhi⟩ := digits10Len_int_bounds hn
    refine ⟨by omega, ?_, ?_⟩
    · simpa using hlo
    · simpa using hhi
  · rintro ⟨hd, hlo, hhi⟩
    have hd_nat : 1 ≤ d.toNat := by omega
    have heq := eq_digits10Len_of_int_pow10_bounds hd_nat hlo hhi
    omega

theorem int_pow10_pos (k : Nat) : (0 : Int) < (10 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

/-- Pure decimal-splitting bounds (e.g. for AoC 2024 Day 11 even-digit stone splitting):
    if `1 ≤ n` has `2 * k` decimal digits (`1 ≤ k`), splitting by `p = (10 : Int) ^ k` yields
    `(10 : Int) ^ (k - 1) ≤ n / p < p` (so `n / p` has exactly `k` digits) and `0 ≤ n % p < p`. -/
theorem even_digits10_split_bounds {n : Int} {k : Nat}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hdig : Nat.digits10Len n.toNat = 2 * k) :
    (10 : Int) ^ (k - 1) ≤ n / (10 : Int) ^ k ∧
      n / (10 : Int) ^ k < (10 : Int) ^ k ∧
      0 ≤ n % (10 : Int) ^ k ∧
      n % (10 : Int) ^ k < (10 : Int) ^ k := by
  have ⟨hlo, hhi⟩ := digits10Len_int_bounds hn
  rw [hdig] at hlo hhi
  have hp_pos : (0 : Int) < (10 : Int) ^ k := int_pow10_pos k
  have hpow_lo : (10 : Int) ^ (2 * k - 1) = (10 : Int) ^ (k - 1) * (10 : Int) ^ k := by
    rw [← Int.pow_add, show (k - 1) + k = 2 * k - 1 by omega]
  have hpow_hi : (10 : Int) ^ (2 * k) = (10 : Int) ^ k * (10 : Int) ^ k := by
    rw [← Int.pow_add, show k + k = 2 * k by omega]
  rw [hpow_lo] at hlo
  rw [hpow_hi] at hhi
  have hrem_lo : 0 ≤ n % (10 : Int) ^ k := Int.emod_nonneg n (by omega)
  have hrem_hi : n % (10 : Int) ^ k < (10 : Int) ^ k := Int.emod_lt_of_pos n hp_pos
  have hdiv_lo : (10 : Int) ^ (k - 1) ≤ n / (10 : Int) ^ k := by
    have h1 : ((10 : Int) ^ (k - 1) * (10 : Int) ^ k) / (10 : Int) ^ k ≤ n / (10 : Int) ^ k :=
      Int.ediv_le_ediv hp_pos hlo
    rwa [Int.mul_ediv_cancel _ (by omega)] at h1
  have hdiv_hi : n / (10 : Int) ^ k < (10 : Int) ^ k := by
    refine Classical.byContradiction fun hge => ?_
    have hle_q : (10 : Int) ^ k ≤ n / (10 : Int) ^ k := by omega
    have hmul : (10 : Int) ^ k * (10 : Int) ^ k ≤ (10 : Int) ^ k * (n / (10 : Int) ^ k) :=
      Int.mul_le_mul_of_nonneg_left hle_q (by omega)
    have hdecomp := Int.emod_add_mul_ediv n ((10 : Int) ^ k)
    omega
  exact ⟨hdiv_lo, hdiv_hi, hrem_lo, hrem_hi⟩

/-! ## 3. Safe Borrow-Checked `LLBC` Arithmetic Declarations (`intArithDecls`) -/

section Declarations

private def N_VAR : TypedVar := Var.of "n" .int
private def D_VAR : TypedVar := Var.of "d" .int
private def K_VAR : TypedVar := Var.of "k" .int
private def Q_VAR : TypedVar := Var.of "q" .int
private def REM_VAR : TypedVar := Var.of "rem" .int
private def CUR_D_VAR : TypedVar := Var.of "cur_d" .int
private def CUR_Q_VAR : TypedVar := Var.of "cur_q" .int
private def NEXT_D_VAR : TypedVar := Var.of "next_d" .int
private def ACC_VAR : TypedVar := Var.of "acc" .int
private def CNT_VAR : TypedVar := Var.of "cnt" .int
private def P_VAR : TypedVar := Var.of "p" .int
private def C_VAR : TypedVar := Var.of "c" .bool
private def C2_VAR : TypedVar := Var.of "c2" .bool
private def QR_VAR : TypedVar := Var.of "qr" (.pair .int .int)
private def RET_PAIR : TypedVar := Var.of "ret" (.pair .int .int)
private def RET_INT : TypedVar := Var.of "ret" .int

/-- `fn int_div_mod(n: Int, d: Int) -> (Int, Int)`:
    Asserts `0 <= n` and `1 <= d`, then runs an `O((log n)²)` binary-doubling subtraction loop. -/
def intDivModDecl : LLBC.FunDecl := {
  name := "int_div_mod"
  regions := []
  params := [N_VAR.decl, D_VAR.decl]
  locals := [C_VAR.decl, C2_VAR.decl, Q_VAR.decl, REM_VAR.decl,
             CUR_D_VAR.decl, CUR_Q_VAR.decl, NEXT_D_VAR.decl]
  retVar := RET_PAIR
  retTy := .pair .int .int
  body := seq [
    C_VAR.assign_to ((i 0).le N_VAR.copied),
    assert_ C_VAR.copied,
    C_VAR.assign_to ((i 1).le D_VAR.copied),
    assert_ C_VAR.copied,
    Q_VAR.assign_to (i 0),
    REM_VAR.assign_to N_VAR.copied,
    looping (seq [
      C_VAR.assign_to (D_VAR.copied.le REM_VAR.copied),
      ifthen C_VAR.copied
        (seq [
          CUR_D_VAR.assign_to D_VAR.copied,
          CUR_Q_VAR.assign_to (i 1),
          looping (seq [
            NEXT_D_VAR.assign_to (CUR_D_VAR.copied.add CUR_D_VAR.copied),
            C2_VAR.assign_to (NEXT_D_VAR.copied.le REM_VAR.copied),
            ifthen C2_VAR.copied
              (seq [
                CUR_D_VAR.assign_to NEXT_D_VAR.copied,
                CUR_Q_VAR.assign_to (CUR_Q_VAR.copied.add CUR_Q_VAR.copied),
                continue_n 0
              ])
              (break_n 0)
          ]),
          REM_VAR.assign_to (REM_VAR.copied.sub CUR_D_VAR.copied),
          Q_VAR.assign_to (Q_VAR.copied.add CUR_Q_VAR.copied),
          continue_n 0
        ])
        (break_n 0)
    ]),
    RET_PAIR.assign_to (p Q_VAR.copied REM_VAR.copied),
    ret
  ]
}

/-- `fn int_div(n: Int, d: Int) -> Int`: returns `(int_div_mod(n, d)).0`. -/
def intDivDecl : LLBC.FunDecl := {
  name := "int_div"
  regions := []
  params := [N_VAR.decl, D_VAR.decl]
  locals := [QR_VAR.decl]
  retVar := RET_INT
  retTy := .int
  body := seq [
    call QR_VAR "int_div_mod" [N_VAR.moved, D_VAR.moved],
    RET_INT.assign_to (QR_VAR.field Fst).copied,
    ret
  ]
}

/-- `fn int_mod(n: Int, d: Int) -> Int`: returns `(int_div_mod(n, d)).1`. -/
def intModDecl : LLBC.FunDecl := {
  name := "int_mod"
  regions := []
  params := [N_VAR.decl, D_VAR.decl]
  locals := [QR_VAR.decl]
  retVar := RET_INT
  retTy := .int
  body := seq [
    call QR_VAR "int_div_mod" [N_VAR.moved, D_VAR.moved],
    RET_INT.assign_to (QR_VAR.field Snd).copied,
    ret
  ]
}

/-- `fn div2(n: Int) -> Int`: returns `int_div(n, 2)`. -/
def div2Decl : LLBC.FunDecl := {
  name := "div2"
  regions := []
  params := [N_VAR.decl]
  locals := []
  retVar := RET_INT
  retTy := .int
  body := seq [
    call RET_INT "int_div" [N_VAR.moved, i 2],
    ret
  ]
}

/-- `fn mod2(n: Int) -> Int`: returns `int_mod(n, 2)`. -/
def mod2Decl : LLBC.FunDecl := {
  name := "mod2"
  regions := []
  params := [N_VAR.decl]
  locals := []
  retVar := RET_INT
  retTy := .int
  body := seq [
    call RET_INT "int_mod" [N_VAR.moved, i 2],
    ret
  ]
}

/-- `fn pow10(k: Int) -> Int`: asserts `0 <= k` and computes `10 ^ k`. -/
def pow10Decl : LLBC.FunDecl := {
  name := "pow10"
  regions := []
  params := [K_VAR.decl]
  locals := [C_VAR.decl, ACC_VAR.decl, REM_VAR.decl]
  retVar := RET_INT
  retTy := .int
  body := seq [
    C_VAR.assign_to ((i 0).le K_VAR.copied),
    assert_ C_VAR.copied,
    ACC_VAR.assign_to (i 1),
    REM_VAR.assign_to K_VAR.copied,
    looping (seq [
      C_VAR.assign_to (REM_VAR.copied.le (i 0)),
      ifthen C_VAR.copied
        (break_n 0)
        (seq [
          ACC_VAR.assign_to (ACC_VAR.copied.mul (i 10)),
          REM_VAR.assign_to (REM_VAR.copied.sub (i 1)),
          continue_n 0
        ])
    ]),
    RET_INT.assign_to ACC_VAR.copied,
    ret
  ]
}

/-- `fn num_digits10(n: Int) -> Int`: asserts `1 <= n` and counts base-10 digits via `p * 10 <= n`. -/
def numDigits10Decl : LLBC.FunDecl := {
  name := "num_digits10"
  regions := []
  params := [N_VAR.decl]
  locals := [C_VAR.decl, CNT_VAR.decl, P_VAR.decl]
  retVar := RET_INT
  retTy := .int
  body := seq [
    C_VAR.assign_to ((i 1).le N_VAR.copied),
    assert_ C_VAR.copied,
    CNT_VAR.assign_to (i 1),
    P_VAR.assign_to (i 10),
    looping (seq [
      C_VAR.assign_to (P_VAR.copied.le N_VAR.copied),
      ifthen C_VAR.copied
        (seq [
          P_VAR.assign_to (P_VAR.copied.mul (i 10)),
          CNT_VAR.assign_to (CNT_VAR.copied.add (i 1)),
          continue_n 0
        ])
        (break_n 0)
    ]),
    RET_INT.assign_to CNT_VAR.copied,
    ret
  ]
}

/-- Safe `LLBC` integer arithmetic declarations in topological dependency order,
    ready to be prepended to downstream AoC programs via `intArithDecls ++ ...`. -/
def intArithDecls : List LLBC.FunDecl :=
  [intDivModDecl, intDivDecl, intModDecl, div2Decl, mod2Decl, pow10Decl, numDigits10Decl]

end Declarations

#compile_llbc_prog intArithDecls

/-! ## 4. Universal `wpPure` Specifications -/

section WPSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

private abbrev DivOuterSt : Type :=
  Bool × Int × Int × Int × Int × Bool × Int × Int × Int × Int

private abbrev DivOuterExit : Type :=
  Bool × Int × Int × Int × Int × Bool × Bool × Int × Int × Int × Int × Bool

private abbrev DivInnerSt : Type :=
  Bool × Int × Int × Int × Int × Int × Int × Bool × Int × Int × Int × Int × Int × Int

private abbrev DivInnerExit : Type :=
  Bool × Bool × Int × Int × Int × Int × Int × Int × Int × Bool × Bool × Int × Int × Int ×
    Int × Int × Int × Int

private theorem wp_loop_inv_apply {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ EmptyE) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF)
    (hstep : ⊢ ∀ a, I a -∗ ITree.Iris.wp MagicSpecs.empty ⊤ (body a)
      (fun | .inl a' => iprop(▷ I a') | .inr b => Φ b))
    (hinit : ⊢ I a₀) :
    ⊢ ITree.Iris.wp MagicSpecs.empty ⊤ (ITree.loop body a₀) Φ := by
  iapply (ITree.Iris.wp_loop_invariant (MSpecs := MagicSpecs.empty) (M := ⊤) I body a₀ Φ)
  · iintro !>; istop; exact hstep
  · iapply hinit

theorem wp_int_div_mod (n d : Int) (hn : 0 ≤ n) (hd : 0 < d) :
    ⊢@{IProp GF} wpPure ⊤ (int_div_mod (n, d)) (fun r => iprop(⌜r = (n / d, n % d)⌝)) := by
  have hd1 : 1 ≤ d := by omega
  unfold int_div_mod wpPure
  simp only [hn, hd1, ↓reduceIte]
  iapply ITree.Iris.wp_bind
  let I_outer : DivOuterSt → IProp GF := fun a =>
    iprop(⌜a.2.1 = d ∧ 0 ≤ a.2.2.2.1 ∧ 0 ≤ a.2.2.2.2.1 ∧ a.2.2.2.1 * d + a.2.2.2.2.1 = n⌝)
  let Φ_outer : DivOuterExit → IProp GF := fun b =>
    iprop(⌜b.2.2.2.1 = n / d ∧ b.2.2.2.2.1 = n % d⌝)
  iapply (ITree.Iris.wp_wand (Φ₁ := Φ_outer))
  · iintro %b ⟨%hq, %hr⟩
    rcases b with ⟨_, _, _, q_out, rem_out, _⟩
    dsimp only at hq hr ⊢
    rw [hq, hr]
    erw [ITree.Iris.wp_ret]
    imodintro
    ipureintro
    rfl
  · istop
    refine wp_loop_inv_apply I_outer _ _ Φ_outer ?_ ?_
    · iintro %a ⟨%had, %hq0, %hrem0, %hinv⟩
      by_cases hcond : a.2.1 ≤ a.2.2.2.2.1
      · simp only [hcond, ↓reduceIte]
        iapply ITree.Iris.wp_bind
        let q₀ := a.2.2.2.1
        let rem₀ := a.2.2.2.2.1
        let I_inner : DivInnerSt → IProp GF := fun s =>
          iprop(⌜s.2.2.2.1 = d ∧ s.2.2.2.2.2.1 = q₀ ∧ s.2.2.2.2.2.2.1 = rem₀ ∧
            1 ≤ s.2.2.1 ∧ s.2.1 = s.2.2.1 * d ∧ s.2.1 ≤ rem₀⌝)
        let Φ_inner : DivInnerExit → IProp GF := fun e =>
          iprop(⌜e.2.2.2.2.1 = d ∧ e.2.2.2.2.2.2.2.1 = q₀ ∧ e.2.2.2.2.2.2.2.2.1 = rem₀ ∧
            1 ≤ e.2.2.2.1 ∧ e.2.2.1 = e.2.2.2.1 * d ∧ e.2.2.1 ≤ rem₀⌝)
        iapply (ITree.Iris.wp_wand (Φ₁ := Φ_inner))
        · iintro %e ⟨%hed, %heq, %herem, %hcq1, %hcd_eq, %hcd_le⟩
          rcases e with
            ⟨_, _, cur_d, cur_q, d', n', _, q', rem', _, _, _, _, _, _, _, _, _⟩
          dsimp only [q₀, rem₀] at hed heq herem hcq1 hcd_eq hcd_le ⊢
          erw [ITree.Iris.wp_ret]
          imodintro
          inext
          ipureintro
          dsimp only [I_outer]
          refine ⟨hed, by omega, by omega, ?_⟩
          rw [heq, herem, hcd_eq, Int.add_mul]
          omega
        · istop
          refine wp_loop_inv_apply I_inner _ _ Φ_inner ?_ ?_
          · iintro %s ⟨%hsd, %hsq, %hsrem, %hscq, %hscd, %hsle⟩
            by_cases hcond2 : s.2.1 + s.2.1 ≤ s.2.2.2.2.2.2.1
            · simp only [hcond2, ↓reduceIte]
              wp_pures
              imodintro
              inext
              ipureintro
              dsimp only [I_inner]
              refine ⟨hsd, hsq, hsrem, by omega, ?_, by omega⟩
              rw [hscd, Int.add_mul]
            · simp only [hcond2, ↓reduceIte]
              wp_pures
              imodintro
              ipureintro
              dsimp only [Φ_inner]
              exact ⟨hsd, hsq, hsrem, hscq, hscd, hsle⟩
          · ipureintro
            dsimp only [I_inner]
            refine ⟨had, rfl, rfl, by decide, ?_, by omega⟩
            rw [had, Int.one_mul]
      · simp only [hcond, ↓reduceIte]
        wp_pures
        imodintro
        ipureintro
        dsimp only [Φ_outer]
        exact ediv_emod_eq_of_bounds hd hrem0 (by omega) hinv
    · ipureintro
      dsimp only [I_outer]
      exact ⟨rfl, by decide, hn, by simp⟩

theorem wp_int_div (n d : Int) (hn : 0 ≤ n) (hd : 0 < d) :
    ⊢@{IProp GF} wpPure ⊤ (int_div (n, d)) (fun r => iprop(⌜r = n / d⌝)) := by
  dsimp only [int_div]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun qr => iprop(⌜qr = (n / d, n % d)⌝)))
  · iintro %qr %hqr
    subst hqr
    dsimp only
    change ⊢ wpPure ⊤ (ITree.ret (n / d)) (fun r => iprop(⌜r = n / d⌝))
    wp_pures
  · exact wp_int_div_mod n d hn hd

theorem wp_int_mod (n d : Int) (hn : 0 ≤ n) (hd : 0 < d) :
    ⊢@{IProp GF} wpPure ⊤ (int_mod (n, d)) (fun r => iprop(⌜r = n % d⌝)) := by
  dsimp only [int_mod]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun qr => iprop(⌜qr = (n / d, n % d)⌝)))
  · iintro %qr %hqr
    subst hqr
    dsimp only
    change ⊢ wpPure ⊤ (ITree.ret (n % d)) (fun r => iprop(⌜r = n % d⌝))
    wp_pures
  · exact wp_int_div_mod n d hn hd

theorem wp_div2 (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} wpPure ⊤ (div2 n) (fun r => iprop(⌜r = n / 2⌝)) := by
  dsimp only [div2]
  wp_step_later
  iapply (wp_int_div n 2 hn (by decide))

theorem wp_mod2 (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} wpPure ⊤ (mod2 n) (fun r => iprop(⌜r = n % 2⌝)) := by
  dsimp only [mod2]
  wp_step_later
  iapply (wp_int_mod n 2 hn (by decide))

theorem wp_pow10 (k : Int) (hk : 0 ≤ k) :
    ⊢@{IProp GF} wpPure ⊤ (pow10 k) (fun r => iprop(⌜r = (10 ^ k.toNat : Int)⌝)) := by
  dsimp only [pow10]
  simp only [hk, ↓reduceIte]
  wp_bind
  let PowSt := Int × Bool × Int × Int × Int × Bool × Int × Int
  let PowExit := Int × Bool × Int × Int × Bool × Int × Bool × Int × Int × Bool
  let I_pow : PowSt → IProp GF := fun a =>
    iprop(⌜0 ≤ a.2.2.2.1 ∧ a.1 * (10 : Int) ^ a.2.2.2.1.toNat = (10 : Int) ^ k.toNat⌝)
  let Φ_pow : PowExit → IProp GF := fun b =>
    iprop(⌜b.1 = (10 : Int) ^ k.toNat⌝)
  iapply (wpWith_wand (Φ₁ := Φ_pow))
  · iintro %b %hb
    rcases b with ⟨acc_out, _⟩
    dsimp only at hb ⊢
    wp_pures
  · iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤) I_pow)
    · iintro !> %a ⟨%hrem_nonneg, %hinv⟩
      by_cases hdone : a.2.2.2.1 ≤ 0
      · simp only [hdone, ↓reduceIte]
        wp_pures
        imodintro
        ipureintro
        dsimp only [Φ_pow]
        have hrem0 : a.2.2.2.1 = 0 := by omega
        rw [hrem0] at hinv
        simpa using hinv
      · simp only [hdone, ↓reduceIte]
        wp_pures
        imodintro
        inext
        ipureintro
        dsimp only [I_pow]
        refine ⟨by omega, ?_⟩
        have hto : a.2.2.2.1.toNat = (a.2.2.2.1 - 1).toNat + 1 := by omega
        rw [hto, Int.pow_succ] at hinv
        calc
          a.1 * 10 * (10 : Int) ^ (a.2.2.2.1 - 1).toNat
              = a.1 * ((10 : Int) ^ (a.2.2.2.1 - 1).toNat * 10) := by
                rw [Int.mul_assoc, Int.mul_comm 10 _, ← Int.mul_assoc]
          _ = (10 : Int) ^ k.toNat := hinv
    · ipureintro
      dsimp only [I_pow]
      exact ⟨hk, Int.one_mul _⟩

theorem wp_num_digits10 (n : Int) (hn : 1 ≤ n) :
    ⊢@{IProp GF} wpPure ⊤ (num_digits10 n)
      (fun r => iprop(⌜r = (Nat.digits10Len n.toNat : Int)⌝)) := by
  dsimp only [num_digits10]
  simp only [hn, ↓reduceIte]
  wp_bind
  let DigSt := Bool × Int × Int × Int × Bool × Int × Int × Int
  let DigExit := Bool × Int × Int × Int × Bool × Bool × Int × Int × Int × Bool
  let I_dig : DigSt → IProp GF := fun a =>
    iprop(⌜1 ≤ a.2.1 ∧ a.2.2.1 = n ∧
      a.2.2.2.1 = (10 : Int) ^ a.2.1.toNat ∧
      (10 : Int) ^ (a.2.1.toNat - 1) ≤ n⌝)
  let Φ_dig : DigExit → IProp GF := fun b =>
    iprop(⌜b.2.1 = (Nat.digits10Len n.toNat : Int)⌝)
  iapply (wpWith_wand (Φ₁ := Φ_dig))
  · iintro %b %hb
    rcases b with ⟨_, cnt_out, _⟩
    dsimp only at hb ⊢
    wp_pures
  · iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤) I_dig)
    · iintro !> %a ⟨%hcnt1, %han, %hap, %hlo⟩
      by_cases hle : a.2.2.2.1 ≤ a.2.2.1
      · simp only [hle, ↓reduceIte]
        wp_pures
        imodintro
        inext
        ipureintro
        dsimp only [I_dig]
        have hto : (a.2.1 + 1).toNat = a.2.1.toNat + 1 := by omega
        refine ⟨by omega, han, ?_, ?_⟩
        · rw [hto, Int.pow_succ, ← hap]
        · rw [hto, Nat.add_sub_cancel, ← hap, ← han]
          exact hle
      · simp only [hle, ↓reduceIte]
        wp_pures
        imodintro
        ipureintro
        dsimp only [Φ_dig]
        have hhi : n < (10 : Int) ^ a.2.1.toNat := by
          rw [← hap, ← han]
          omega
        exact (int_eq_digits10Len_iff hn).mpr ⟨hcnt1, hlo, hhi⟩
    · ipureintro
      dsimp only [I_dig]
      exact ⟨by decide, rfl, rfl, hn⟩

/-- Combined `wpPure` specification for `num_digits10` returning both `Nat.digits10Len`
    and its unique power-of-10 interval `(10 : Int) ^ (r.toNat - 1) ≤ n < (10 : Int) ^ r.toNat`. -/
theorem wp_num_digits10_bounds (n : Int) (hn : 1 ≤ n) :
    ⊢@{IProp GF} wpPure ⊤ (num_digits10 n)
      (fun r => iprop(⌜r = (Nat.digits10Len n.toNat : Int) ∧
        1 ≤ r ∧ (10 : Int) ^ (r.toNat - 1) ≤ n ∧ n < (10 : Int) ^ r.toNat⌝)) := by
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = (Nat.digits10Len n.toNat : Int)⌝)))
  · iintro %r %hr
    ipureintro
    exact ⟨hr, (int_eq_digits10Len_iff hn).mp hr⟩
  · iapply (wp_num_digits10 n hn)

end WPSpecs

/-! ## 5. Subprogram `BorrowChecksSem` Lifting for Downstream `LLBC.Prog` / `LinkedProg` Reuse -/

section SubprogLifting

open LeanDev.LLBCSharp

mutual

theorem symEvalStmtITree_congr_prog_fnEnv {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : FnEnv E} {Ω : State} {s : LLBCSharp.Stmt}
    {S : List (Outcome × State)} {R : Type}
    {K : List (ContITree E R)} {k : ContITree E R}
    (hprog : ∀ fn, s.callsFun? fn = Bool.true → prog₁.findFun? fn = prog₀.findFun? fn)
    (hcongr : ∀ fn, s.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (heval : SymEvalStmtITree prog₀ fnEnv₀ Ω s S K k) :
    SymEvalStmtITree prog₁ fnEnv₁ Ω s S K k :=
  match heval with
  | .reorg hreorg heval' => .reorg hreorg (symEvalStmtITree_congr_prog_fnEnv hprog hcongr heval')
  | .skip Ω k => .skip Ω k
  | .seq heval₀ hcont =>
    .seq
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) heval₀)
      (symEvalContITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) hcont)
  | .ifTrue hcond heval' htys =>
    .ifTrue hcond
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) heval') htys
  | .ifFalse hcond heval' htys =>
    .ifFalse hcond
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) heval') htys
  | .ifSymbolic hcond hsym heval₀ heval₁ htys =>
    .ifSymbolic hcond hsym
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) heval₀)
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) heval₁) htys
  | .matchSum hread hbranch heval' =>
    .matchSum hread hbranch
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by
          rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by
          rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [LLBCSharp.Stmt.callsFun?, hc])) heval')
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ =>
    .matchSymbolic hread hsym hfresh₀ hfresh₁
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) heval₀)
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
        (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) heval₁)
  | .expandSymSum hlook hf₀ hf₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr =>
    .expandSymSum hlook hf₀ hf₁ hupd₀ hupd₁ huniq
      (symEvalStmtITree_congr_prog_fnEnv hprog hcongr heval₀)
      (symEvalStmtITree_congr_prog_fnEnv hprog hcongr heval₁) habsShr
  | .output hread hcopy => .output hread hcopy
  | .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb =>
    .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb
  | .ret Ω k => .ret Ω k
  | .panic Ω k => .panic Ω k
  | .abort Ω => .abort Ω
  | .brk Ω i k => .brk Ω i k
  | .cont Ω i k => .cont Ω i k
  | .loop hbody hcont =>
    .loop
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc))
        (fun fn hc => hcongr fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc)) hbody)
      (symEvalLoopContITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc))
        (fun fn hc => hcongr fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc)) hcont)
  | .callSymbolic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives =>
    .congr
      (.callSymbolic ((hprog fnName (by simp [LLBCSharp.Stmt.callsFun?])).trans hfd)
        hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives)
      (fun ρ => by simp only [applyCallSymbolicITree, hcongr fnName (by simp [LLBCSharp.Stmt.callsFun?])])
  | .callSymbolicDag (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr =>
    .congr
      (.callSymbolicDag ((hprog fnName (by simp [LLBCSharp.Stmt.callsFun?])).trans hfd)
        hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr)
      (fun ρ => by simp only [applyCallSymbolicDagITree, hcongr fnName (by simp [LLBCSharp.Stmt.callsFun?])])
  | .callSymbolicWithPanic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p hunw =>
    .congr
      (.callSymbolicWithPanic ((hprog fnName (by simp [LLBCSharp.Stmt.callsFun?])).trans hfd)
        hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p
        (symEvalStmtITree_congr_prog_fnEnv
          (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
          (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) hunw))
      (fun ρ => by simp only [applyCallSymbolicWithPanicITree, hcongr fnName (by simp [LLBCSharp.Stmt.callsFun?])])
  | .callSymbolicDagWithPanic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p hunw =>
    .congr
      (.callSymbolicDagWithPanic ((hprog fnName (by simp [LLBCSharp.Stmt.callsFun?])).trans hfd)
        hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p
        (symEvalStmtITree_congr_prog_fnEnv
          (fun fn hc => hprog fn (by simp [LLBCSharp.Stmt.callsFun?, hc]))
          (fun fn hc => hcongr fn (by simp [LLBCSharp.Stmt.callsFun?, hc])) hunw))
      (fun ρ => by simp only [applyCallSymbolicDagWithPanicITree, hcongr fnName (by simp [LLBCSharp.Stmt.callsFun?])])
  | .join heval' hlen₀ hlen hjoin hback =>
    .join (symEvalStmtITree_congr_prog_fnEnv hprog hcongr heval') hlen₀ hlen hjoin hback
  | .loopFixpoint hinit hbody hlen hinv hexit hcont =>
    .loopFixpoint hinit
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc))
        (fun fn hc => hcongr fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc)) hbody)
      hlen hinv hexit
      (symEvalLoopContITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc))
        (fun fn hc => hcongr fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc)) hcont)
  | .postReorg heval' hlen₀ hlen hreorg hback =>
    .postReorg (symEvalStmtITree_congr_prog_fnEnv hprog hcongr heval') hlen₀ hlen hreorg hback
  | .congr heval' heq =>
    .congr (symEvalStmtITree_congr_prog_fnEnv hprog hcongr heval') heq
termination_by structural heval

theorem symEvalContITree_congr_prog_fnEnv {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : FnEnv E} {S₀ S : List (Outcome × State)} {s₁ : LLBCSharp.Stmt}
    {R : Type} {K K₀ : List (ContITree E R)}
    (hprog : ∀ fn, s₁.callsFun? fn = Bool.true → prog₁.findFun? fn = prog₀.findFun? fn)
    (hcongr : ∀ fn, s₁.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (hcont : SymEvalContITree prog₀ fnEnv₀ S₀ s₁ S K K₀) :
    SymEvalContITree prog₁ fnEnv₁ S₀ s₁ S K K₀ :=
  match hcont with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest =>
    .consUnit
      (symEvalStmtITree_congr_prog_fnEnv hprog hcongr heval₁)
      (symEvalContITree_congr_prog_fnEnv hprog hcongr hrest)
  | .consNonUnit hr hrest =>
    .consNonUnit hr (symEvalContITree_congr_prog_fnEnv hprog hcongr hrest)
termination_by structural hcont

theorem symEvalLoopContITree_congr_prog_fnEnv {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : FnEnv E} {S_exit S : List (Outcome × State)} {s : LLBCSharp.Stmt}
    {R : Type} {K K_exit : List (ContITree E R)}
    (hprog : ∀ fn, s.callsFun? fn = Bool.true → prog₁.findFun? fn = prog₀.findFun? fn)
    (hcongr : ∀ fn, s.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (hcont : SymEvalLoopContITree prog₀ fnEnv₀ S_exit s S K K_exit) :
    SymEvalLoopContITree prog₁ fnEnv₁ S_exit s S K K_exit :=
  match hcont with
  | .nil s => .nil s
  | .consBreakInner hrest => .consBreakInner (symEvalLoopContITree_congr_prog_fnEnv hprog hcongr hrest)
  | .consBreakOuter hrest => .consBreakOuter (symEvalLoopContITree_congr_prog_fnEnv hprog hcongr hrest)
  | .consContinueInner hloop hrest =>
    .consContinueInner
      (symEvalStmtITree_congr_prog_fnEnv
        (fun fn hc => hprog fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc))
        (fun fn hc => hcongr fn (by simpa [LLBCSharp.Stmt.callsFun?] using hc)) hloop)
      (symEvalLoopContITree_congr_prog_fnEnv hprog hcongr hrest)
  | .consContinueOuter hrest => .consContinueOuter (symEvalLoopContITree_congr_prog_fnEnv hprog hcongr hrest)
  | .consPanic hrest => .consPanic (symEvalLoopContITree_congr_prog_fnEnv hprog hcongr hrest)
  | .consReturn hrest => .consReturn (symEvalLoopContITree_congr_prog_fnEnv hprog hcongr hrest)
termination_by structural hcont

end

theorem borrowChecksSem_congr_prog_fnEnv {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : FnEnv E} {fd : LLBCSharp.FunDecl} {fnSem : FnSem E}
    (hprog : ∀ fn ∈ fd.body.calledFuns, prog₁.findFun? fn = prog₀.findFun? fn)
    (hfn : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksSem prog₀ fnEnv₀ fd fnSem) :
    BorrowChecksSem prog₁ fnEnv₁ fd fnSem := by
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hrest⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit,
    symEvalStmtITree_congr_prog_fnEnv
      (fun fn hc => hprog fn (fd.body.callsFun?_mem_calledFuns fn hc))
      (fun fn hc => hfn fn (fd.body.callsFun?_mem_calledFuns fn hc))
      heval,
    hrest⟩

def intArithFnNames : List String :=
  ["int_div_mod", "int_div", "int_mod", "div2", "mod2", "pow10", "num_digits10"]

def intArithFnEnvEntries : List (String × FnSem EmptyE) :=
  [ ("int_div_mod", wrapFnToSem (toSymbolicFunDecl intDivModDecl) int_div_mod),
    ("int_div", wrapFnToSem (toSymbolicFunDecl intDivDecl) int_div),
    ("int_mod", wrapFnToSem (toSymbolicFunDecl intModDecl) int_mod),
    ("div2", wrapFnToSem (toSymbolicFunDecl div2Decl) div2),
    ("mod2", wrapFnToSem (toSymbolicFunDecl mod2Decl) mod2),
    ("pow10", wrapFnToSem (toSymbolicFunDecl pow10Decl) pow10),
    ("num_digits10", wrapFnToSem (toSymbolicFunDecl numDigits10Decl) num_digits10) ]

/-- Lift `intArithDecls_borrow_checks` into any larger symbolic program `prog` and semantic
    environment `fnEnv` extending `toSymbolicProg intArithDecls` and `intArithDecls_fnEnv`. -/
theorem intArithDecls_borrowChecksSem_of_extends
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv EmptyE}
    (hprog : ∀ fn ∈ intArithFnNames,
      prog.findFun? fn = (toSymbolicProg intArithDecls).findFun? fn)
    (hfn : ∀ fn ∈ intArithFnNames, fnEnv fn = intArithDecls_fnEnv fn) :
    ∀ fd_sym ∈ toSymbolicProg intArithDecls,
      ∃ f_sem, fnEnv fd_sym.name = some f_sem ∧
        BorrowChecksSem prog fnEnv fd_sym f_sem := by
  intro fd_sym hmem
  obtain ⟨f_sem, hlu, hbc⟩ := intArithDecls_borrow_checks fd_sym hmem
  have hname_mem : fd_sym.name ∈ intArithFnNames := by
    simp only [toSymbolicProg, intArithDecls, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcalled_sub : ∀ fn ∈ fd_sym.body.calledFuns, fn ∈ intArithFnNames := by
    simp only [toSymbolicProg, intArithDecls, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨f_sem, (hfn fd_sym.name hname_mem).trans hlu,
    borrowChecksSem_congr_prog_fnEnv
      (fun fn hc => hprog fn (hcalled_sub fn hc))
      (fun fn hc => hfn fn (hcalled_sub fn hc))
      hbc⟩

end SubprogLifting

/-! ## 6. Closed End-to-End `.NotStuck` Smoke Test (`int_arith_smoke_adequate`) -/

section SmokeTest

private def D1_SM : TypedVar := Var.of "d1" .int
private def REM2_SM : TypedVar := Var.of "rem2" .int
private def C_SM : TypedVar := Var.of "c" .bool
private def HALF_SM : TypedVar := Var.of "half" .int
private def P_SM : TypedVar := Var.of "p" .int
private def Q_SM : TypedVar := Var.of "q" .int
private def R_SM : TypedVar := Var.of "r" .int
private def D2_SM : TypedVar := Var.of "d2" .int
private def TMP_SM : TypedVar := Var.of "tmp" .int
private def RET_SM : TypedVar := Var.of "ret" .int

/-- Smoke-test entry point exercising `num_digits10`, `mod2`, `div2`, `pow10`, `int_div`,
    and `int_mod`: splits `125017` (6 digits -> `half = 3` -> `p = 1000`) into `125` and `17`,
    adds `num_digits10(2024) = 4`, and returns `125 + 17 + 4 = 146`. -/
def intArithSmokeMainDecl : LLBC.FunDecl := {
  name := "int_arith_smoke"
  regions := []
  params := []
  locals := [D1_SM.decl, REM2_SM.decl, C_SM.decl, HALF_SM.decl,
             P_SM.decl, Q_SM.decl, R_SM.decl, D2_SM.decl, TMP_SM.decl]
  retVar := RET_SM
  retTy := .int
  body := seq [
    call D1_SM "num_digits10" [i 125017],
    call REM2_SM "mod2" [D1_SM.copied],
    C_SM.assign_to (REM2_SM.copied.eq (i 0)),
    assert_ C_SM.copied,
    call HALF_SM "div2" [D1_SM.moved],
    call P_SM "pow10" [HALF_SM.moved],
    call Q_SM "int_div" [i 125017, P_SM.copied],
    call R_SM "int_mod" [i 125017, P_SM.moved],
    call D2_SM "num_digits10" [i 2024],
    TMP_SM.assign_to (Q_SM.moved.add R_SM.moved),
    RET_SM.assign_to (TMP_SM.moved.add D2_SM.moved),
    ret
  ]
}

def intArithSmokeProg : LLBC.Prog :=
  intArithDecls ++ [intArithSmokeMainDecl]

#compile_llbc
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("int_div_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl intDivModDecl) int_div_mod),
      ("int_div", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl intDivDecl) int_div),
      ("int_mod", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl intModDecl) int_mod),
      ("div2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl div2Decl) div2),
      ("mod2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mod2Decl) mod2),
      ("pow10", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pow10Decl) pow10),
      ("num_digits10", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl numDigits10Decl) num_digits10) ]
    fun _ => none)
  intArithSmokeProg intArithSmokeMainDecl

def intArithSmokeProg_fnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("int_arith_smoke",
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl intArithSmokeMainDecl) int_arith_smoke)]
    intArithDecls_fnEnv

theorem intArithSmokeProg_borrow_checks :
    ∀ fd_sym ∈ LLBCSharp.toSymbolicProg intArithSmokeProg,
      ∃ f_sem, intArithSmokeProg_fnEnv fd_sym.name = some f_sem ∧
        LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg intArithSmokeProg)
          intArithSmokeProg_fnEnv fd_sym f_sem := by
  intro fd_sym hmem
  simp only [intArithSmokeProg, LLBCSharp.toSymbolicProg, List.map_append, List.mem_append,
    List.map, List.mem_singleton] at hmem
  rcases hmem with hlib | rfl
  · exact intArithDecls_borrowChecksSem_of_extends
      (by
        intro fn hfn
        simp only [intArithFnNames, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by
        intro fn hfn
        simp only [intArithFnNames, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      fd_sym hlib
  · refine ⟨_, rfl, ?_⟩
    refine (int_arith_smoke_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
    intro fn hfn
    have hc : (LLBCSharp.toSymbolicFunDecl intArithSmokeMainDecl).body.calledFuns =
        ["num_digits10", "mod2", "div2", "pow10", "int_div", "int_mod", "num_digits10"] := by
      decide
    rw [hc] at hfn
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem wp_int_arith_smoke {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (int_arith_smoke ()) (fun r => iprop(⌜r = 146⌝)) := by
  dsimp only [int_arith_smoke]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun d1 => iprop(⌜d1 = (Nat.digits10Len (125017 : Int).toNat : Int)⌝)))
  · iintro %d1 %hd1
    rw [show (Nat.digits10Len (125017 : Int).toNat : Int) = 6 from rfl] at hd1
    subst hd1
    wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun rem2 => iprop(⌜rem2 = (6 : Int) % 2⌝)))
    · iintro %rem2 %hrem2
      rw [show ((6 : Int) % 2) = 0 from rfl] at hrem2
      subst hrem2
      simp only [↓reduceIte]
      wp_step_later
      wp_bind
      iapply (wpWith_wand (Φ₁ := fun half => iprop(⌜half = (6 : Int) / 2⌝)))
      · iintro %half %hhalf
        rw [show ((6 : Int) / 2) = 3 from rfl] at hhalf
        subst hhalf
        wp_step_later
        wp_bind
        iapply (wpWith_wand (Φ₁ := fun p => iprop(⌜p = (10 ^ (3 : Int).toNat : Int)⌝)))
        · iintro %p %hp
          rw [show (10 ^ (3 : Int).toNat : Int) = 1000 from rfl] at hp
          subst hp
          wp_step_later
          wp_bind
          iapply (wpWith_wand (Φ₁ := fun q => iprop(⌜q = (125017 : Int) / 1000⌝)))
          · iintro %q %hq
            rw [show ((125017 : Int) / 1000) = 125 from rfl] at hq
            subst hq
            wp_step_later
            wp_bind
            iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = (125017 : Int) % 1000⌝)))
            · iintro %r %hr
              rw [show ((125017 : Int) % 1000) = 17 from rfl] at hr
              subst hr
              wp_step_later
              wp_bind
              iapply (wpWith_wand (Φ₁ := fun d2 => iprop(⌜d2 = (Nat.digits10Len (2024 : Int).toNat : Int)⌝)))
              · iintro %d2 %hd2
                rw [show (Nat.digits10Len (2024 : Int).toNat : Int) = 4 from rfl] at hd2
                subst hd2
                change ⊢ wpPure ⊤ (ITree.ret ((125 : Int) + 17 + 4)) (fun r => iprop(⌜r = 146⌝))
                wp_pures
              · exact wp_num_digits10 2024 (by decide)
            · exact wp_int_mod 125017 1000 (by decide) (by decide)
          · exact wp_int_div 125017 1000 (by decide) (by decide)
        · exact wp_pow10 3 (by decide)
      · exact wp_div2 6 (by decide)
    · exact wp_mod2 6 (by decide)
  · exact wp_num_digits10 125017 (by decide)

theorem int_arith_smoke_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "int_arith_smoke" [])
      (initPLRtState intArithSmokeProg)
      (fun v _ => v = .val [.lit (.int 146)]) :=
  pl_adequate_int_of_itree_wp (fd := intArithSmokeMainDecl) 146 int_arith_smoke
    intArithSmokeProg_borrow_checks (by simp [intArithSmokeProg])
    ⟨_, rfl, rfl⟩ (fun [_] => wp_int_arith_smoke)

end SmokeTest

end LeanDev.LLBC.Aoc.IntArith
