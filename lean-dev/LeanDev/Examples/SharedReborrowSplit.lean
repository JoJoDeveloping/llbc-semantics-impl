import LeanDev.LLBCSharp.StateWF.Semantics

namespace LeanDev.Examples.SharedReborrowSplit

open LeanDev.LLBCSharp

/-!
# Motivating Example for Fused Shared Loan Splitting (`loanShr_split_keep`)

This example demonstrates why `splitSharedLoan` (fused into `SharedReborrowVal`)
is necessary when reborrowing shared values with nested shared loans.

Consider a shared loan `loan^s 0` containing an inner shared loan `loan^s 2`:
  `x ↦ loan^s 0 (pair (loan^s 2 42) 7)`
with live external borrows:
  `p1 ↦ borrow^s 0`
  `p2 ↦ borrow^s 2`

When `loan^s 0` is reborrowed into a region abstraction `A` (e.g. at a function call):
- If `loan^s 2` is NOT split (`splits = []`), the inner `loan^s 2` is placed inside `A`.
  Because `p2` still holds `borrow^s 2`, `Ω.containsBorrowShrRes 2` holds.
  Consequently, `StateRel.absEndSharedLoan` CANNOT end `loan^s 2`, trapping it inside `A`.
- With fused splitting (`splits = [(2, 4)]`), `loan^s 2` is split into `2` (in `A`)
  and `4` (in `x`), while `p2`'s borrow is rewritten from `borrow^s 2` to `borrow^s 4`.
  Now nobody holds `borrow^s 2`, so `absEndSharedLoan` succeeds on `loan^s 2`, allowing
  the abstraction `A` to end!
-/

def x_id : Ident := .var "x"
def p1_id : Ident := .var "p1"
def p2_id : Ident := .var "p2"

def v_inner : Val := .loanShr 2 (.lit (.int 42))
def v_pair : Val := .pair v_inner (.lit (.int 7))

def v_pair_keep : Val := .pair (.loanShr 2 (.lit (.int 42))) (.lit (.int 7))
def v_pair_fresh : Val := .pair (.loanShr 4 (.lit (.int 42))) (.lit (.int 7))

theorem sharedReborrowVal_split (Ω : State) :
    SharedReborrowVal Ω v_pair v_pair_keep v_pair_fresh [(2, 4)] := by
  unfold v_pair v_pair_keep v_pair_fresh v_inner
  have h_left : SharedReborrowVal Ω (.loanShr 2 (.lit (.int 42)))
      (.loanShr 2 (.lit (.int 42))) (.loanShr 4 (.lit (.int 42))) [(2, 4)] := by
    have hlit : SharedReborrowVal Ω (.lit (.int 42)) (.lit (.int 42)) (.lit (.int 42)) [] :=
      .lit (.int 42)
    have hsplit := SharedReborrowVal.loanShr_split_keep (ℓ_a := 2) (ℓ_r := 4) hlit
    exact hsplit
  have h_right : SharedReborrowVal Ω (.lit (.int 7)) (.lit (.int 7)) (.lit (.int 7)) [] :=
    .lit (.int 7)
  have hpair := SharedReborrowVal.pair h_left h_right (fun _ => Or.inl rfl)
  exact hpair

/-- State after reborrowing without splitting: `p2` still holds `borrow^s 2`. -/
def Ω_unsplit : State :=
  (((State.empty.set x_id (.loanShr 1 v_pair_fresh)).set p1_id (.borrowShr 1 (.pair .int .int))).set p2_id (.borrowShr 2 .int)).pushAbs
    { absId := 10, regions := [], vals := [.borrowShr 1 (.pair .int .int), .loanShr 0 v_pair_keep] }

/-- In the unsplit state, `borrow^s 2` is still live in the environment. -/
theorem unsplit_has_borrow : Ω_unsplit.containsBorrowShrRes 2 := by
  refine Or.inl ⟨p2_id, .borrowShr 2 .int, ?_, by decide⟩
  change (((State.empty.set x_id (.loanShr 1 v_pair_fresh)).set p1_id (.borrowShr 1 (.pair .int .int))).set p2_id (.borrowShr 2 .int)) p2_id =
    some (.borrowShr 2 .int)
  exact State.set_self _ _ _

/-- Therefore, `absEndSharedLoan` CANNOT fire on `loan^s 2` in the unsplit state:
    the precondition `¬ Ω.containsBorrowShrRes 2` is false. -/
theorem unsplit_blocks_absEnd (hnoBor : ¬ Ω_unsplit.containsBorrowShrRes 2) : False :=
  hnoBor unsplit_has_borrow

/-- State after reborrowing with fused splitting: `p2`'s borrow was rewritten to `borrow^s 4`. -/
def Ω_split : State :=
  (((State.empty.set x_id (.loanShr 1 v_pair_fresh)).set p1_id (.borrowShr 1 (.pair .int .int))).set p2_id (.borrowShr 4 .int)).pushAbs
    { absId := 10, regions := [], vals := [.borrowShr 1 (.pair .int .int), .loanShr 0 v_pair_keep] }

/-- In the split state, no `borrow^s 2` exists anywhere in the environment or abstractions. -/
theorem split_no_borrow : ¬ Ω_split.containsBorrowShrRes 2 := by
  intro hcon
  rcases hcon with ⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩
  · have hid' : (((State.empty.set x_id (.loanShr 1 v_pair_fresh)).set p1_id (.borrowShr 1 (.pair .int .int))).set p2_id (.borrowShr 4 .int)) id = some v := hid
    by_cases heq2 : id = p2_id
    · subst heq2; rw [State.set_self] at hid'; cases hid'
      simp [Val.containsBorrowShrRes] at hc
    · rw [State.set_ne _ _ heq2] at hid'
      by_cases heq1 : id = p1_id
      · subst heq1; rw [State.set_self] at hid'; cases hid'
        simp [Val.containsBorrowShrRes] at hc
      · rw [State.set_ne _ _ heq1] at hid'
        by_cases heqx : id = x_id
        · subst heqx; rw [State.set_self] at hid'; cases hid'
          simp [v_pair_fresh, Val.containsBorrowShrRes] at hc
        · rw [State.set_ne _ _ heqx, State.empty_apply] at hid'; cases hid'
  · simp only [Ω_split, State.pushAbs, State.set_abs, State.empty_abs, List.nil_append, List.mem_singleton] at hA
    subst hA
    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
    rcases hc with ⟨v, hv, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp [Val.containsBorrowShrRes] at hc
    · simp [v_pair_keep, Val.containsBorrowShrRes] at hc

/-- Consequently, in the split state, `absEndSharedLoan`'s borrow precondition is satisfied! -/
theorem split_allows_absEnd : ¬ Ω_split.containsBorrowShrRes 2 :=
  split_no_borrow

end LeanDev.Examples.SharedReborrowSplit
