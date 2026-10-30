import LeanDev.LLBCSharp.ReorgPreservation

open State

private theorem test_freshSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_loan : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω_l.lookup h_loan = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h_loan (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : v.containsLoanShr = Bool.false)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    {ℓ_a : Loan}
    (hstep : IsEndSharedLoanNotAbsOn ℓ_a Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨h_a, v_a, hnotAbs_a, hlook_a, hnoBor_a, hupd_a⟩ := hstep
  by_cases heq : h_loan = h_a
  · subst heq
    sorry
  · sorry
