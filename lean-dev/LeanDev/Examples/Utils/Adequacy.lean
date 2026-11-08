import LeanDev.Translation
import LeanDev.Adequacy

namespace LeanDev.LLBCSharp

/-! ## End-to-End Adequacy of HLLC Borrow-Checked Programs

The theorems below connect the HLLC functional translation and borrow-checker (`translateFunDecl?` →
`borrowChecksHLLC_of_translateFunDecl?`) to the `ProgAdequate` and `ProgAdequateHLLC` soundness
statements of `LeanDev.Adequacy`, derived via the NEW-to-OLD implication
`LLBCSharp.borrowChecks_of_borrowChecksHLLC`. -/

/-- End-to-end adequacy theorem for a program whose functions borrow-check against HLLC (`BorrowChecksHLLC`). -/
theorem progAdequate_of_borrowChecksHLLC {prog : LeanDev.LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd' ∈ toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      BorrowChecksHLLC (toSymbolic prog) prog_hllc_raw fd' fd_hllc) :
    LeanDev.ProgAdequate prog :=
  LeanDev.progAdequate_of_borrowChecksHLLC hbc

/-- End-to-end HLLC adequacy theorem for a program whose functions borrow-check against HLLC (`BorrowChecksHLLC`). -/
theorem progAdequateHLLC_of_borrowChecksHLLC {prog : LeanDev.LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hbc : ∀ fd' ∈ toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      BorrowChecksHLLC (toSymbolic prog) prog_hllc_raw fd' fd_hllc)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hnodup : (prog.map LeanDev.LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LeanDev.LLBC.FunDecl.name := by
      first | rfl | decide) :
    LeanDev.ProgAdequateHLLC prog prog_hllc :=
  LeanDev.progAdequateHLLC_of_borrowChecksHLLC hbc hprog hnodup hnames

theorem progAdequate_singleton {fd : LeanDev.LLBC.FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC (toSymbolic [fd]) [fd_hllc] (toSymbolic fd) fd_hllc) :
    LeanDev.ProgAdequate [fd] :=
  progAdequate_of_borrowChecksHLLC (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_singleton] at hmem
    subst hmem
    exact ⟨fd_hllc, List.mem_singleton_self _, hbc⟩)

theorem progAdequate_pair {fd₁ fd₂ : LeanDev.LLBC.FunDecl} {fd_hllc₁ fd_hllc₂ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC (toSymbolic [fd₁, fd₂]) [fd_hllc₁, fd_hllc₂] (toSymbolic fd₁) fd_hllc₁)
    (h₂ : BorrowChecksHLLC (toSymbolic [fd₁, fd₂]) [fd_hllc₁, fd_hllc₂] (toSymbolic fd₂) fd_hllc₂) :
    LeanDev.ProgAdequate [fd₁, fd₂] :=
  progAdequate_of_borrowChecksHLLC (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨fd_hllc₁, by simp, h₁⟩
    · exact ⟨fd_hllc₂, by simp, h₂⟩)

theorem progAdequate_triple {fd₁ fd₂ fd₃ : LeanDev.LLBC.FunDecl} {fd_hllc₁ fd_hllc₂ fd_hllc₃ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC (toSymbolic [fd₁, fd₂, fd₃]) [fd_hllc₁, fd_hllc₂, fd_hllc₃] (toSymbolic fd₁) fd_hllc₁)
    (h₂ : BorrowChecksHLLC (toSymbolic [fd₁, fd₂, fd₃]) [fd_hllc₁, fd_hllc₂, fd_hllc₃] (toSymbolic fd₂) fd_hllc₂)
    (h₃ : BorrowChecksHLLC (toSymbolic [fd₁, fd₂, fd₃]) [fd_hllc₁, fd_hllc₂, fd_hllc₃] (toSymbolic fd₃) fd_hllc₃) :
    LeanDev.ProgAdequate [fd₁, fd₂, fd₃] :=
  progAdequate_of_borrowChecksHLLC (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨fd_hllc₁, by simp, h₁⟩
    · exact ⟨fd_hllc₂, by simp, h₂⟩
    · exact ⟨fd_hllc₃, by simp, h₃⟩)

end LeanDev.LLBCSharp
