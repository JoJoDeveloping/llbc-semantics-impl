import LeanDev.Translation.Syntax
import LeanDev.Adequacy

namespace LeanDev.LLBCSharp

/-! ## End-to-End Adequacy of HLLC Borrow-Checked Programs

The theorems below connect the HLLC functional translation and borrow-checker (`translateFunDecl?` →
`borrowChecksHLLC_of_translateFunDecl?`) to the `ProgAdequate` and `ProgAdequateHLLC` soundness
statements of `LeanDev.Adequacy` (`LeanDev.progAdequate_of_borrowChecksHLLC` and
`LeanDev.progAdequateHLLC_of_borrowChecksHLLC`). -/

/-- End-to-end adequacy theorem for a program whose functions borrow-check against HLLC (`BorrowChecksHLLC`). -/
theorem progAdequate_of_borrowChecksHLLC {prog : LeanDev.LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd' ∈ toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      BorrowChecksHLLC (toSymbolic prog) prog_hllc_raw fd' fd_hllc)
    (hnodup : (prog.map LeanDev.LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LeanDev.LLBC.FunDecl.name := by
      first | rfl | decide) :
    LeanDev.ProgAdequate prog :=
  LeanDev.progAdequate_of_borrowChecksHLLC hbc hnodup hnames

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

end LeanDev.LLBCSharp
