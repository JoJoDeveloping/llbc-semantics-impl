# Discrepancies Between `rules.tex` (`rules.pdf`) and the Rust Interpreter (`src/llbc/`)

This document tracks discrepancies between the formal semantics in [rules.tex](rules.tex) ([rules.pdf](rules.pdf)) and the reference interpreter in [src/llbc/](src/llbc/mod.rs).

---

## Progress Checklist

| # | Status | Area | Rule / Function | Summary |
|---|---|---|---|---|
| **1** | ✅ Fixed | Reorg (`ActivateReserved`) | `Reorg-Activate-Reserved` vs `Reorg::ActivateReservedLoan` | Fixed in [src/llbc/interp/reorg.rs:70-71](src/llbc/interp/reorg.rs#L70-L71): updates `borrow_hole` to `BorrowMut(loan, inner_val)` and `loan_hole` to `LoanMut(loan)`. |
| **2** | ✅ Fixed | Reorg (`ActivateReserved`) | `Reorg-Activate-Reserved` vs `Reorg::ActivateReservedLoan` | Fixed in [src/llbc/interp/reorg.rs:67-71](src/llbc/interp/reorg.rs#L67-L71): clears both holes before checking `find_loan(loan, Any).is_none()`, then writes the activated values. |
| **3 & 4** | ✅ Fixed | Reorg (`ActivateReserved`) | `Reorg-Activate-Reserved` vs `Reorg::ActivateReservedLoan` | Fixed in [src/llbc/interp/reorg.rs:66](src/llbc/interp/reorg.rs#L66) (`!loan_hole.inside_shared_value()`), matching $\Omega[\cdot, \mathsf{borrow}^r\ \ell]$ in [rules.tex:449](rules.tex#L449) (where $\cdot$ is the first slot = `loan_hole`). |
| **5** | ❌ Spurious | Reorg (`EndMut`) | `Reorg-End-MutBorrow` vs `Reorg::EndMut` | Spurious: in $\Omega[\mathsf{loan}^m\ \ell, \cdot]$ ([rules.tex:427](rules.tex#L427)), $\cdot$ is the second slot (`borrow_hole`), which matches `!borrow_hole.inside_borrowed_value()` ([src/llbc/interp/reorg.rs:26](src/llbc/interp/reorg.rs#L26)). |
| **6** | ✅ Fixed | Reorg (`EndMut`) | `Value::can_end_mut_bor` vs `Reorg-End-MutBorrow` | Fixed in [src/llbc/interp/mod.rs:80-81](src/llbc/interp/mod.rs#L80-L81): recursive cases now call `can_end_mut_bor()`. |
| **7** | ✅ Fixed | Reorg (`EndMut` / `EndSharedBorrow`) | `inside_borrowed_value` vs `LoanShr` | Fixed in [src/llbc/interp/holes.rs:73-78](src/llbc/interp/holes.rs#L73-L78): `inside_borrowed_value()` now matches `ValueHole::BorrowMut | ValueHole::LoanShr => true`. |
| **8** | ✅ Intentional | Statements vs Reorg | `E-Reorg` vs `Statement::Reorg` | Intentional design choice; documented in the Figure 4 caption of [rules.tex:468](rules.tex#L468) ([rules.pdf](rules.pdf)). |
| **9** | ❌ Spurious | Places (`P-Sub`) | `P-Sub` vs `path_to_omegahole` | Spurious for $\xRightarrow{k}$: if `P-Sub` is taken on $\mathsf{loan}^s$, every enclosing projection/deref rule gets stuck immediately. |
| **10** | ✅ Fixed | Syntax / Literals / Copy | `Operand::UnitV`, `Value::Unit` | Fixed in [rules.tex:40](rules.tex#L40), [rules.tex:117](rules.tex#L117), [rules.tex:140](rules.tex#L140), [rules.tex:294](rules.tex#L294), [rules.tex:349](rules.tex#L349) and rebuilt in [rules.pdf](rules.pdf). |
| **11** | ✅ Fixed | Rvalues / Operators | `AssRVal::UnOp`, `AssRVal::BinOp` | Added `uop` (`-`, `¬`) and `bop` (`+`, `-`, `×`, `≤`, `=`) syntax ([rules.tex:121-126](rules.tex#L121-L126)) and rules ([rules.tex:414-444](rules.tex#L414-L444)); equality intentionally restricted to integers. |
| **12** | ✅ Intentional | Statements (`Output`) | `E-Output` vs `Statement::Output` | Intentional (no side-effects modeled in formal states); documented in the Figure 5 caption of [rules.tex:648](rules.tex#L648) ([rules.pdf](rules.pdf)). |
| **13** | ✅ Fixed | Control Flow (`If` / Ops) | `E-IfThenElse-T/F` & `strip_one_loan` on `eval_op` | Simplified in [rules.tex:547-559](rules.tex#L547-L559) ([rules.pdf](rules.pdf)) and [src/llbc/interp/mod.rs:145-150,193-199](src/llbc/interp/mod.rs#L145-L150). |
| **14** | ✅ Intentional | Loops (`Loop` / `Continue`) | `E-Loop-*` vs `Statement::Loop` & `loop_fuel` | Intentional: `loop_fuel` models the step-indexing elided from [rules.tex](rules.tex); documented in the Figure 5 caption ([rules.tex:646](rules.tex#L646), [rules.pdf](rules.pdf)). |
| **15** | ✅ Fixed | State / Variables | `State::fresh_unnamed` & `_k ↦ v_p` | Replaced global `NEXT_UNNAMED` with `State::fresh_unnamed(&self)` in [src/llbc/state.rs:48-60](src/llbc/state.rs#L48-L60) and [src/llbc/interp/mod.rs:218-219](src/llbc/interp/mod.rs#L218-L219). |
| **16** | ✅ Intentional | Functions / Stack | `Func`, `State::stack`, `Statement::Call` | Intentional placeholder stubs in Rust ([src/llbc/state.rs:45,64-72](src/llbc/state.rs#L45), [src/llbc/interp/mod.rs:239](src/llbc/interp/mod.rs#L239)) for future extensions; omitted from [rules.tex](rules.tex). |

---

All 16 items have been reviewed and resolved.
