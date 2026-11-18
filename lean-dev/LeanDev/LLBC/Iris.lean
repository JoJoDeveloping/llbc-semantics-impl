/-
  Top-Level Module for the `LLBC` Program Logic in Iris (`LeanDev/LLBC/Iris.lean`).

  Exports:
  - `LeanDev.LLBC.Iris.Syntax`: compilation from `LLBC` to `PL.Iris.Expr`, `RtLoc`, `ValHole`,
    `RtHole`, `RtStateLLBC`, and `countBorrowShrRes`.
  - `LeanDev.LLBC.Iris.GhostState`: direct memory refinement (`MemRefines`), separating-conjunction
    cell ownership (`valCells`, `valCellsNoAddr`, `valCellsOpt`), `ValConcretizes`, `HasHoleAddr`,
    high-level points-tos (`↦llbc`, `↦var`, `↦anon`, `↦shr`, `↦addr`, `↦llbc_fn`), and `LLBCInv`.
  - `LeanDev.LLBC.Iris.Reorg`: all four `LLBC` reorganization rules (`Reorg-End-MutBorrow`,
    `Reorg-End-SharedReservedBorrow`, `Reorg-End-SharedLoan`, `Reorg-Activate-Reserved`) proved as
    local ghost updates (`={E}=∗`) under `LLBCInv`.
  - `LeanDev.LLBC.Iris.WeakestPre`: compositional `WP` and `TWP` proof rules for all `LLBC`
    places, operands, rvalues, and statements, plus end-to-end adequacy (`llbc_adequacy`,
    `llbc_adequacy_steps`, `llbc_twp_adequacy`).
-/
import LeanDev.LLBC.Iris.Syntax
import LeanDev.LLBC.Iris.GhostState
import LeanDev.LLBC.Iris.Reorg
import LeanDev.LLBC.Iris.WeakestPre
