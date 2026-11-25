/-
  Top-Level Module for the `LLBC` Program Logic in Iris (`LeanDev/LLBC/Iris.lean`).

  Exports:
  - `LeanDev.LLBC.Iris.NaCInv`: thread-pinned cancelable non-atomic invariants (`NaCInvF`, `NaCInvG`,
    `na_cinv`, `alloc_strong`, `acc`, `cancel`).
  - `LeanDev.LLBC.Iris.Syntax`: compilation from `LLBC` to `PL.Iris.Expr`, `RtLoc`, `RtStateLLBC`,
    and `ValHole` disjointness/update lemmas.
  - `LeanDev.LLBC.Iris.GhostState`: synchronization namespaces (`syncN`, `pcellN`, `unsyncN`,
    `libSyncN`, `chanN`), persistent loan addresses (`↦addr`), VerusBelt `UnsafeCell` (`PCellF`,
    `P_pcell`, `UnsafeCellPerm`), open `SemAdtEnv` (`evalTySem`, `LLBCBaseGpreS`, `LLBCBaseGS`,
    `LLBCGS`), address-free `HasValConcretizes` and `ownVal`, `ownValCells`, `shrValCells`,
    `↦mut[γt]`, `↦shr[γt]{q}`, plain-`fupd` `shareValCells`/`unshareValCells`, RustBelt
    `Send`/`Sync` theorems, hole focusing (`HasHoleAddr`, `HasShrHoleAddr`), per-thread
    `↦llbc[γt]`, `↦var[γt]`, `↦anon[γt]`, `LLBCThread γt`, `LUpd γt`, and linear checkout/checkin.
  - `LeanDev.LLBC.Iris.Reorg`: all four `LLBC` reorganization rules (`Reorg-End-MutBorrow`,
    `Reorg-End-SharedReservedBorrow`, `Reorg-End-SharedLoan`, `Reorg-Activate-Reserved`) proved as
    thread-local ghost updates (`LUpd γt E`) under `LLBCThread γt`.
  - `LeanDev.LLBC.Iris.WeakestPre`: `LTWP γt` and `LWP γt`, compositional proof rules for all
    `LLBC` places, operands, rvalues, and statements over non-atomic `PL` operations,
    `wp_call_invoke` / `wp_pl_call_invoke` / `lwp_prog_specs`, and end-to-end adequacy
    (`llbc_adequacy`, `llbc_adequacy_steps`, `llbc_twp_adequacy`).
-/
import LeanDev.LLBC.Iris.NaCInv
import LeanDev.LLBC.Iris.Syntax
import LeanDev.LLBC.Iris.GhostState
import LeanDev.LLBC.Iris.Reorg
import LeanDev.LLBC.Iris.WeakestPre
