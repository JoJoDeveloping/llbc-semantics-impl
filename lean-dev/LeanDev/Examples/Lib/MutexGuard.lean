import LeanDev.Examples.Lib.MutexGuardSpecs
import LeanDev.Examples.Lib.MutexGuardSound

/-!
# `MutexGuard<'a, T>` Umbrella Library (`Examples/Lib/MutexGuard.lean`)

Re-exports the split modular `MutexGuard<'a, T>` library:
- `LeanDev.Examples.Lib.MutexGuardSpecs`: ghost state, open `SemAdtEnv`, `SpecE` specs, and
  `wp_apply` lemmas.
- `LeanDev.Examples.Lib.MutexGuardSound`: `WellFormed` and parametric `ExternFnBodySound` proofs.
-/
