import LeanDev.Examples.Lib.SpawnSpecs
import LeanDev.Examples.Lib.SpawnSound

/-!
# `thread::spawn` & `thread::scope` Umbrella Library (`Examples/Lib/Spawn.lean`)

Re-exports the split modular `thread::spawn` / `thread::scope` library:
- `LeanDev.Examples.Lib.SpawnSpecs`: ghost state, `JoinHandle`/`Scope` open `SemAdtEnv`,
  `SpecE` specs, and `wp_apply` lemmas.
- `LeanDev.Examples.Lib.SpawnSound`: `WellFormed` and parametric `ExternFnBodySound` proofs.
-/
