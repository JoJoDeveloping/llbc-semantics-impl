import LeanDev.Examples.Lib.RefMutSpecs
import LeanDev.Examples.Lib.RefMutSound

/-!
# `RefMut<'a, T>` Umbrella Library (`Examples/Lib/RefMut.lean`)

Re-exports the split modular `RefMut<'a, T>` library:
- `LeanDev.Examples.Lib.RefMutSpecs`: ghost state, open `SemAdtEnv`, `SpecE` specs, and
  `wp_apply` lemmas.
- `LeanDev.Examples.Lib.RefMutSound`: `WellFormed` and parametric `ExternFnBodySound` proofs.
-/
