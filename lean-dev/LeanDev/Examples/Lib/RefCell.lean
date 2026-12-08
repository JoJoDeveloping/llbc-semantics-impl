import LeanDev.Examples.Lib.RefCellSpecs
import LeanDev.Examples.Lib.RefCellSound

/-!
# `RefCell<T>` Umbrella Library (`Examples/Lib/RefCell.lean`)

Re-exports the split modular `RefCell<T>` library:
- `LeanDev.Examples.Lib.RefCellSpecs`: ghost state, open `SemAdtEnv`, signatures, `PL` decls,
  and `SpecE` specs.
- `LeanDev.Examples.Lib.RefCellSound`: `WellFormed` and parametric `ExternFnBodySound` proofs.
-/
