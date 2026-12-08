import LeanDev.Examples.Lib.AtomicMutex
import LeanDev.Examples.Lib.MutexScope

/-!
# Thread-Safe `Mutex<T>` & `AtomicBool` Umbrella Library (`Examples/Lib/Mutex.lean`)

Re-exports the split modular `Mutex<T>` / `AtomicBool` library:
- `LeanDev.Examples.Lib.AtomicMutex`: `AtomicBool` ghost state, `Mutex<T>` open `SemAdtEnv`,
  `SpecE` specs, and soundness.
- `LeanDev.Examples.Lib.MutexScope`: non-escaping scoped `mutex_with_lock` specs and soundness.
-/
