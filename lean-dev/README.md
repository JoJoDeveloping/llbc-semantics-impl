# lean-dev

A "toy" version of AeneasBelt. This version is complete, but against a somewhat "toy" semantics.

The workflow here is best understood by looking at `lean-dev/LeanDev/Examples/CallChoose.lean`:
* One writes a LLBC program.
* This program is compiled down to PL, by erasing references. This compilation plus the PL semantics are the TCB.
* We can then run the Aeneas meta-program `##compile_llbc_prog`. This creates Lean definitions for the LLBC program, along with a correctness proof.
  You can run e.g. `#print choose` to see this.
* We then write proofs about these programs.
* In the end, the adequacy shows that these proofs are meaningful against the PL semantics: The program is proven not to panic.

For verifying unsafe code, one has to write the PL program directly, since LLBC does not have the syntax to express unsafe operations.

We have several examples, many involving unsafe code.
See `lean-dev/LeanDev/Examples`.
The largest examples are in `lean-dev/LeanDev/Examples/Aoc` and are inspired by the Advent of Code solutions of Michel Kraemer. See that folder's README.