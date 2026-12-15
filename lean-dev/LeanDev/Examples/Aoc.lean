import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Lib.VecDequeSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2018Day03Part2
import LeanDev.Examples.Aoc.Aoc2018Day03Part1
import LeanDev.Examples.Aoc.Aoc2024Day09Part1
import LeanDev.Examples.Aoc.Aoc2024Day09Part2
import LeanDev.Examples.Aoc.Aoc2024Day11
import LeanDev.Examples.Aoc.Aoc2018Day09
import LeanDev.Examples.Aoc.Aoc2024Day18

/-!
# Verified Advent of Code Benchmarks (`Examples/Aoc.lean`)

Top-level aggregator re-exporting our type-parametric unsafe `PL` containers (`Vec<τ>`,
`VecDeque<τ>`) and all **8** closed end-to-end `PL.Iris` `.NotStuck` Advent of Code benchmarks
ported from `aoc-verify` / `adventofcode-rust` (5 Rust crates, 7 AoC entry points + `IntArith`):

- `LeanDev/Examples/Lib/Vec.lean` & `VecSound.lean`: type-parametric unsafe `Vec<τ>` over `EmptyE`
- `LeanDev/Examples/Lib/VecDeque.lean` & `VecDequeSound.lean`: type-parametric unsafe 2-segment ring-buffer `VecDeque<τ>` + combined `vecAndDequeAdtEnv`
- `LeanDev/Examples/Aoc/IntArith.lean`: safe-`LLBC` `int_div_mod`, `int_div`, `int_mod`, `div2`, `mod2`, `pow10`, `num_digits10` (`int_arith_smoke_adequate`, returns `146`)
- `LeanDev/Examples/Aoc/Aoc2018Day03Part2.lean`: 2018 Day 03 Part 2 disjoint rectangle claim (`wp_part2`, `main_aoc2018_day03_part2_adequate`, asserts `Some 3`)
- `LeanDev/Examples/Aoc/Aoc2018Day03Part1.lean` (with `Part1Sort` & `Part1BTree`): 2018 Day 03 Part 1 2D sweep-line + sorted-`Vec` `BTreeMap` (`wp_part1`, `wp_part1_bbox`, `main_aoc2018_day03_part1_adequate`, asserts `4`)
- `LeanDev/Examples/Aoc/Aoc2024Day09Part1.lean`: 2024 Day 09 Part 1 two-pointer disk block compaction (`wp_part1`, `main_aoc2024_day09_part1_adequate`, asserts `1928`)
- `LeanDev/Examples/Aoc/Aoc2024Day09Part2.lean`: 2024 Day 09 Part 2 10-bucket `Vec<Vec<Int>>` min-priority-queue whole-file compaction (`wp_part2`, `main_aoc2024_day09_part2_adequate`, asserts `2858`)
- `LeanDev/Examples/Aoc/Aoc2024Day11.lean`: 2024 Day 11 self-recursive `ITree.mrec` memoized `blink` with 16-bucket `Vec<Vec<Entry>>` `HashMap` + `750,000`-entry `fast_cache` (`wp_blink`, `wp_blink_list`, `main_aoc2024_day11_adequate`, asserts `22`)
- `LeanDev/Examples/Aoc/Aoc2018Day09.lean`: 2018 Day 09 two-`VecDeque<Int>` zipper + `deque_swap` + 16-bucket `HashMap` marble game (`wp_play`, `main_aoc2018_day09_adequate`, asserts `32`)
- `LeanDev/Examples/Aoc/Aoc2024Day18.lean`: 2024 Day 18 `VecDeque` BFS shortest path + binary search over corruptions (`wp_bfs`, `wp_bfs_71`, `wp_first_blocking`, `wp_first_blocking_71`, `main_aoc2024_day18_adequate`, asserts `22` and `(6, 1)`)
-/

namespace LeanDev.LLBC.Aoc

/-- Combined executable printer across all 7 Advent of Code verified benchmarks. -/
def example_aoc : IO Unit := do
  Aoc2018Day03.example_aoc2018_day03_part2
  Aoc2018Day03.Part1.example_aoc2018_day03_part1
  Aoc2024Day09.example_aoc2024_day09_part1
  Aoc2024Day09.Part2.example_aoc2024_day09_part2
  Aoc2024Day11.example_aoc2024_day11
  Aoc2018Day09.example_aoc2018_day09
  Aoc2024Day18.example_aoc2024_day18

/-- Umbrella end-to-end Iris `.NotStuck` `PL` adequacy conjunction across all **8**
    Advent of Code verified entry points (`IntArith` smoke + all 7 AoC benchmarks). -/
theorem aoc_all_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "int_arith_smoke" [])
      (initPLRtState IntArith.intArithSmokeProg)
      (fun v _ => v = .val [.lit (.int 146)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2018Day03.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2018Day03.Part1.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day09.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day09.Part2.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day11.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2018Day09.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day18.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  ⟨IntArith.int_arith_smoke_adequate,
   Aoc2018Day03.main_aoc2018_day03_part2_adequate,
   Aoc2018Day03.Part1.main_aoc2018_day03_part1_adequate,
   Aoc2024Day09.main_aoc2024_day09_part1_adequate,
   Aoc2024Day09.Part2.main_aoc2024_day09_part2_adequate,
   Aoc2024Day11.main_aoc2024_day11_adequate,
   Aoc2018Day09.main_aoc2018_day09_adequate,
   Aoc2024Day18.main_aoc2024_day18_adequate⟩

#print axioms aoc_all_adequate

end LeanDev.LLBC.Aoc
