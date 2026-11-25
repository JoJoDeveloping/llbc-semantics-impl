/-
  Equivalence between the fuel-indexed big-step semantics of `PL` (`LeanDev/PL/Semantics.lean`)
  and the small-step operational semantics of `PL.Iris` (`LeanDev/PL/Iris/Semantics.lean`).
-/
import LeanDev.PL.Syntax
import LeanDev.PL.Iris.SemanticFacts

namespace LeanDev.PL.Iris

open Iris.ProgramLogic
open Iris.ProgramLogic.Language.Notation
open Iris.ProgramLogic.EctxLanguage.Notation

/-! ## Section 1: 2-Step Non-Atomic Load/Store Equivalence on All-Idle States (`RtMem.ofMem`) -/

theorem beginReadPrefix_ofPLVal {blk v : PLVal} {sz : Nat}
    (htake : PLVal.takeExact blk sz = some v) :
    ∃ mcs₁,
      RtMem.beginReadPrefix (RtMem.ofPLVal blk) sz = some mcs₁ ∧
      RtMem.endReadPrefix mcs₁ sz = some (v, RtMem.ofPLVal blk) := by
  induction sz generalizing blk v with
  | zero =>
    simp only [PLVal.takeExact, Option.some.injEq] at htake
    subst htake
    exact ⟨RtMem.ofPLVal blk, rfl, rfl⟩
  | succ sz ih =>
    cases blk with
    | nil => simp [PLVal.takeExact] at htake
    | cons c rest =>
      simp only [PLVal.takeExact, Option.map_eq_some_iff] at htake
      rcases htake with ⟨v', hv', rfl⟩
      obtain ⟨mcs₁, hb, he⟩ := ih hv'
      refine ⟨{ val := c, state := .reading ⟨1, Nat.zero_lt_one⟩ } :: mcs₁, ?_, ?_⟩
      · simp only [RtMem.beginReadPrefix, RtMem.ofPLVal, RtMem.cellOfIdle, List.map_cons,
          MemCell.beginRead?, AccessState.beginRead?_idle, Option.map_some, bind, Option.bind_some]
        rw [show RtMem.beginReadPrefix (List.map RtMem.cellOfIdle rest) sz = some mcs₁ from hb]
        rfl
      · simp only [RtMem.endReadPrefix, MemCell.endRead?, AccessState.endRead?_reading_one,
          Option.map_some, bind, Option.bind_some]
        rw [he]; rfl

theorem beginReadSliceList_ofPLVal {blk v : PLVal} {off sz : Nat}
    (hget : PLVal.getSlice blk off sz = some v) :
    ∃ mcs₁,
      RtMem.beginReadSliceList (RtMem.ofPLVal blk) off sz = some mcs₁ ∧
      RtMem.endReadSliceList mcs₁ off sz = some (v, RtMem.ofPLVal blk) := by
  induction off generalizing blk with
  | zero =>
    simp only [PLVal.getSlice_zero] at hget
    exact beginReadPrefix_ofPLVal hget
  | succ off ih =>
    cases blk with
    | nil => simp [PLVal.getSlice] at hget
    | cons c rest =>
      simp only [PLVal.getSlice_cons_succ] at hget
      obtain ⟨mcs₁, hb, he⟩ := ih hget
      refine ⟨RtMem.cellOfIdle c :: mcs₁, ?_, ?_⟩
      · simp [RtMem.beginReadSliceList, RtMem.ofPLVal]
        exact hb
      · simp [RtMem.endReadSliceList, RtMem.ofPLVal]
        exact he

theorem beginWritePrefix_ofPLVal {blk v blk' : PLVal}
    (hrep : PLVal.replacePrefix blk v = some blk') :
    ∃ mcs₁,
      RtMem.beginWritePrefix (RtMem.ofPLVal blk) v.length = some mcs₁ ∧
      RtMem.endWritePrefix mcs₁ v = some (RtMem.ofPLVal blk') := by
  induction v generalizing blk blk' with
  | nil =>
    simp only [PLVal.replacePrefix, Option.some.injEq] at hrep
    subst hrep
    exact ⟨RtMem.ofPLVal blk, rfl, rfl⟩
  | cons c rest ih =>
    cases blk with
    | nil => simp [PLVal.replacePrefix] at hrep
    | cons c₀ rest₀ =>
      simp only [PLVal.replacePrefix, Option.map_eq_some_iff] at hrep
      rcases hrep with ⟨rest', hrep', rfl⟩
      obtain ⟨mcs₁, hb, he⟩ := ih hrep'
      refine ⟨{ val := c₀, state := .writing } :: mcs₁, ?_, ?_⟩
      · simp only [RtMem.beginWritePrefix, RtMem.ofPLVal, RtMem.cellOfIdle, List.map_cons,
          List.length_cons, MemCell.beginWrite?, AccessState.beginWrite?_idle,
          Option.map_some, bind, Option.bind_some]
        rw [show RtMem.beginWritePrefix (List.map RtMem.cellOfIdle rest₀) rest.length = some mcs₁ from hb]
        rfl
      · simp only [RtMem.endWritePrefix, MemCell.endWrite?_writing, bind, Option.bind_some]
        rw [he]; rfl

theorem beginWriteSliceList_ofPLVal {blk v blk' : PLVal} {off : Nat}
    (hset : PLVal.setSlice blk off v = some blk') :
    ∃ mcs₁,
      RtMem.beginWriteSliceList (RtMem.ofPLVal blk) off v.length = some mcs₁ ∧
      RtMem.endWriteSliceList mcs₁ off v = some (RtMem.ofPLVal blk') := by
  induction off generalizing blk blk' with
  | zero =>
    simp only [PLVal.setSlice_zero] at hset
    exact beginWritePrefix_ofPLVal hset
  | succ off ih =>
    cases blk with
    | nil => simp [PLVal.setSlice] at hset
    | cons c rest =>
      simp only [PLVal.setSlice_cons_succ, Option.map_eq_some_iff] at hset
      rcases hset with ⟨rest', hset', rfl⟩
      obtain ⟨mcs₁, hb, he⟩ := ih hset'
      refine ⟨RtMem.cellOfIdle c :: mcs₁, ?_, ?_⟩
      · simp [RtMem.beginWriteSliceList, RtMem.ofPLVal]
        exact hb
      · simp [RtMem.endWriteSliceList, RtMem.ofPLVal]
        exact he

/-- On an all-idle state `RtMem.ofMem m`, a valid `Mem.readSlice` lifts to a 2-step
    `beginLoadS` → `endLoadS` small-step trace returning to the same state. -/
theorem load_two_steps_of_readSlice (fns : FnEnv) {m : Mem} {addr : Addr} {sz : Nat} {v : PLVal}
    (hread : Mem.readSlice m addr sz = some v) :
    ∃ σ₁,
      HeadStep (.load (.val (.val [.ptr addr])) sz) { fns := fns, heap := RtMem.ofMem m } []
        (.endLoad addr sz) σ₁ [] ∧
      HeadStep (.endLoad addr sz) σ₁ []
        (.val (.val v)) { fns := fns, heap := RtMem.ofMem m } [] := by
  simp only [Mem.readSlice] at hread
  cases hblk : Mem.get? m addr.blockId with
  | none => rw [hblk] at hread; simp at hread
  | some blk =>
    rw [hblk] at hread
    obtain ⟨mcs₁, hb, he⟩ := beginReadSliceList_ofPLVal hread
    have hblk_rt : RtMem.get? (RtMem.ofMem m) addr.blockId = some (RtMem.ofPLVal blk) := by
      simp [Mem.get?] at hblk; simp [hblk]
    let heap₁ := RtMem.set (RtMem.ofMem m) addr.blockId mcs₁
    have hbegin : RtMem.beginReadSlice (RtMem.ofMem m) addr sz = some heap₁ := by
      simp [RtMem.beginReadSlice, hblk_rt, hb, heap₁]
    have hget₁ : RtMem.get? heap₁ addr.blockId = some mcs₁ := by
      simp [heap₁]
    have hset₁ : RtMem.set heap₁ addr.blockId (RtMem.ofPLVal blk) = RtMem.ofMem m := by
      ext bi
      by_cases hbi : bi = addr.blockId
      · subst hbi; simp [heap₁, hblk_rt]
      · simp [heap₁, beq_false_of_ne hbi]
    have hend : RtMem.endReadSlice heap₁ addr sz = some (v, RtMem.ofMem m) := by
      simp [RtMem.endReadSlice, hget₁, he, hset₁]
    exact ⟨{ fns := fns, heap := heap₁ }, .beginLoadS hbegin, .endLoadS hend⟩

/-- On an all-idle state `RtMem.ofMem m`, a valid non-empty `Mem.writeSlice` lifts to a 2-step
    `beginStoreS` → `endStoreS` small-step trace ending in `RtMem.ofMem m'`. -/
theorem store_two_steps_of_writeSlice (fns : FnEnv) {m m' : Mem} {addr : Addr} {v : PLVal}
    (hne : v ≠ [])
    (hwrite : Mem.writeSlice m addr v = some m') :
    ∃ σ₁,
      HeadStep (.store (.val (.val [.ptr addr])) (.val (.val v))) { fns := fns, heap := RtMem.ofMem m } []
        (.endStore addr v) σ₁ [] ∧
      HeadStep (.endStore addr v) σ₁ []
        (.val .unit) { fns := fns, heap := RtMem.ofMem m' } [] := by
  simp only [Mem.writeSlice] at hwrite
  cases hblk : Mem.get? m addr.blockId with
  | none => rw [hblk] at hwrite; simp at hwrite
  | some blk =>
    rw [hblk] at hwrite
    dsimp only at hwrite
    cases hset : PLVal.setSlice blk addr.offset v with
    | none => rw [hset] at hwrite; simp at hwrite
    | some blk' =>
      rw [hset] at hwrite
      simp only [Option.some.injEq] at hwrite
      subst hwrite
      obtain ⟨mcs₁, hb, he⟩ := beginWriteSliceList_ofPLVal hset
      have hblk_rt : RtMem.get? (RtMem.ofMem m) addr.blockId = some (RtMem.ofPLVal blk) := by
        simp [Mem.get?] at hblk; simp [hblk]
      let heap₁ := RtMem.set (RtMem.ofMem m) addr.blockId mcs₁
      have hbegin : RtMem.beginWriteSlice (RtMem.ofMem m) addr v.length = some heap₁ := by
        simp [RtMem.beginWriteSlice, hblk_rt, hb, heap₁]
      have hget₁ : RtMem.get? heap₁ addr.blockId = some mcs₁ := by
        simp [heap₁]
      have hset₁ : RtMem.set heap₁ addr.blockId (RtMem.ofPLVal blk') = RtMem.ofMem (Mem.set m addr.blockId blk') := by
        ext bi
        by_cases hbi : bi = addr.blockId
        · subst hbi; simp [heap₁, Mem.set, Iris.Std.LawfulPartialMap.get?_insert_eq (M := MemF)]
        · simp [heap₁, Mem.set, beq_false_of_ne hbi, Iris.Std.LawfulPartialMap.get?_insert_ne (M := MemF) (Ne.symm hbi)]
      have hend : RtMem.endWriteSlice heap₁ addr v = some (RtMem.ofMem (Mem.set m addr.blockId blk')) := by
        simp [RtMem.endWriteSlice, hget₁, he, hset₁]
      exact ⟨{ fns := fns, heap := heap₁ }, .beginStoreS hne hbegin, .endStoreS hend⟩

/-! ## Section 3: Call Frame Equivalence (`PassArgs` / `InitVars` / `DropVars` / `PopReturn` ↔ `initCallFrame` / `popCallFrame`) -/

/-- Association-list lookup for `(Var × BlockId)` bindings. -/
def lookupVarBlock : List (Var × BlockId) → Var → Option BlockId
  | [], _ => none
  | (y, bi) :: rest, x => if x == y then some bi else lookupVarBlock rest x

@[simp]
theorem lookupVarBlock_nil (x : Var) : lookupVarBlock [] x = none := rfl

@[simp]
theorem lookupVarBlock_cons (y : Var) (bi : BlockId) (rest : List (Var × BlockId)) (x : Var) :
    lookupVarBlock ((y, bi) :: rest) x = if x == y then some bi else lookupVarBlock rest x := rfl

theorem lookupVarBlock_append_singleton {bs : List (Var × BlockId)} {x : Var} {bi : BlockId}
    (hnone : lookupVarBlock bs x = none) (y : Var) :
    lookupVarBlock (bs ++ [(x, bi)]) y = if y == x then some bi else lookupVarBlock bs y := by
  induction bs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨z, b⟩
    simp only [lookupVarBlock_cons] at hnone ⊢
    by_cases hxz : x = z
    · subst hxz; simp at hnone
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hnone
      by_cases hyz : y = z
      · subst hyz
        have hyx : (y == x) = false := beq_false_of_ne (Ne.symm hxz)
        simp [hyx]
      · simp [beq_false_of_ne hyz, ih hnone]

/-! ## Section 4: Statement and Program Equivalence -/

/-! ## Top-Level Equivalence Theorems -/

end LeanDev.PL.Iris
