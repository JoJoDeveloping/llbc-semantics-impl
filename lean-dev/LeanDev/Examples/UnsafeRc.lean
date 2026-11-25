import LeanDev.Examples.UnsafeCellAndCell
import LeanDev.UnsafeAutomation
import Iris.Algebra.Lib.DFracAgree

/-!
# `Rc<T>` Open `SemAdtEnv` Library & Composed `Rc<Cell<Int>>` + `Cell<Rc<Int>>` Demos

This module builds on `LeanDev.Examples.UnsafeCellAndCell.PartB` (`CellGpreS`, `cellSpec`,
`cellSemAdtEntry`, `cellMagicSpecs`) and delivers:

1. **Composable Ghost State (`RcGpreS`, `RcCellS`)**:
   - `RcRegF`: `Agree` on `(ThreadId, BlockId, γ_cl, γ_dr, γ_dead, hv_inner)` (`!Send`, `!Sync`).
   - `RcCloneMapF`: `GhostMap Nat Unit` tracking live clone tokens `cid`.
   - `RcDerefMapF`: `GhostMap Nat (Qp × Nat × Qp)` tracking active `rc_deref` borrows.
   - `RcDeadF`: `DFracAgree Bool` tracking liveness (`rcAlive` / `rcDead`).
2. **Open `SemAdtEnv` for `Rc<T>` (`!Freeze`, `!Send`, `!Sync`) & Composed `rcCellAdtEnv`**:
   - `rcSpec (τ : LLBC.Ty)` (`sizeof = 1`, `model = .prod .nat .nat`).
   - 100% `Timeless` `rcAdtOwn` / `rcAdtShr` with 0-step `share`/`unshare`.
   - Composed `rcCellAdtEnv` (`Cell + Rc`) with `HasCellAdtEnv`, `HasRcAdtEnv`, and `WellFormedSemAdtEnv`.
3. **Dual-Invariant `RcCtx` & `SpecE` (`domain := "rc"`)**:
   - `NonAtomicInvariant.inv γt.naPool (unsyncN .@ rcid)` for the non-atomic refcount cell & `cloneMap`.
   - `inv (libSyncN .@ rcid)` for block-size token, `derefMap`, and `I_T.shr` (stripped of `▷` on
     `rc_drop` at `count = 1` via `wp_atomic` around `wp_end_load`, and merged under `▷` on `rc_deref`
     closing in 0 steps without `LLBCThread`).
4. **Parametric `ExternFnBodySound` Proofs**:
   - `rcNew_externFnBodySound`, `rcClone_externFnBodySound`,
     `rcDeref_externFnBodySound` (`emitBack := false`), `rcDrop_externFnBodySound`.
5. **End-to-End Composed `PL` Adequacy Demos**:
   - `rc_cell_adequate` (`Rc<Cell<Int>>` shared interior mutability, returning `42` and cleanly
     dropping the inner `Cell` on final `rc_drop`).
   - `cell_rc_adequate` (`Cell<Rc<Int>>` swapping owned `!Send` `Rc` handles inside a `Cell`,
     returning `106`).
-/

namespace LeanDev.LLBC.UnsafeRc

open LeanDev
open LeanDev.UnsafeAutomation
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.UnsafeCellAndCell.PartB
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Composable Ghost State (`RcGpreS`, `RcCellS`) -/

section GhostState

abbrev NatMapF (V : Type) : Type := Std.ExtTreeMap Nat V compare

abbrev RcRegF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.Iris.Agree
      (_root_.Iris.DiscreteO
        (LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal)))

abbrev RcCloneMapF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.HeapView Nat (_root_.Iris.Agree (_root_.Iris.DiscreteO Unit)) NatMapF)

abbrev RcDerefMapF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView Nat (_root_.Iris.Agree (_root_.Iris.DiscreteO (_root_.Iris.Qp × Nat × _root_.Iris.Qp))) NatMapF)

abbrev RcDeadF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Bool))

/-- Composable functor presence class for `Rc<T>` ghost resources. -/
class RcGpreS (GF : BundledGFunctors) where
  rcRegElem : _root_.Iris.ElemG GF RcRegF
  rcCloneElem : _root_.Iris.GhostMapG GF Nat Unit NatMapF
  rcDerefElem : _root_.Iris.GhostMapG GF Nat (_root_.Iris.Qp × Nat × _root_.Iris.Qp) NatMapF
  rcDeadElem : _root_.Iris.ElemG GF RcDeadF

attribute [reducible, instance] RcGpreS.rcRegElem
attribute [reducible, instance] RcGpreS.rcCloneElem
attribute [reducible, instance] RcGpreS.rcDerefElem
attribute [reducible, instance] RcGpreS.rcDeadElem

/-- Canonical `BundledGFunctors` extending `CellS` (`0..13`) at indices `14..17` with `Rc` CMRAs. -/
def RcCellS : BundledGFunctors
  | 14 => ⟨RcRegF⟩
  | 15 => ⟨RcCloneMapF⟩
  | 16 => ⟨RcDerefMapF⟩
  | 17 => ⟨RcDeadF⟩
  | k => CellS k

instance instRcGpreS_RcCellS : RcGpreS RcCellS where
  rcRegElem := ⟨14, rfl⟩
  rcCloneElem := ⟨⟨15, rfl⟩⟩
  rcDerefElem := ⟨⟨16, rfl⟩⟩
  rcDeadElem := ⟨17, rfl⟩

instance instCellGpreS_RcCellS : CellGpreS RcCellS where
  cellElem := ⟨13, rfl⟩

instance instLLBCBaseGpreS_RcCellS : LLBC.Iris.LLBCBaseGpreS .hasLC RcCellS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨6, rfl⟩
  loc_pre := ⟨⟨7, rfl⟩⟩
  loanAddrElem := ⟨8, rfl⟩
  pcellElem := ⟨9, rfl⟩
  naCInvG := { inv := ⟨10, rfl⟩, slot := ⟨11, rfl⟩ }
  cinvG := ⟨⟨12, rfl⟩⟩

section GhostLemmas

variable {GF : BundledGFunctors} [R : RcGpreS GF]

def rcReg (rcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    IProp GF :=
  _root_.Iris.iOwn (E := R.rcRegElem) rcid (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk info))

instance instTimelessRcReg (rcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (rcReg rcid info) := by
  unfold rcReg; infer_instance

instance instPersistentRcReg (rcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    BI.Persistent (PROP := IProp GF) (rcReg rcid info) := by
  unfold rcReg; infer_instance

theorem rcReg_alloc
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    ⊢@{IProp GF} |==> ∃ rcid : _root_.Iris.GName, rcReg rcid info :=
  _root_.Iris.iOwn_alloc (E := R.rcRegElem)
    (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk info))
    _root_.Iris.Agree.toAgree_valid

theorem rcReg_agree {rcid : _root_.Iris.GName}
    {i₁ i₂ : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal} :
    ⊢@{IProp GF} rcReg rcid i₁ -∗ rcReg rcid i₂ -∗ ⌜i₁ = i₂⌝ := by
  unfold rcReg
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.rcRegElem) (γ := rcid)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv))

def rcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) : IProp GF :=
  γ_cl ↪◯MAP[cid]{.own q} ()

instance instTimelessRcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (rcCloneTok γ_cl cid q) := by
  unfold rcCloneTok; infer_instance

instance instFractionalRcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) :
    Fractional (PROP := IProp GF) (fun q => rcCloneTok γ_cl cid q) :=
  _root_.Iris.ghost_map_elem_fractional γ_cl cid ()

instance instAsFractionalRcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) :
    AsFractional (PROP := IProp GF) (rcCloneTok γ_cl cid q) ioΦ
      (fun p => rcCloneTok γ_cl cid p) ioq q :=
  fractional_as_fractional (Φ := fun p => rcCloneTok γ_cl cid p) q

theorem rcCloneTok_gt_one_false {γ_cl : _root_.Iris.GName} {cid : Nat} {q : _root_.Iris.Qp} :
    ⊢@{IProp GF} rcCloneTok γ_cl cid 1 -∗ rcCloneTok γ_cl cid q -∗ False := by
  unfold rcCloneTok
  iintro H1 H2
  icombine H1 H2 gives ⟨%hv, -⟩
  exact absurd (_root_.Iris.DFrac.valid_own_op hv) (by have := q.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)

def rcDerefTok (γ_dr : _root_.Iris.GName) (did : Nat)
    (info : _root_.Iris.Qp × Nat × _root_.Iris.Qp) : IProp GF :=
  γ_dr ↪◯MAP[did] info

instance instTimelessRcDerefTok (γ_dr : _root_.Iris.GName) (did : Nat)
    (info : _root_.Iris.Qp × Nat × _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (rcDerefTok γ_dr did info) := by
  unfold rcDerefTok; infer_instance

def rcAlive (γ_dead : _root_.Iris.GName) (q : _root_.Iris.Qp) : IProp GF :=
  _root_.Iris.iOwn (E := R.rcDeadElem) γ_dead
    (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own q) ⟨true⟩ :
      RcDeadF.ap (IProp GF))

def rcDead (γ_dead : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := R.rcDeadElem) γ_dead
    (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ :
      RcDeadF.ap (IProp GF))

instance instTimelessRcAlive (γ_dead : _root_.Iris.GName) (q : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (rcAlive γ_dead q) := by
  unfold rcAlive; infer_instance

instance instTimelessRcDead (γ_dead : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (rcDead γ_dead) := by
  unfold rcDead; infer_instance

instance instPersistentRcDead (γ_dead : _root_.Iris.GName) :
    BI.Persistent (PROP := IProp GF) (rcDead γ_dead) := by
  unfold rcDead; infer_instance

theorem rcAlive_alloc :
    ⊢@{IProp GF} |==> ∃ γ_dead : _root_.Iris.GName,
      rcAlive γ_dead (1 : _root_.Iris.Qp).half ∗ rcAlive γ_dead (1 : _root_.Iris.Qp).half := by
  have hv : ✓ ((_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF))) := by
    rw [← _root_.Iris.DFracAgree.mk_op]
    exact ⟨by change ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half).val ≤ 1
              rw [_root_.Iris.Qp.half_add_half]; decide,
           _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := R.rcDeadElem)
      ((_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF))) hv) with ⟨%γ_dead, Hown⟩
  icases (_root_.Iris.iOwn_op (E := R.rcDeadElem)).mp $$ Hown with ⟨H1, H2⟩
  imodintro
  iexists γ_dead
  unfold rcAlive
  iframe H1 H2

theorem rcAlive_dead_false {γ_dead : _root_.Iris.GName} {q : _root_.Iris.Qp} :
    ⊢@{IProp GF} rcAlive γ_dead q -∗ rcDead γ_dead -∗ False := by
  unfold rcAlive rcDead
  iintro Ha Hd
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.rcDeadElem) (γ := γ_dead)) $$ [$Ha $Hd]
  ipureintro
  obtain ⟨_, heq⟩ := (_root_.Iris.DFracAgree.op_valid).mp hv
  exact absurd (congrArg _root_.Iris.DiscreteO.car heq) (by decide)

theorem rcAlive_persist {γ_dead : _root_.Iris.GName} :
    ⊢@{IProp GF} rcAlive γ_dead (1 : _root_.Iris.Qp).half -∗
      rcAlive γ_dead (1 : _root_.Iris.Qp).half ==∗ rcDead γ_dead := by
  unfold rcAlive rcDead
  iintro H1 H2
  have heq :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) =
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨true⟩ := by
    rw [← _root_.Iris.DFracAgree.mk_op]
    change _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
      (.own ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half)) ⟨true⟩ = _
    rw [_root_.Iris.Qp.half_add_half]
  have hupd1 :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨false⟩ :=
    @_root_.Iris.Update.exclusive _ _ _ _ _root_.Iris.DFracAgree.mk_exclusive
      (_root_.Iris.DFracAgree.mk_valid.mpr _root_.Iris.DFrac.valid_own_one)
  have hupd2 :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨false⟩ :
        RcDeadF.ap (IProp GF)) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ :=
    _root_.Iris.DFracAgree.persist
  have hupd :
      ((_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF))) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ := by
    rw [heq]; exact _root_.Iris.Update.trans hupd1 hupd2
  iapply (_root_.Iris.iOwn_update_op (E := R.rcDeadElem) hupd)
  iframe H1 H2

end GhostLemmas

end GhostState

/-! ## Section 2: `Rc<T>` Open `SemAdtEnv` (`rcSpec`, `rcAdtEnv`) & Composed `rcCellAdtEnv` -/

section OpenAdt

/-- `LLBC.AdtSpec` for `Rc<τ>`: `!Freeze`, `!Send`, `!Sync`,
    `sizeof = 1` (`szMinusOne = 0`), logical model `.prod .nat .nat` carrying `(rcid, cid)`. -/
def rcSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "Rc" (.cons τ .nil) 0 (.prod .nat .nat)
    { isFreeze := false, isSend := false, isSync := false }

@[simp]
theorem rcSpec_sizeof (τ : LLBC.Ty) : (rcSpec τ).sizeof = 1 := rfl

/-- Pure list-key helpers for `clones : List Nat` and `derefs : List (Nat × Qp × Nat × Qp)`. -/
def freshNatKey : List Nat → Nat
  | [] => 0
  | x :: rest => max (x + 1) (freshNatKey rest)

private theorem lt_freshNatKey : ∀ (xs : List Nat) (y : Nat), y ∈ xs → y < freshNatKey xs
  | [], _, hy => by cases hy
  | z :: zs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hzs
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_freshNatKey zs y hzs) (Nat.le_max_right _ _)

theorem freshNatKey_not_mem (xs : List Nat) : freshNatKey xs ∉ xs :=
  fun hm => Nat.lt_irrefl _ (lt_freshNatKey xs _ hm)

def clonesToMap : List Nat → NatMapF Unit
  | [] => _root_.Iris.Std.PartialMap.empty
  | c :: rest => _root_.Iris.Std.PartialMap.insert (clonesToMap rest) c ()

theorem clonesToMap_get?_iff (xs : List Nat) (c : Nat) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF) (clonesToMap xs) c = some () ↔ c ∈ xs := by
  induction xs with
  | nil =>
    simp only [clonesToMap]
    change _root_.Iris.Std.PartialMap.get? (M := NatMapF) ∅ c = some () ↔ c ∈ []
    rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]
    simp
  | cons hd tl ih =>
    simp only [clonesToMap]
    by_cases heq : hd = c
    · subst heq
      rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_eq (M := NatMapF) rfl]
      simp
    · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) heq, ih]
      exact ⟨fun h => List.Mem.tail _ h,
        fun h => (List.mem_cons.mp h).elim (fun hhd => absurd hhd.symm heq) id⟩

private theorem nodup_filter_nat (xs : List Nat) (k : Nat) (hnd : xs.Nodup) :
    (xs.filter (· != k)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
    · exact ih hnd.2

theorem clonesToMap_delete_eq (xs : List Nat) (c : Nat) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (clonesToMap xs) c =
      clonesToMap (xs.filter (· != c)) := by
  apply (_root_.Iris.Std.LawfulPartialMap.equiv_iff_eq (M := NatMapF)).mp
  intro k
  by_cases hk : k = c
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl]
    symm
    cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (clonesToMap (xs.filter (· != k))) k with
    | none => rfl
    | some u =>
      cases u
      have hm := (clonesToMap_get?_iff _ k).mp h
      have hflt := (List.mem_filter.mp hm).2
      simp at hflt
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    cases h1 : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (clonesToMap xs) k <;>
    cases h2 : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (clonesToMap (xs.filter (· != c))) k
    · rfl
    · exfalso
      rename_i u; cases u
      have hm := (clonesToMap_get?_iff _ k).mp h2
      have hm1 := (clonesToMap_get?_iff xs k).mpr (List.mem_filter.mp hm).1
      rw [h1] at hm1; cases hm1
    · exfalso
      rename_i u; cases u
      have hm := (clonesToMap_get?_iff xs k).mp h1
      have hne_kc : k ≠ c := hk
      have hm2 := (clonesToMap_get?_iff (xs.filter (fun x => x != c)) k).mpr
        (List.mem_filter.mpr ⟨hm, by simp [bne_iff_ne, hne_kc]⟩)
      change _root_.Iris.Std.PartialMap.get? (M := NatMapF)
          (clonesToMap (xs.filter (fun x => x != c))) k = some () at hm2
      rw [h2] at hm2; cases hm2
    · rename_i u1 u2; cases u1; cases u2; rfl

private theorem filter_not_mem_nat :
    ∀ (xs : List Nat) (c : Nat), c ∉ xs → xs.filter (· != c) = xs
  | [], _, _ => rfl
  | x :: xs, c, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    have hne : x ≠ c := Ne.symm hnot.1
    simp [bne_iff_ne, hne, filter_not_mem_nat xs c hnot.2]

theorem length_filter_erase_nat (xs : List Nat) (hnd : xs.Nodup) {c : Nat} (hmem : c ∈ xs) :
    (xs.filter (· != c)).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        filter_not_mem_nat xs c hnd.1, List.length_cons]
    · have hne : x ≠ c := fun h => hnd.1 (h ▸ htl)
      simp only [bne_iff_ne, hne, ne_eq, not_false_eq_true, ↓reduceIte,
        List.length_cons]
      have := ih hnd.2 htl
      omega

def qSumDerefs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp) → Option _root_.Iris.Qp
  | [] => none
  | [(_, q_d, _, _)] => some q_d
  | (_, q_d, _, _) :: rest => (qSumDerefs rest).map fun sg => q_d + sg

theorem qSumDerefs_cons_ne {x : Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp}
    {rest : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp)} {sg : _root_.Iris.Qp}
    (h : qSumDerefs rest = some sg) :
    qSumDerefs (x :: rest) = some (x.2.1 + sg) := by
  cases rest with
  | nil => simp [qSumDerefs] at h
  | cons y ys => simp [qSumDerefs, h]

private theorem qSumDerefs_some_of_ne_nil :
    ∀ (xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp)),
      xs ≠ [] → ∃ sg, qSumDerefs xs = some sg
  | [], h => absurd rfl h
  | [(_, _, _, _)], _ => ⟨_, rfl⟩
  | (_, q_d, _, _) :: y :: ys, _ => by
    obtain ⟨s1, hs⟩ := qSumDerefs_some_of_ne_nil (y :: ys) (by nofun)
    exact ⟨q_d + s1, by simp [qSumDerefs, hs]⟩

private theorem filter_not_mem_fst_deref :
    ∀ (xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp)) (did : Nat),
      did ∉ xs.map Prod.fst → xs.filter (fun p => p.1 != did) = xs
  | [], _, _ => rfl
  | x :: xs, did, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : x.1 ≠ did := Ne.symm hnot.1
    simp [bne_iff_ne, hne, filter_not_mem_fst_deref xs did hnot.2]

theorem nodup_map_fst_filter_deref :
    ∀ (xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp)) (k : Nat),
      (xs.map Prod.fst).Nodup → (List.map Prod.fst (xs.filter (fun p => p.1 != k))).Nodup
  | [], _, _ => by simp
  | x :: xs, k, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hnd.1 ?_, nodup_map_fst_filter_deref xs k hnd.2⟩
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      rw [← hpeq]
      exact List.mem_map_of_mem (List.mem_filter.mp hp).1
    · exact nodup_map_fst_filter_deref xs k hnd.2

theorem qSumDerefs_erase {xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp)}
    {did cid : Nat} {q_d q_c sg : _root_.Iris.Qp}
    (hnd : (xs.map Prod.fst).Nodup)
    (hmem : (did, q_d, cid, q_c) ∈ xs)
    (hsum : qSumDerefs xs = some sg) :
    let xs' := xs.filter (fun p => p.1 != did)
    (xs' = [] ∧ sg = q_d) ∨
    (∃ sg', xs' ≠ [] ∧ qSumDerefs xs' = some sg' ∧ sg = q_d + sg') := by
  induction xs generalizing sg with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hd with ⟨d0, qd0, c0, qc0⟩
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl, rfl, rfl⟩ | htl
    · have hflt : ((did, q_d, cid, q_c) :: tl).filter (fun p => p.1 != did) = tl := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact filter_not_mem_fst_deref tl did hnd.1
      rw [hflt]
      cases tl with
      | nil =>
        simp [qSumDerefs] at hsum
        left; exact ⟨rfl, Subtype.ext hsum.symm⟩
      | cons z zs =>
        obtain ⟨s1, hs⟩ := qSumDerefs_some_of_ne_nil (z :: zs) (by nofun)
        rw [qSumDerefs_cons_ne hs] at hsum
        injection hsum with hsg
        right; exact ⟨s1, by nofun, hs, hsg.symm⟩
    · have hne : d0 ≠ did := fun h => by
        subst h
        exact hnd.1 (List.mem_map.mpr ⟨_, htl, rfl⟩)
      have hflt_hd : ((d0, qd0, c0, qc0) :: tl).filter (fun p => p.1 != did) =
          (d0, qd0, c0, qc0) :: tl.filter (fun p => p.1 != did) := by
        simp [bne_iff_ne, hne]
      have htl_ne : tl ≠ [] := by intro h; subst h; cases htl
      obtain ⟨s1, hs⟩ := qSumDerefs_some_of_ne_nil tl htl_ne
      have hcons : qSumDerefs ((d0, qd0, c0, qc0) :: tl) = some (qd0 + s1) :=
        qSumDerefs_cons_ne hs
      rw [hcons] at hsum
      injection hsum with hsg
      rcases ih hnd.2 htl hs with ⟨h_nil, h1⟩ | ⟨sg', hne', hs', h1⟩
      · rw [hflt_hd, h_nil]
        right; exact ⟨qd0, by nofun, rfl,
          Subtype.ext (by rw [← hsg, ← h1]; simp [_root_.Iris.Qp.val_add]; grind)⟩
      · rw [hflt_hd]
        right; exact ⟨qd0 + sg', by nofun, qSumDerefs_cons_ne hs',
          Subtype.ext (by rw [← hsg, h1]; simp [_root_.Iris.Qp.val_add]; grind)⟩

def derefsToMap :
    List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp) →
      NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)
  | [] => _root_.Iris.Std.PartialMap.empty
  | (did, info) :: rest => _root_.Iris.Std.PartialMap.insert (derefsToMap rest) did info

theorem derefsToMap_get?_iff
    (xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup) (did : Nat)
    (info : _root_.Iris.Qp × Nat × _root_.Iris.Qp) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF) (derefsToMap xs) did = some info ↔
      (did, info) ∈ xs := by
  induction xs with
  | nil =>
    simp only [derefsToMap]
    change _root_.Iris.Std.PartialMap.get? (M := NatMapF) ∅ did = some info ↔ (did, info) ∈ []
    rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]
    simp
  | cons hd tl ih =>
    rcases hd with ⟨d0, info0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [derefsToMap]
    by_cases heq : d0 = did
    · subst heq
      rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_eq (M := NatMapF) rfl]
      constructor
      · intro h; injection h with hi; rw [← hi]; exact List.Mem.head _
      · intro hmem
        rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; rfl
        · exact absurd (List.mem_map.mpr ⟨_, htl, rfl⟩) hnd.1
    · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) heq, ih hnd.2]
      constructor
      · intro h; exact List.Mem.tail _ h
      · intro hmem
        rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; exact absurd rfl heq
        · exact htl

theorem derefsToMap_delete_eq
    (xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup) (did : Nat) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (derefsToMap xs) did =
      derefsToMap (xs.filter (fun p => p.1 != did)) := by
  apply (_root_.Iris.Std.LawfulPartialMap.equiv_iff_eq (M := NatMapF)).mp
  intro k
  by_cases hk : k = did
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl]
    symm
    cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
        (derefsToMap (xs.filter (fun p => p.1 != k))) k with
    | none => rfl
    | some p =>
      exfalso
      have hnd_flt := nodup_map_fst_filter_deref xs k hnd
      have hm := (derefsToMap_get?_iff _ hnd_flt k p).mp h
      have hflt := (List.mem_filter.mp hm).2
      simp at hflt
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    have hnd_flt := nodup_map_fst_filter_deref xs did hnd
    cases h1 : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (derefsToMap xs) k <;>
    cases h2 : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
        (derefsToMap (xs.filter (fun p => p.1 != did))) k
    · rfl
    · exfalso
      have hm := (derefsToMap_get?_iff _ hnd_flt k _).mp h2
      have hm1 := (derefsToMap_get?_iff xs hnd k _).mpr (List.mem_filter.mp hm).1
      rw [h1] at hm1; cases hm1
    · exfalso
      have hm := (derefsToMap_get?_iff xs hnd k _).mp h1
      have hm2 := (derefsToMap_get?_iff _ hnd_flt k _).mpr
        (List.mem_filter.mpr ⟨hm, by simp [bne_iff_ne, hk]⟩)
      rw [h2] at hm2; cases hm2
    · have hm1 := (derefsToMap_get?_iff xs hnd k _).mp h1
      have hm2 := (derefsToMap_get?_iff _ hnd_flt k _).mp h2
      have hm1' := (derefsToMap_get?_iff xs hnd k _).mpr (List.mem_filter.mp hm2).1
      rw [h1] at hm1'; exact hm1'

theorem bigSepL_derefs_extract {GF : BundledGFunctors} [RcGpreS GF]
    (γ_cl : _root_.Iris.GName)
    (xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup)
    {did cid : Nat} {q_d q_c : _root_.Iris.Qp}
    (hmem : (did, q_d, cid, q_c) ∈ xs) :
    ([∗list] p ∈ xs, rcCloneTok (GF := GF) γ_cl p.2.2.1 p.2.2.2) ⊢@{IProp GF}
      rcCloneTok γ_cl cid q_c ∗
      ([∗list] p ∈ xs.filter (fun p => p.1 != did), rcCloneTok γ_cl p.2.2.1 p.2.2.2) := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hd with ⟨d0, qd0, c0, qc0⟩
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        filter_not_mem_fst_deref tl did hnd.1]
      exact .rfl
    · have hne : d0 ≠ did := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨_, htl, rfl⟩)
      simp only [bne_iff_ne, hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [(BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq]
      iintro ⟨Hhd, Htl⟩
      icases ih hnd.2 htl $$ Htl with ⟨Htok, Hrest⟩
      iframe Htok Hhd Hrest

/-- Semantic owned `Rc<T>` invariant (100% `Timeless` for all `T`, `!Send` via `γt` in `rcReg`). -/
def rcAdtOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (rcid cid : Nat) (bi : PL.BlockId) (γ_cl γ_dr γ_dead : _root_.Iris.GName)
    (hv_in : LLBCSharp.DataVal),
    ⌜mv = .prod (.nat rcid) (.nat cid) ∧ ownAux = .nat bi ∧ vs = [.ptr ⟨bi, 0⟩]⌝ ∗
    rcReg rcid (γt, bi, γ_cl, γ_dr, γ_dead, hv_in) ∗
    rcCloneTok γ_cl cid 1

/-- Semantic shared `&Rc<T>` invariant (100% `Timeless`, `Fractional` in `q`, 0-step `share`/`unshare`). -/
def rcAdtShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (rcid cid : Nat) (bi : PL.BlockId) (γ_cl γ_dr γ_dead : _root_.Iris.GName)
    (hv_in : LLBCSharp.DataVal),
    ⌜mv = .prod (.nat rcid) (.nat cid) ∧ shrAux = .nat bi⌝ ∗
    (a ↦cell{.own q} .ptr ⟨bi, 0⟩) ∗
    rcReg rcid (γt, bi, γ_cl, γ_dr, γ_dead, hv_in) ∗
    rcCloneTok γ_cl cid q

/-- Reusable `SemAdtEntry` for `Rc<T>` (`!Freeze`, `!Send`, `!Sync`). -/
def rcSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    (τ : LLBC.Ty) : LLBC.Iris.SemAdtEntry hlc GF (rcSpec τ) where
  adtOwn := rcAdtOwn
  adtShr := rcAdtShr
  timeless_own _ _ _ _ := by
    unfold rcAdtOwn; infer_instance
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold rcAdtShr
      iintro ⟨%rcid, %cid, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in, %hpure, Ha, #Hreg, Htok⟩
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => (a ↦cell{.own r} .ptr ⟨bi, 0⟩)) p q).mp $$ Ha with ⟨Ha1, Ha2⟩
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => rcCloneTok (GF := GF) γ_cl cid r) p q).mp $$ Htok with ⟨Htok1, Htok2⟩
      isplitl [Ha1 Htok1]
      · iexists rcid, cid, bi, γ_cl, γ_dr, γ_dead, hv_in
        isplitl []; · ipureintro; exact hpure
        iframe Ha1 Hreg Htok1
      · iexists rcid, cid, bi, γ_cl, γ_dr, γ_dead, hv_in
        isplitl []; · ipureintro; exact hpure
        iframe Ha2 Hreg Htok2
    · unfold rcAdtShr
      iintro ⟨⟨%rcid1, %cid1, %bi1, %γ_cl1, %γ_dr1, %γ_dead1, %hv1, ⟨%hmv1, %haux1⟩, Ha1, #Hreg1, Htok1⟩,
              ⟨%rcid2, %cid2, %bi2, %γ_cl2, %γ_dr2, %γ_dead2, %hv2, ⟨%hmv2, %haux2⟩, Ha2, #Hreg2, Htok2⟩⟩
      rw [hmv1] at hmv2
      injection hmv2 with hrcid hcid
      injection hrcid with hrcid; injection hcid with hcid
      subst hrcid hcid
      icases rcReg_agree $$ Hreg1 Hreg2 with %hinfo
      rcases hinfo with ⟨_, rfl, rfl, rfl, rfl, rfl⟩
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => (a ↦cell{.own r} .ptr ⟨bi1, 0⟩)) p q).mpr $$ [$Ha1 $Ha2] with Ha
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => rcCloneTok (GF := GF) γ_cl1 cid1 r) p q).mpr $$ [$Htok1 $Htok2] with Htok
      iexists rcid1, cid1, bi1, γ_cl1, γ_dr1, γ_dead1, hv1
      isplitl []; · ipureintro; exact ⟨hmv1, haux1⟩
      iframe Ha Hreg1 Htok
  share {E γt a mv ownAux vs} _ := by
    unfold rcAdtOwn
    iintro ⟨Hsl, %rcid, %cid, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in, ⟨%hmv, %haux, %hvs⟩, #Hreg, Htok⟩
    subst hvs
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr ⟨bi, 0⟩)).mp $$ Hsl with Hcell
    imodintro
    iexists (.nat bi)
    unfold rcAdtShr
    iexists rcid, cid, bi, γ_cl, γ_dr, γ_dead, hv_in
    isplitl []; · ipureintro; exact ⟨hmv, rfl⟩
    iframe Hcell Hreg Htok
  unshare {E γt a mv shrAux} _ := by
    unfold rcAdtShr
    iintro ⟨%rcid, %cid, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in, ⟨%hmv, %haux⟩, Hcell, #Hreg, Htok⟩
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr ⟨bi, 0⟩)).mpr $$ Hcell with Hsl
    imodintro
    iexists (.nat bi), [.ptr ⟨bi, 0⟩]
    isplitl []; · ipureintro; rfl
    iframe Hsl
    unfold rcAdtOwn
    iexists rcid, cid, bi, γ_cl, γ_dr, γ_dead, hv_in
    isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl⟩
    iframe Hreg Htok
  hSend hsend_s := by
    dsimp only [rcSpec] at hsend_s
    cases hsend_s
  hSync hsync_s := by
    dsimp only [rcSpec] at hsync_s
    cases hsync_s

/-- Standalone open `SemAdtEnv` handling `Rc<T>`. -/
def rcAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', _I_T)] =>
    if h : s = rcSpec τ ∧ τ' = τ then
      h.1 ▸ rcSemAdtEntry τ
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

/-- Extensible predicate stating `adtEnv` handles `rcSpec τ` via `rcSemAdtEntry`. -/
def HasRcAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (rcSpec τ) = rcSemAdtEntry τ

/-- Unified open `SemAdtEnv` handling BOTH `Cell<T>` and `Rc<T>`. -/
def rcCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : s = cellSpec τ ∧ τ' = τ then
      h.1 ▸ cellSemAdtEntry τ I_T
    else if h' : s = rcSpec τ ∧ τ' = τ then
      h'.1 ▸ rcSemAdtEntry τ
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

theorem rcCellAdtEnv_hasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    HasCellAdtEnv (rcCellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    cellSpec, rcCellAdtEnv]
  exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl

theorem rcCellAdtEnv_hasRcAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    HasRcAdtEnv (rcCellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [rcCellAdtEnv]
  rw [show (rcSpec τ).typeArgs = .cons τ .nil from rfl]
  rw [show LLBC.Iris.evalTyListSem rcCellAdtEnv (.cons τ .nil) =
      [(τ, LLBC.Iris.evalTySem rcCellAdtEnv τ)] from rfl]
  dsimp only
  have hne : ¬ (rcSpec τ = cellSpec τ ∧ τ = τ) := by
    intro h
    have hname : "Rc" = "Cell" := congrArg LLBC.AdtSpec.name h.1
    exact absurd hname (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  exact dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)

theorem rcCellAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (rcCellAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries rcCellAdtEnv

noncomputable def rcCellAdtEnvOrEmpty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  open Classical in
  if h : Nonempty (CellGpreS GF) ∧ Nonempty (RcGpreS GF) then
    letI : CellGpreS GF := Classical.choice h.1
    letI : RcGpreS GF := Classical.choice h.2
    rcCellAdtEnv
  else LLBC.Iris.SemAdtEnv.empty

theorem rcCellAdtEnvOrEmpty_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (rcCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  open Classical in
  unfold rcCellAdtEnvOrEmpty
  split
  · next h =>
    letI := Classical.choice h.1
    letI := Classical.choice h.2
    exact rcCellAdtEnv_wf
  · exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem rcCellAdtEnvOrEmpty_hasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (h1 : Nonempty (CellGpreS GF)) (h2 : Nonempty (RcGpreS GF)) :
    letI : CellGpreS GF := Classical.choice h1
    HasCellAdtEnv (rcCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  open Classical in
  unfold rcCellAdtEnvOrEmpty
  simp only [h1, h2, and_self, ↓reduceDIte]
  exact @rcCellAdtEnv_hasCellAdtEnv hlc GF _ (Classical.choice h1) (Classical.choice h2) τ

theorem rcCellAdtEnvOrEmpty_hasRcAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (h1 : Nonempty (CellGpreS GF)) (h2 : Nonempty (RcGpreS GF)) :
    letI : RcGpreS GF := Classical.choice h2
    HasRcAdtEnv (rcCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  open Classical in
  unfold rcCellAdtEnvOrEmpty
  simp only [h1, h2, and_self, ↓reduceDIte]
  exact @rcCellAdtEnv_hasRcAdtEnv hlc GF _ (Classical.choice h1) (Classical.choice h2) τ

end OpenAdt

/-! ## Section 3: `Rc<T>` Invariants (`RcCtx`), Signatures, `PL` Decls, & `SpecE` Specs -/

section RcSpecs

theorem libSyncN_rcid_sub_syncN (rcid : Nat) :
    (↑(LLBC.Iris.libSyncN .@ rcid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN

theorem unsyncN_rcid_sub_syncN (rcid : Nat) :
    (↑(LLBC.Iris.unsyncN .@ rcid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.unsyncN_sub_syncN

/-- Non-atomic thread-local invariant body for `Rc<T>`:
    tracks the refcount cell `⟨bi, 0⟩` and authoritative clone map `γ_cl ↪●MAP clonesToMap clones`
    (or `rcDead γ_dead` when `clones = []`). -/
def P_rc_unsync {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    (bi : PL.BlockId) (γ_cl γ_dead : _root_.Iris.GName) : IProp GF := iprop%
  ∃ clones : List Nat,
    ⌜clones.Nodup⌝ ∗
    (if clones.isEmpty then rcDead γ_dead
     else (⟨bi, 0⟩ ↦cell .lit (.int clones.length)) ∗ rcAlive γ_dead (1 : _root_.Iris.Qp).half) ∗
    (γ_cl ↪●MAP clonesToMap clones)

instance instTimelessP_rc_unsync {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    (bi : PL.BlockId) (γ_cl γ_dead : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (P_rc_unsync bi γ_cl γ_dead) := by
  unfold P_rc_unsync
  refine @BI.exists_timeless _ _ _ _ fun clones => ?_
  cases h : clones.isEmpty <;> simp <;> infer_instance

/-- Synchronous invariant body for `Rc<T>`:
    - Left (`Alive`): holds `bi ↦sz (1 + τ.sizeof)`, `rcAlive γ_dead (1/2)`,
      `γ_dr ↪●MAP derefsToMap derefs`, active borrow clone tokens, and `I_T.shr γt q_rem ⟨bi, 1⟩ u_shr`
      with `q_rem + sum(derefs) = 1`.
    - Right (`Freed`): holds `rcDead γ_dead ∗ (γ_dr ↪●MAP ∅)`. -/
def P_rc_sync {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) (γ_cl γ_dr γ_dead : _root_.Iris.GName)
    (u_shr : LLBC.Val) : IProp GF := iprop%
  (∃ (derefs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp)) (q_rem : _root_.Iris.Qp),
    ⌜(derefs.map Prod.fst).Nodup ∧
      (match qSumDerefs derefs with | none => q_rem = 1 | some sg => q_rem + sg = 1)⌝ ∗
    (bi ↦sz (1 + τ.sizeof)) ∗
    rcAlive γ_dead (1 : _root_.Iris.Qp).half ∗
    (γ_dr ↪●MAP derefsToMap derefs) ∗
    ([∗list] p ∈ derefs, rcCloneTok γ_cl p.2.2.1 p.2.2.2) ∗
    I_T.shr γt q_rem ⟨bi, 1⟩ u_shr) ∨
  (rcDead γ_dead ∗ (γ_dr ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp))))

/-- Persistent `Rc` context linking `(rcid, γt, τ, hv)` to both invariants. -/
def RcCtx {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal) : IProp GF := iprop%
  ∃ (bi : PL.BlockId) (γ_cl γ_dr γ_dead : _root_.Iris.GName) (u_shr : LLBC.Val),
    ⌜LLBC.ShrPlainValTyLLBC τ u_shr hv⌝ ∗
    rcReg rcid (γt, bi, γ_cl, γ_dr, γ_dead, hv) ∗
    _root_.Iris.NonAtomicInvariant.inv γt.naPool (LLBC.Iris.unsyncN .@ rcid)
      (P_rc_unsync bi γ_cl γ_dead) ∗
    _root_.Iris.inv (LLBC.Iris.libSyncN .@ rcid)
      (P_rc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt bi γ_cl γ_dr γ_dead u_shr)

instance instPersistentRcCtx {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal) :
    BI.Persistent (PROP := IProp GF) (RcCtx γt τ rcid hv) := by
  unfold RcCtx; infer_instance

/-! ### `Rc<T>` Signatures & `PL` Implementations -/

def rcNewSigOf (τ : LLBC.Ty) (name : String := "rc_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .adt (rcSpec τ) }

def rcCloneSigOf (τ : LLBC.Ty) (name : String := "rc_clone") : LLBC.FunSig :=
  { name, regions := [0], params := [("r", .ref 0 (.adt (rcSpec τ)))],
    retTy := .adt (rcSpec τ), emitBack := Bool.false }

def rcDerefSigOf (τ : LLBC.Ty) (name : String := "rc_deref") : LLBC.FunSig :=
  { name, regions := [0], params := [("r", .ref 0 (.adt (rcSpec τ)))],
    retTy := .ref 0 τ, emitBack := Bool.false }

def rcDropSigOf (τ : LLBC.Ty) (name : String := "rc_drop") : LLBC.FunSig :=
  { name, regions := [], params := [("r", .adt (rcSpec τ))], retTy := .unit }

def rcNewPLDeclOf (τ : LLBC.Ty) (name : String := "rc_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [("blk", 1)], retVar := "ret", retSz := 1,
    body := .seq (.alloc (.var "blk") (1 + τ.sizeof))
      (.seq (.assign (.deref (.var "blk")) (.op (.lit (.int 1))))
        (.seq (.assign (.proj (.deref (.var "blk")) 1) (.op (.copy (.var "x") τ.sizeof)))
          (.seq (.assign (.var "ret") (.op (.copy (.var "blk") 1))) .ret))) }

def rcClonePLDeclOf (name : String := "rc_clone") : PL.FunDecl :=
  { name, params := ["r"], locals := [("ptr", 1), ("cnt", 1)], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ptr") (.op (.copy (.deref (.var "r")) 1)))
      (.seq (.assign (.var "cnt") (.op (.copy (.deref (.var "ptr")) 1)))
        (.seq (.assign (.deref (.var "ptr")) (.binop .add (.copy (.var "cnt") 1) (.lit (.int 1))))
          (.seq (.assign (.var "ret") (.op (.copy (.var "ptr") 1))) .ret))) }

def rcDerefPLDeclOf (name : String := "rc_deref") : PL.FunDecl :=
  { name, params := ["r"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret") (.rawPtr (.proj (.deref (.deref (.var "r"))) 1))) .ret }

def rcDropPLDeclOf (name : String := "rc_drop") : PL.FunDecl :=
  { name, params := ["r"], locals := [("cnt", 1), ("cond", 1), ("ncnt", 1)],
    retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "cnt") (.op (.copy (.deref (.var "r")) 1)))
      (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "cnt") 1) (.lit (.int 1))))
        (.seq (.ite (.copy (.var "cond") 1)
            (.free (.copy (.var "r") 1))
            (.seq (.assign (.var "ncnt") (.binop .sub (.copy (.var "cnt") 1) (.lit (.int 1))))
              (.assign (.deref (.var "r")) (.op (.copy (.var "ncnt") 1)))))
          (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret))) }

/-! ### `ITree` Models (`SpecE`, `domain := "rc"`) -/

def rcNewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) (Nat × Nat) :=
  SpecE.call "rc" "new" [toDataVal (toSymbolicTy τ) x]
    (.data (.adt "Rc" (.prod .nat .nat))) (some (1, .bot τ))

def rcNewFnOf (τ : LLBC.Ty) (name : String := "rc_new") :
    FnLean SpecE (rcNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (rcNewCore τ x)

private theorem rcCloneSig_noMut (τ : LLBC.Ty) (name : String) :
    (rcCloneSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  simp [rcCloneSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]

private theorem rcDerefSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (rcDerefSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  simp [rcDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
    hasMutBorrows_eq_false_of_hasBorrows_false hnb]

def rcCloneCore (τ : LLBC.Ty) (p : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) (Nat × Nat) :=
  SpecE.call "rc" "clone" [.adt "Rc" (.prod (.nat p.1) (.nat p.2))]
    (.data (.adt "Rc" (.prod .nat .nat))) (some (1, .bot τ))

def rcCloneFnOf (τ : LLBC.Ty) (name : String := "rc_clone") :
    FnLean SpecE (rcCloneSigOf τ name).toSymbolicStub :=
  fun p =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [EraseReturn, rcCloneSig_noMut τ name]
            simp [rcCloneSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, rcSpec, eraseTy,
              LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]))
      (rcCloneCore τ p)

def rcDerefCore (τ : LLBC.Ty) (p : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "rc" "deref" [.adt "Rc" (.prod (.nat p.1) (.nat p.2))]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def rcDerefFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "rc_deref") :
    FnLean SpecE (rcDerefSigOf τ name).toSymbolicStub :=
  fun p =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [EraseReturn, rcDerefSig_noMut τ hnb name]
            simp [rcDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (rcDerefCore τ p)

def rcDropCore (τ : LLBC.Ty) (p : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) Unit :=
  SpecE.call "rc" "drop" [.adt "Rc" (.prod (.nat p.1) (.nat p.2))]
    (.data .unit) (some (1, .bot τ))

def rcDropFnOf (τ : LLBC.Ty) (name : String := "rc_drop") :
    FnLean SpecE (rcDropSigOf τ name).toSymbolicStub :=
  fun p =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (rcDropCore τ p)

/-! ### `ExternFun` Packagers -/

abbrev rcNewExternOf (τ : LLBC.Ty) (name : String := "rc_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (rcNewSigOf τ name) (rcNewPLDeclOf τ name) (rcNewFnOf τ name)

abbrev rcCloneExternOf (τ : LLBC.Ty) (name : String := "rc_clone") : ExternFun SpecE :=
  ExternFun.ofFnLean (rcCloneSigOf τ name) (rcClonePLDeclOf name) (rcCloneFnOf τ name)

abbrev rcDerefExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "rc_deref") : ExternFun SpecE :=
  ExternFun.ofFnLean (rcDerefSigOf τ name) (rcDerefPLDeclOf name) (rcDerefFnOf τ hnb name)

abbrev rcDropExternOf (τ : LLBC.Ty) (name : String := "rc_drop") : ExternFun SpecE :=
  ExternFun.ofFnLean (rcDropSigOf τ name) (rcDropPLDeclOf name) (rcDropFnOf τ name)

/-! ### `HoareMagicSpec` for `domain := "rc"` -/

def rcMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"rc", "new", [hv_x], some (_, .bot τ), .data (.adt "Rc" (.prod .nat .nat))⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝)
        Post := fun hv res => iprop(RcCtx γt τ res.1 hv) }
  | ⟨"rc", "clone", [.adt "Rc" (.prod (.nat rcid) (.nat _cid))], some (_, .bot τ),
      .data (.adt "Rc" (.prod .nat .nat))⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
          RcCtx γt τ rcid hv)
        Post := fun hv res => iprop(⌜res.1 = rcid⌝ ∗ RcCtx γt τ rcid hv) }
  | ⟨"rc", "deref", [.adt "Rc" (.prod (.nat rcid) (.nat _cid))], some (_, .bot τ), .data dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ RcCtx γt τ rcid hv)
        Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝) }
  | ⟨"rc", "drop", [.adt "Rc" (.prod (.nat rcid) (.nat _cid))], some (_, .bot τ), .data .unit⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
          RcCtx γt τ rcid hv)
        Post := fun _ _ => iprop(True) }
  | _ => none

def rcMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoare (rcMagicSpec γt)

def HasRcMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "rc" →
    (MSpecs γt).run c M Ψ ⊢ |={M}=> (rcMagicSpecs γt).run c M Ψ

theorem hasRcMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF] :
    HasRcMagicSpecs (rcMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _ _; exact fupd_intro

theorem hasRcMagicSpecs_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (specs : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (hrc : ∀ γt, specs γt "rc" = rcMagicSpecs γt) :
    HasRcMagicSpecs (fun γt => MagicSpecs.ofDomains (specs γt)) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hrc γt]
  exact fupd_intro

def RcMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (_γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "rc" →
    (rcMagicSpecs _γt).run c M Ψ ⊢ MSpec.run c M Ψ

theorem rcMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) :
    RcMagicSpecsIn γt (rcMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  intro _ _ _ _; exact .rfl

theorem rcMagicSpecsIn_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) (specs : String → MagicSpecs GF SpecE)
    (hrc : specs "rc" = rcMagicSpecs γt) :
    RcMagicSpecsIn γt (MagicSpecs.ofDomains specs) := by
  intro c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hrc]

/-! ### Composed `MagicSpecs.ofDomains` for `"cell"` + `"rc"` -/

def rcCellDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) :
    String → MagicSpecs GF SpecE
  | "cell" => cellMagicSpecs γt
  | "rc" => rcMagicSpecs γt
  | _ => MagicSpecs.empty

def rcCellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofDomains (rcCellDomains γt)

theorem hasCellMagicSpecs_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] :
    HasCellMagicSpecs (rcCellMagicSpecs (hlc := hlc) (GF := GF)) :=
  hasCellMagicSpecs_ofDomains rcCellDomains fun _ => rfl

theorem hasRcMagicSpecs_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] :
    HasRcMagicSpecs (rcCellMagicSpecs (hlc := hlc) (GF := GF)) :=
  hasRcMagicSpecs_ofDomains rcCellDomains fun _ => rfl

theorem cellMagicSpecsIn_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) :
    CellMagicSpecsIn γt (rcCellMagicSpecs (hlc := hlc) (GF := GF) γt) :=
  cellMagicSpecsIn_ofDomains γt (rcCellDomains γt) rfl

theorem rcMagicSpecsIn_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) :
    RcMagicSpecsIn γt (rcCellMagicSpecs (hlc := hlc) (GF := GF) γt) :=
  rcMagicSpecsIn_ofDomains γt (rcCellDomains γt) rfl

/-! ### High-Level `ITree` WP Lemmas for `Rc<T>` -/

theorem wpWith_rc_new {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RcMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) (Φ : Nat × Nat → IProp GF)
    (hval : LLBCSharp.DataValHasTy (toDataVal (toSymbolicTy τ) x) (eraseTyData (toSymbolicTy τ))) :
    (∀ (p : Nat × Nat),
      RcCtx γt τ p.1 (toDataVal (toSymbolicTy τ) x) ={M}=∗ Φ p) -∗
    wpWith MSpec M Φ_panic (rcNewCore τ x) Φ := by
  iintro Hk
  dsimp only [rcNewCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [rcMagicSpecs, MagicSpecs.ofHoare, rcMagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, hval⟩
  · iintro %res #Hctx
    iapply Hk $$ Hctx

theorem wpWith_rc_clone {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RcMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : Nat × Nat → IProp GF) :
    RcCtx γt τ p.1 hv -∗
    (∀ (p' : Nat × Nat), ⌜p'.1 = p.1⌝ -∗ RcCtx γt τ p.1 hv ={M}=∗ Φ p') -∗
    wpWith MSpec M Φ_panic (rcCloneCore τ p) Φ := by
  iintro #Hctx Hk
  dsimp only [rcCloneCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [rcMagicSpecs, MagicSpecs.ofHoare, rcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []; · ipureintro; exact hval
    · iexact Hctx
  · iintro %res ⟨%hres, #Hctx'⟩
    iapply Hk $$ %res [] Hctx'
    ipureintro; exact hres

theorem wpWith_rc_deref {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RcMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    RcCtx γt τ p.1 hv -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ ={M}=∗ Φ x) -∗
    wpWith MSpec M Φ_panic (rcDerefCore τ p) Φ := by
  iintro #Hctx Hk
  dsimp only [rcDerefCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [rcMagicSpecs, MagicSpecs.ofHoare, rcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hctx
  · iintro %z %hz
    rw [wpWith_ret]
    iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) []
    ipureintro
    rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
    exact hz

theorem wpWith_rc_drop {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RcMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : Unit → IProp GF) :
    RcCtx γt τ p.1 hv -∗
    (|={M}=> Φ ()) -∗
    wpWith MSpec M Φ_panic (rcDropCore τ p) Φ := by
  iintro #Hctx Hk
  dsimp only [rcDropCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [rcMagicSpecs, MagicSpecs.ofHoare, rcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []; · ipureintro; exact hval
    · iexact Hctx
  · iintro %_ _
    iexact Hk

end RcSpecs

/-! ## Section 4: `WellFormed` and Parametric `ExternFnBodySound` Proofs for `Rc<T>` -/

section RcSoundness

theorem rcNew_wellFormed (τ : LLBC.Ty) (name : String := "rc_new") :
    (rcNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [rcNewExternOf, ExternFun.ofFnLean, rcNewPLDeclOf]; decide
  · dsimp only [rcNewExternOf, ExternFun.ofFnLean, rcNewSigOf]; decide

theorem rcClone_wellFormed (τ : LLBC.Ty) (name : String := "rc_clone") :
    (rcCloneExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [rcCloneExternOf, ExternFun.ofFnLean, rcClonePLDeclOf]; decide
  · dsimp only [rcCloneExternOf, ExternFun.ofFnLean, rcCloneSigOf]; decide

theorem rcDeref_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "rc_deref") :
    (rcDerefExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [rcDerefExternOf, ExternFun.ofFnLean, rcDerefPLDeclOf]; decide
  · dsimp only [rcDerefExternOf, ExternFun.ofFnLean, rcDerefSigOf]; decide

theorem rcDrop_wellFormed (τ : LLBC.Ty) (name : String := "rc_drop") :
    (rcDropExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [rcDropExternOf, ExternFun.ofFnLean, rcDropPLDeclOf]; decide
  · dsimp only [rcDropExternOf, ExternFun.ofFnLean, rcDropSigOf]; decide

private theorem hasRcMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst1 inst2 : LLBC.Iris.LLBCGS hlc GF} [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (h1 : inst1 = inst2)
    (hm : @HasRcMagicSpecs hlc GF inst1 _ _ MSpecs) :
    @HasRcMagicSpecs hlc GF inst2 _ _ MSpecs := by
  subst h1; exact hm

private theorem wpWith_rc_cast {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}
    {A B : Type} (h : A = B) (hTree : ITree (BaseE ⊕ₑ E) A = ITree (BaseE ⊕ₑ E) B)
    (t : ITree (BaseE ⊕ₑ E) A) (Φ : B → IProp GF) :
    wpWith MSpecs M Φ_panic (cast hTree t) Φ =
      wpWith MSpecs M Φ_panic t (fun a => Φ (cast h a)) := by
  subst h; rfl

private theorem wpWith_rc_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RcGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasRcMagicSpecs MSpecs)
    (c : SpecCall) (hdom : c.domain = "rc")
    {E : CoPset} {Φ_panic : IProp GF} (Ψ : c.ret.TypeOf → IProp GF)
    (s : HoareMagicSpec GF SpecE c)
    (hs : rcMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE) c) Ψ ⊢
      |={E}=> ∃ idx : s.Idx, s.Pre idx ∗
        (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res) := by
  rw [wpWith_trigger_inr (E := SpecE)]
  iintro Hwp
  imod (hm γt c E Ψ hdom) $$ Hwp with Hrc
  have hrun : (rcMagicSpecs (hlc := hlc) (GF := GF) γt).run c E Ψ =
      iprop(|={E}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res)) := by
    dsimp only [rcMagicSpecs, MagicSpecs.ofHoare]
    rw [hs]
  irevert Hrc; rw [hrun]; iintro Hres; iexact Hres

private theorem tyMatchesLLBC_of_hasBorrows_false_rc {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) {v : LLBC.Val} {dv : DataVal}
    (h : TyMatchesLLBC σ v dv) : OwnPlainValTy σ v dv := by
  cases h with
  | plain _ hp => exact hp
  | pair h₀ h₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (tyMatchesLLBC_of_hasBorrows_false_rc hnb.1 h₀)
      (tyMatchesLLBC_of_hasBorrows_false_rc hnb.2 h₁)
  | «mut» _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | shr _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem wrapReturnData_eq_of_noRegions_rc (fd : LLBCSharp.FunDecl) (h : fd.regions = [])
    (h_ret : eraseTy fd.retTy = EraseReturn (E := SpecE) fd) (x : eraseTy fd.retTy) :
    wrapReturnData fd (cast h_ret x) = (toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [h]
  unfold wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1
  congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

private theorem wrapReturnData_eq_of_noMut_rc (fd : LLBCSharp.FunDecl)
    (h : fd.hasMutSignature = Bool.false)
    (h_ret : eraseTy fd.retTy = EraseReturn (E := SpecE) fd) (x : eraseTy fd.retTy) :
    wrapReturnData fd (cast h_ret x) = (toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [h]
  unfold wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1
  congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

private theorem llbcLoansAt_eq_nil_of_hasBorrows_false_rc {ρ : LLBC.RegionVar}
    {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) (v : LLBC.Val) :
    llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [llbcLoansAt, ih0 hnb.1, ih1 hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | _ => cases v <;> simp [llbcLoansAt]

private theorem rc_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset) (ℓ_pl : LLBC.Loan) (a_pl : PL.Addr) (F_in : PosFrac)
    (u_shr : LLBC.Val) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a_pl) -∗
      shrLoanTokFrac (GF := GF) γt ℓ_pl F_in.toShrFrac u_shr -∗
      ConcreteAbsInterpG (Eff := SpecE) γt E [] [] [] [(ℓ_pl, F_in.toShrFrac, u_shr)]
        unitBackITree Bool.true := by
  iintro #Haddr Hshr_back
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ _; imodintro; dsimp only [rawShrTokBag, rawShrTok]
    isplitl [Hshr_back]
    · iexists a_pl; iframe Hshr_back Haddr
    · ipureintro; trivial
  · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ _
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [unitBackITree, wpMWith]
    rw [wpWith_ret]
    iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe Hwp_b
    dsimp only [List.flatten, List.append_nil, absMutBorrowOutputs, rawShrTokBag, rawShrTok]
    isplitl []; · ipureintro; trivial
    isplitl [Hshr_back]
    · iexists a_pl; iframe Hshr_back Haddr
    · ipureintro; trivial

/-! #### 1. `rc_new` Soundness -/

open PL.Iris in
private theorem wp_rc_new_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_x b_blk retBlock : PL.BlockId}
    {sz : Nat} {vs_x : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs_x.length = sz)
    (hx : calleeEnv "x" = some b_x) (hblk : calleeEnv "blk" = some b_blk)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_x, vs_x), (b_blk, [.bot])] -∗
      (∀ bi : PL.BlockId,
        (bi ↦sz (1 + sz)) -∗
        (⟨bi, 0⟩ ↦cell .lit (.int 1)) -∗
        (⟨bi, 1⟩ ↦slice vs_x) -∗
        |={E}=> ▷ Φ (.val [.ptr ⟨bi, 0⟩])) -∗
      WP (Expr.callWrap [b_x, b_blk] retBlock 1
          (toRuntimeStmt calleeEnv
            (.seq (.alloc (.var "blk") (1 + sz))
              (.seq (.assign (.deref (.var "blk")) (.op (.lit (.int 1))))
                (.seq (.assign (.proj (.deref (.var "blk")) 1) (.op (.copy (.var "x") sz)))
                  (.seq (.assign (.var "ret") (.op (.copy (.var "blk") 1))) .ret)))))) @ st; E {{ Φ }} := by
  have hne_x : vs_x ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hlen_bot : vs_x.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  dsimp only [ownBlocks]
  iintro Hret_sz Hret_sl ⟨Hbx_sz, Hbx_sl, Hbb_sz, Hbb_sl, _⟩ Hcont
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hx, hblk, hret]
  dsimp only
  pl_steps
  iintro %bi Hbi_sz Hbi_sl
  have hrep_eq : List.replicate (1 + sz) PL.Cell.bot = PL.Cell.bot :: List.replicate sz PL.Cell.bot := by
    rw [Nat.add_comm]; rfl
  irevert Hbi_sl
  rw [hrep_eq, pointsToSlice_cons ⟨bi, 0⟩ (.own 1) .bot (List.replicate sz .bot)]
  iintro ⟨Hbi0, Hbi1⟩
  pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step
  iapply (twp_load hlen hne_x) $$ Hbx_sl
  iintro Hbx_sl'
  dsimp only [EctxItem.fillItem]
  pl_step; pl_step; pl_step; pl_step; pl_step
  rw [show ({ blockId := bi, offset := 0 } : PL.Addr).shift 1 = ⟨bi, 1⟩ from rfl]
  iapply (twp_store hne_bot hlen_bot) $$ Hbi1
  iintro Hbi1'
  dsimp only
  ihave Hret_sz_hold : iprop(True ∗ (retBlock ↦sz 1)) $$ [Hret_sz]
  · isplitl []; · ipureintro; trivial
    · iexact Hret_sz
  pl_steps
  icases Hret_sz_hold with ⟨_, Hret_sz⟩
  iapply _root_.Iris.fupd_wp
  imod Hcont $$ %bi Hbi_sz Hbi0 Hbi1' with HΦ
  imodintro
  pl_steps
  iexact HΦ

private theorem bi_of_eq {GF : BundledGFunctors} {P Q : IProp GF} (h : P = Q := by rfl) :
    ⊢@{IProp GF} P -∗ Q := by
  subst h; iintro H; iexact H

theorem rcNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (rcNewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRcMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (rcNewExternOf τ name) := by
  intro instGS hrc_adt hm
  refine externFnBodySound_unary_plain (ef := rcNewExternOf τ name)
    (fLean := rcNewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x vs_in v_arg_llbc hvs_in hv_arg_llbc hhvs_eq hshr_nil
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS'
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasRcMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS) _ MSpecs :=
    hasRcMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  obtain ⟨b_blk, rfl⟩ : ∃ b_blk, localBlocks' = [b_blk] := by
    rcases hx : localBlocks' with _ | ⟨b, _ | _⟩ <;> simp_all [rcNewExternOf, ExternFun.ofFnLean, rcNewPLDeclOf]
  have hx_env : calleeEnv "x" = some b_x := by
    simpa [PL.lookupVarBlock, rcNewExternOf, ExternFun.ofFnLean, rcNewPLDeclOf] using henv "x"
  have hblk_env : calleeEnv "blk" = some b_blk := by
    simpa [PL.lookupVarBlock, rcNewExternOf, ExternFun.ofFnLean, rcNewPLDeclOf] using henv "blk"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, rcNewExternOf, ExternFun.ofFnLean, rcNewPLDeclOf] using henv "ret"
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    have h := OwnPlainValTy.to_llbc.mp hplain_in
    rwa [toLLBCTy_toSymbolicTy] at h
  let hv_x : DataVal := toDataVal (toSymbolicTy τ) x
  iintro #Hprog #Hall Hown_x Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl Hloc_blocks
  iclear Hprog Hall
  irevert Hret_sz Hret_sl Hloc_blocks
  dsimp only [rcNewExternOf, rcNewPLDeclOf, ExternFun.ofFnLean]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  rw [show List.replicate 1 PL.Cell.bot = [PL.Cell.bot] from rfl]
  iintro Hret_sz Hret_sl ⟨Hbb_sz, Hbb_sl, _⟩
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    iintro H
    unfold LLBC.Iris.ownVal
    icases H with ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have hlen_p := hplain_in.sizeof_eq
      rwa [toSymbolicTy_sizeof_eq] at hlen_p
    isplitl []
    · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_x with ⟨%hlen_vs, Hown_x⟩
  irevert Hbx_sz; rw [hlen_vs]; iintro Hbx_sz
  ihave Hblocks :
      (@PL.Iris.ownBlocks hlc GF _ [(b_x, vs_in), (b_blk, [.bot])]) $$
      [Hbx_sz Hbx_sl Hbb_sz Hbb_sl]
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    rw [show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_x (.own 1) vs_in.length) = (b_x ↦sz vs_in.length) from rfl,
        show (@PL.Iris.pointsToSlice hlc GF instBase.toPLGS ⟨b_x, 0⟩ (.own 1) vs_in) = (⟨b_x, 0⟩ ↦slice vs_in) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_blk (.own 1) [PL.Cell.bot].length) = (b_blk ↦sz [PL.Cell.bot].length) from rfl,
        show (@PL.Iris.pointsToSlice hlc GF instBase.toPLGS ⟨b_blk, 0⟩ (.own 1) [.bot]) = (⟨b_blk, 0⟩ ↦slice [.bot]) from rfl,
        hlen_vs]
    iframe Hbx_sz Hbx_sl Hbb_sz Hbb_sl
  have hown_T :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_arg_llbc vs_in :=
    (LLBC.Iris.evalTySem_own_iff_ownVal hplain_llbc).mpr
  icases hown_T $$ Hown_x with HI_x
  irevert Hwp
  erw [cast_eq]
  dsimp only [rcNewFnOf]
  have h_ret : (Nat × Nat) = EraseReturn (E := SpecE) (rcNewSigOf τ name).toSymbolicStub := by
    simp [EraseReturn, rcNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      rcSpec, eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  erw [wpWith_rc_cast h_ret]
  dsimp only [rcNewCore, SpecE.call]
  iintro Hwp
  iapply LLBC.Iris.lwp_of_wp
  irevert Hret_sz Hret_sl
  erw [show (@PL.Iris.blockSize hlc GF instBase.toPLGS retBlock (.own 1) 1) =
      (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) 1) from rfl,
      show (@PL.Iris.pointsToSlice hlc GF instBase.toPLGS ⟨retBlock, 0⟩ (.own 1) [PL.Cell.bot]) =
      (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) [PL.Cell.bot]) from rfl]
  iintro Hret_sz Hret_sl
  irevert Hblocks
  rw [show (@PL.Iris.ownBlocks hlc GF _ [(b_x, vs_in), (b_blk, [.bot])]) =
      (@PL.Iris.ownBlocks hlc GF instGS'.toLLBCBaseGS.toPLGS [(b_x, vs_in), (b_blk, [.bot])]) from rfl]
  iintro Hblocks
  iapply (@wp_rc_new_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
    (calleeEnv := calleeEnv) (b_x := b_x) (b_blk := b_blk) (retBlock := retBlock)
    (sz := τ.sizeof) (vs_x := vs_in) (Φ := _) τ.sizeof_pos hlen_vs hx_env hblk_env hret_env) $$
    Hret_sz Hret_sl Hblocks
  iintro %bi Hbi_sz Hbi0 Hbi1
  erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
    (@uPred_fupd_instance GF hlc _) from rfl]
  irevert Hbi_sz Hbi0 Hbi1
  rw [show (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS bi (.own 1) (1 + τ.sizeof)) =
      (iprop(bi ↦sz (1 + τ.sizeof))) from rfl,
      show (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨bi, 0⟩ (.own 1) (.lit (.int 1))) =
      (iprop(⟨bi, 0⟩ ↦cell .lit (.int 1))) from rfl,
      show (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨bi, 1⟩ (.own 1) vs_in) =
      (iprop(⟨bi, 1⟩ ↦slice vs_in)) from rfl]
  iintro Hbi_sz Hbi0 Hbi1
  imod ((LLBC.Iris.evalTySem lp.adtEnv τ).share (E := E)) $$ [Hbi1 HI_x] with
    ⟨%u_shr, %hrel, HI_shr⟩
  · iframe Hbi1 HI_x
  have hshr_plain : LLBC.ShrPlainValTyLLBC τ u_shr hv_x :=
    (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel).mp hplain_llbc
  imod (_root_.Iris.ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) (H := NatMapF))
    with ⟨%γ_cl, Hcl_auth⟩
  have hnone0 : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (∅ : NatMapF Unit) 0 = none := by
    rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]
  imod (_root_.Iris.ghost_map_insert 0 () hnone0) $$ Hcl_auth with ⟨Hcl_auth', Htok0⟩
  have hmap_eq : _root_.Iris.Std.PartialMap.insert (M := NatMapF) (∅ : NatMapF Unit) 0 () =
      clonesToMap [0] := rfl
  irevert Hcl_auth'; rw [hmap_eq]; iintro Hcl_auth'
  imod (_root_.Iris.ghost_map_alloc_empty (GF := GF) (K := Nat)
      (V := _root_.Iris.Qp × Nat × _root_.Iris.Qp) (H := NatMapF))
    with ⟨%γ_dr, Hdr_auth⟩
  imod (rcAlive_alloc (GF := GF)) with ⟨%γ_dead, Halive0, Halive1⟩
  imod (rcReg_alloc (GF := GF) (γt, bi, γ_cl, γ_dr, γ_dead, hv_x)) with ⟨%rcid, #Hreg⟩
  imod (_root_.Iris.NonAtomicInvariant.inv_alloc (p := γt.naPool) (E := E)
      (N := LLBC.Iris.unsyncN .@ rcid)
      (P := P_rc_unsync (GF := GF) bi γ_cl γ_dead)) $$
      [Hbi0 Halive0 Hcl_auth'] with #Hna_inv
  · inext
    unfold P_rc_unsync
    iexists [0]
    isplitl []; · ipureintro; exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    rw [show (([0].length : Nat) : Int) = 1 from rfl]
    simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    iframe Hbi0 Halive0 Hcl_auth'
  imod (_root_.Iris.inv_alloc (LLBC.Iris.libSyncN .@ rcid) E
      (P_rc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt bi γ_cl γ_dr γ_dead u_shr)) $$
      [Hbi_sz Halive1 Hdr_auth HI_shr] with #Hsync_inv
  · inext
    unfold P_rc_sync
    ileft
    iexists [], (1 : _root_.Iris.Qp)
    isplitl []; · ipureintro; exact ⟨List.nodup_nil, rfl⟩
    rw [show (∅ : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)) = derefsToMap [] from rfl]
    isplitl [Hbi_sz]; · iapply bi_of_eq $$ Hbi_sz
    iframe Halive1 Hdr_auth
    isplitl []
    · iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    · erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; iapply bi_of_eq $$ HI_shr
  ihave #Hctx : RcCtx (GF := GF) γt τ rcid hv_x $$ []
  · unfold RcCtx
    iexists bi, γ_cl, γ_dr, γ_dead, u_shr
    isplitl []; · ipureintro; exact hshr_plain
    iframe Hreg
    isplitl []; · iapply bi_of_eq $$ Hna_inv
    · iapply bi_of_eq $$ Hsync_inv
  erw [show ∀ P : IProp GF,
      (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
      (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
  imod (wpWith_rc_unpack hm'
      { domain := "rc", op := "new", args := [hv_x],
        extra := some (1, .bot τ), ret := .data (.adt "Rc" (.prod .nat .nat)) } rfl _
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = hv_x ∧ DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(RcCtx γt τ res.1 hv) }
      rfl) $$ Hwp with
    ⟨%hv_spec, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %(rcid, 0) Hctx
  irevert Hpost
  erw [show ∀ P : IProp GF,
      (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) =
      (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) from fun _ => rfl]
  iintro Hpost
  imod Hpost with HΨ
  erw [show ∀ P : IProp GF,
      (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) =
      (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) from fun _ => rfl]
  imodintro
  iintro !>
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp [rcNewExternOf, ExternFun.ofFnLean, rcNewSigOf, LLBC.FunSig.toSymbolicStub,
      FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb]
  have hret_sz : i.fd.retTy.sizeof = 1 := by rw [hi_fd]; rfl
  have hplain_ret : OwnPlainValTy (.adt (rcSpec τ))
      (.adt (rcSpec τ) (.prod (.nat rcid) (.nat 0)) (.nat bi) [.ptr ⟨bi, 0⟩])
      (.adt "Rc" (.prod (.nat rcid) (.nat 0))) :=
    OwnPlainValTy.adt (s := rcSpec τ) (mv := .prod (.nat rcid) (.nat 0))
      (ownAux := .nat bi) (vs := [.ptr ⟨bi, 0⟩]) (by constructor <;> constructor) rfl
  have htm_ret : TyMatchesLLBC i.fd.retTy
      (.adt (rcSpec τ) (.prod (.nat rcid) (.nat 0)) (.nat bi) [.ptr ⟨bi, 0⟩])
      (.adt "Rc" (.prod (.nat rcid) (.nat 0))) := by
    rw [hi_fd]; exact .plain rfl hplain_ret
  iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
    (.adt (rcSpec τ) (.prod (.nat rcid) (.nat 0)) (.nat bi) [.ptr ⟨bi, 0⟩])
    (.adt "Rc" (.prod (.nat rcid) (.nat 0)))
    hno_mut (by rw [hret_sz]; rfl) rfl rfl (by rw [hret_sz]; rfl) htm_ret (by rw [hi_fd]; rfl)) $$
    [Htok0] [HΨ]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    · isplitl []; · ipureintro; rfl
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
      dsimp only [rcSemAdtEntry]
      unfold rcAdtOwn rcCloneTok
      iexists rcid, 0, bi, γ_cl, γ_dr, γ_dead, hv_x
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl⟩
      iframe Hreg Htok0
  · erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase.toPLGS).invGS; iprop(|={E}=> P)) =
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
    imodintro
    dsimp only [rcNewSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy] at h_ret
    have hwrap := wrapReturnData_eq_of_noRegions_rc
      { name := name, params := [("x", toSymbolicTy τ)], locals := [],
        retVar := "_extern_ret", retTy := LLBCSharp.Ty.adt (rcSpec τ),
        body := LLBCSharp.Stmt.panic } rfl h_ret (rcid, 0)
    have hdt_rc : toDataVal (LLBCSharp.Ty.adt (rcSpec τ)) (rcid, 0) =
        .adt "Rc" (.prod (.nat rcid) (.nat 0)) := rfl
    rw [hdt_rc] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · rw [hi_fd]
    dsimp only [rcNewExternOf, ExternFun.ofFnLean, rcNewSigOf, LLBC.FunSig.toSymbolicStub,
      FunDecl.regions, List.map, List.zip, List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 2. `rc_clone` Soundness -/

open PL.Iris in
private theorem rc_clone_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset)
    (ℓ_pl : LLBC.Loan) (a : PL.Addr) (F_in : LLBCSharp.IrisWP.PosFrac)
    (q : _root_.Iris.Qp) (u_shr : LLBC.Val) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (((ℓ_pl ↦shr[γt]{q} u_shr) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac u_shr) ∗
       LLBC.Iris.shrValCells γt q a u_shr) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E [] [] []
        [(ℓ_pl, F_in.toShrFrac, u_shr)]
        (LLBCSharp.IrisWP.unitBackITree (Eff := SpecE)) Bool.true := by
  iintro #Haddr ⟨Hrem, Hcells⟩
  ihave Hshr_back : LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac u_shr $$ [Hcells Hrem]
  · iapply Hrem
    unfold LLBC.Iris.shrLoanTok
    iexists a; iframe Haddr Hcells
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ _
    imodintro
    dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
    isplitl [Hshr_back]
    · iexists a; iframe Haddr Hshr_back
    · ipureintro; trivial
  · iintro %loanHVs %Φ_panic %Ψ %hlen Hwp _ _
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    irevert Hwp
    dsimp only [LLBCSharp.IrisWP.unitBackITree, LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro Hfupd
    imod Hfupd with HΨ
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe HΨ
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, LLBCSharp.IrisWP.rawShrTokBag,
      LLBCSharp.IrisWP.rawShrTok]
    isplitl []; · ipureintro; trivial
    isplitl [Hshr_back]
    · iexists a; iframe Haddr Hshr_back
    · ipureintro; trivial

open PL.Iris in
private theorem wp_rc_clone_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_r b_ptr b_cnt retBlock : PL.BlockId}
    {a_r : PL.Addr} {q_r : _root_.Iris.Qp} {bi : PL.BlockId} {cnt : Int} {Φ : RtVal → IProp GF}
    (hr : calleeEnv "r" = some b_r) (hptr : calleeEnv "ptr" = some b_ptr)
    (hcnt : calleeEnv "cnt" = some b_cnt) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (a_r ↦cell{.own q_r} .ptr ⟨bi, 0⟩) -∗
      (⟨bi, 0⟩ ↦cell .lit (.int cnt)) -∗
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_r, [.ptr a_r]), (b_ptr, [.bot]), (b_cnt, [.bot])] -∗
      ((a_r ↦cell{.own q_r} .ptr ⟨bi, 0⟩) -∗
       (⟨bi, 0⟩ ↦cell .lit (.int (cnt + 1))) -∗
       |={E}=> ▷ iprop(|={E}=> Φ (.val [.ptr ⟨bi, 0⟩]))) -∗
      WP (Expr.callWrap [b_r, b_ptr, b_cnt] retBlock 1
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ptr") (.op (.copy (.deref (.var "r")) 1)))
              (.seq (.assign (.var "cnt") (.op (.copy (.deref (.var "ptr")) 1)))
                (.seq (.assign (.deref (.var "ptr")) (.binop .add (.copy (.var "cnt") 1) (.lit (.int 1))))
                  (.seq (.assign (.var "ret") (.op (.copy (.var "ptr") 1))) .ret)))))) @ st; E {{ Φ }} := by
  dsimp only [ownBlocks]
  iintro Ha_r Hbi0 Hret_sz Hret_sl ⟨Hbr_sz, Hbr_sl, Hbp_sz, Hbp_sl, Hbc_sz, Hbc_sl, _⟩ Hcont
  iapply _root_.Iris.wp_fupd
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hr, hptr, hcnt, hret]
  dsimp only
  ihave Hret_sz_hold : iprop(True ∗ (retBlock ↦sz 1)) $$ [Hret_sz]
  · isplitl []; · ipureintro; trivial
    · iexact Hret_sz
  pl_steps
  dsimp only [evalBinOp]
  pl_steps
  icases Hret_sz_hold with ⟨_, Hret_sz⟩
  imod Hcont $$ Ha_r Hbi0 with HΦ
  pl_steps
  iexact HΦ

theorem rcClone_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (rcCloneExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRcMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (rcCloneExternOf τ name) := by
  intro instGS hrc_adt hm
  refine externFnBodySound_unary_shr (ef := rcCloneExternOf τ name)
    (fLean := rcCloneFnOf τ name) hfind_sem rfl rfl rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x ℓ_pl F_in q v_in a hvs_in hv_in_llbc hhvs_eq hx_shr
    hshr_plain hv_sz calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS'
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasRcMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS) _ MSpecs :=
    hasRcMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  obtain ⟨b_ptr, b_cnt, rfl⟩ : ∃ b0 b1, localBlocks' = [b0, b1] := by
    rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;>
      simp_all [rcCloneExternOf, ExternFun.ofFnLean, rcClonePLDeclOf]
  have hr_env : calleeEnv "r" = some b_r := by
    simpa [PL.lookupVarBlock, rcCloneExternOf, ExternFun.ofFnLean, rcClonePLDeclOf] using henv "r"
  have hptr_env : calleeEnv "ptr" = some b_ptr := by
    simpa [PL.lookupVarBlock, rcCloneExternOf, ExternFun.ofFnLean, rcClonePLDeclOf] using henv "ptr"
  have hcnt_env : calleeEnv "cnt" = some b_cnt := by
    simpa [PL.lookupVarBlock, rcCloneExternOf, ExternFun.ofFnLean, rcClonePLDeclOf] using henv "cnt"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, rcCloneExternOf, ExternFun.ofFnLean, rcClonePLDeclOf] using henv "ret"
  let rcid : Nat := x.1
  let cid : Nat := x.2
  dsimp only [toSymbolicTy] at hshr_plain
  cases hshr_plain with
  | @adt s_r mv_r aux_r hmv_r =>
    have hm_eq : LLBC.toModelVal (rcSpec τ).model x = .prod (.nat rcid) (.nat cid) := rfl
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc_blocks
    iclear Hprog Hall
    irevert Hret_sz Hret_sl Hloc_blocks
    dsimp only [rcCloneExternOf, rcClonePLDeclOf, ExternFun.ofFnLean]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
      PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    rw [show List.replicate 1 PL.Cell.bot = [PL.Cell.bot] from rfl]
    iintro Hret_sz Hret_sl ⟨Hbp_sz, Hbp_sl, Hbc_sz, Hbc_sl, _⟩
    irevert Hshr_cells; rw [hm_eq]
    unfold LLBC.Iris.shrValCells
    erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
    dsimp only [rcSemAdtEntry]
    unfold rcAdtShr
    iintro ⟨%rcid', %cid', %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv_eq, %hshr_eq⟩, Ha_r, #Hreg, Htok_cid⟩
    injection hmv_eq with hrcid_eq hcid_eq
    injection hrcid_eq with hrcid_eq; injection hcid_eq with hcid_eq
    subst hrcid_eq hcid_eq
    irevert Hwp
    erw [cast_eq]
    dsimp only [rcCloneFnOf]
    have h_ret : (Nat × Nat) = EraseReturn (E := SpecE) (rcCloneSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, rcCloneSig_noMut τ name]
      simp [rcCloneSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, rcSpec, eraseTy,
        LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
    erw [wpWith_rc_cast h_ret]
    dsimp only [rcCloneCore, SpecE.call]
    iintro Hwp
    unfold LLBC.Iris.LWP
    iintro Hth
    unfold LLBC.Iris.LLBCThread
    icases Hth with ⟨%Ω, %hΩ_llbc, Hloc, Hcells, HnaPool⟩
    iapply _root_.Iris.fupd_wp
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
    imod (wpWith_rc_unpack hm'
        { domain := "rc", op := "clone", args := [.adt "Rc" (.prod (.nat rcid) (.nat cid))],
          extra := some (1, .bot τ), ret := .data (.adt "Rc" (.prod .nat .nat)) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
            RcCtx γt τ rcid hv),
          Post := fun hv res => iprop(⌜res.1 = rcid⌝ ∗ RcCtx γt τ rcid hv) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨_, #Hctx⟩, Hpost⟩
    ihave #Hctx_cp := Hctx
    irevert Hctx
    unfold RcCtx
    iintro ⟨%bi', %γ_cl', %γ_dr', %γ_dead', %u_shr', %hshr_plain', #Hreg', #Hna_inv, #Hsync_inv⟩
    icases rcReg_agree $$ Hreg Hreg' with %hinfo_eq
    rcases hinfo_eq with ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    imod (_root_.Iris.NonAtomicInvariant.inv_acc
        (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
        (CoPset.subseteq_top)) $$ Hna_inv HnaPool with
      ⟨Hlat_na, HnaPool', Hclose_na⟩
    imod Hlat_na with Hna_inner
    irevert Hna_inner; unfold P_rc_unsync
    iintro ⟨%clones, %hnd_cl, Hbi0_dead, Hcl_auth⟩
    irevert Htok_cid; unfold rcCloneTok; iintro Htok_cid
    icases _root_.Iris.ghost_map_lookup $$ Hcl_auth Htok_cid with %hlook_cid
    have hmem_cid : cid ∈ clones := (clonesToMap_get?_iff clones cid).mp hlook_cid
    have hnot_emp : clones.isEmpty = false := by
      cases clones with
      | nil => cases hmem_cid
      | cons _ _ => rfl
    irevert Hbi0_dead; rw [hnot_emp]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨Hbi0, Halive0⟩
    imodintro
    ihave Hblocks :
        (@PL.Iris.ownBlocks hlc GF _ [(b_r, [.ptr a]), (b_ptr, [.bot]), (b_cnt, [.bot])]) $$
        [Hbr_sz Hbr_sl Hbp_sz Hbp_sl Hbc_sz Hbc_sl]
    · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      rw [show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_r (.own 1) [PL.Cell.ptr a].length) = (b_r ↦sz [PL.Cell.ptr a].length) from rfl,
          show (@PL.Iris.pointsToSlice hlc GF instBase.toPLGS ⟨b_r, 0⟩ (.own 1) [.ptr a]) = (⟨b_r, 0⟩ ↦slice [.ptr a]) from rfl,
          show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_ptr (.own 1) [PL.Cell.bot].length) = (b_ptr ↦sz [PL.Cell.bot].length) from rfl,
          show (@PL.Iris.pointsToSlice hlc GF instBase.toPLGS ⟨b_ptr, 0⟩ (.own 1) [.bot]) = (⟨b_ptr, 0⟩ ↦slice [.bot]) from rfl,
          show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_cnt (.own 1) [PL.Cell.bot].length) = (b_cnt ↦sz [PL.Cell.bot].length) from rfl,
          show (@PL.Iris.pointsToSlice hlc GF instBase.toPLGS ⟨b_cnt, 0⟩ (.own 1) [.bot]) = (⟨b_cnt, 0⟩ ↦slice [.bot]) from rfl]
      iframe Hbr_sz Hbr_sl Hbp_sz Hbp_sl Hbc_sz Hbc_sl
    irevert Ha_r Hbi0 Hret_sz Hret_sl Hblocks
    erw [show (@PL.Iris.pointsToCell hlc GF _ a (.own q) (.ptr ⟨bi, 0⟩)) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own q) (.ptr ⟨bi, 0⟩)) from rfl,
        show (@PL.Iris.pointsToCell hlc GF _ ⟨bi, 0⟩ (.own 1) (.lit (.int clones.length))) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨bi, 0⟩ (.own 1) (.lit (.int clones.length))) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS retBlock (.own 1) 1) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) 1) from rfl,
        show (@PL.Iris.pointsToSlice hlc GF instBase.toPLGS ⟨retBlock, 0⟩ (.own 1) [PL.Cell.bot]) =
        (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) [PL.Cell.bot]) from rfl,
        show (@PL.Iris.ownBlocks hlc GF _ [(b_r, [.ptr a]), (b_ptr, [.bot]), (b_cnt, [.bot])]) =
        (@PL.Iris.ownBlocks hlc GF instGS'.toLLBCBaseGS.toPLGS [(b_r, [.ptr a]), (b_ptr, [.bot]), (b_cnt, [.bot])]) from rfl]
    iintro Ha_r Hbi0 Hret_sz Hret_sl Hblocks
    iapply (@wp_rc_clone_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
        calleeEnv b_r b_ptr b_cnt retBlock a q bi clones.length _
        hr_env hptr_env hcnt_env hret_env) $$
      Ha_r Hbi0 Hret_sz Hret_sl Hblocks
    iintro Ha_r Hbi0
    erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
      (@uPred_fupd_instance GF hlc _) from rfl]
    irevert Ha_r Hbi0
    rw [show (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own q) (.ptr ⟨bi, 0⟩)) =
        (iprop(a ↦cell{.own q} .ptr ⟨bi, 0⟩)) from rfl,
        show (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨bi, 0⟩ (.own 1) (.lit (.int ((clones.length : Int) + 1)))) =
        (iprop(⟨bi, 0⟩ ↦cell .lit (.int ((clones.length : Int) + 1)))) from rfl]
    iintro Ha_r Hbi0
    have hinv_base_to_gs' : ∀ P : IProp GF,
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) =
        (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase.toPLGS).invGS; iprop(|={E}=> P)) := fun _ => rfl
    let cid_new : Nat := freshNatKey clones
    have hnot_mem : cid_new ∉ clones := freshNatKey_not_mem clones
    have hnone_new : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
        (clonesToMap clones) cid_new = none := by
      cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (clonesToMap clones) cid_new with
      | none => rfl
      | some u => cases u; exact absurd ((clonesToMap_get?_iff clones cid_new).mp h) hnot_mem
    have Hins := _root_.Iris.ghost_map_insert (GF := GF) (K := Nat) (V := Unit) (H := NatMapF)
      cid_new () hnone_new (γ := γ_cl) (m := clonesToMap clones)
    imod Hins $$ Hcl_auth with ⟨Hcl_auth', Htok_new⟩
    have hmap_new : _root_.Iris.Std.PartialMap.insert (M := NatMapF) (clonesToMap clones) cid_new () =
        clonesToMap (cid_new :: clones) := rfl
    irevert Hcl_auth'; rw [hmap_new]; iintro Hcl_auth'
    have hlen_new : ((clones.length : Int) + 1) = ((cid_new :: clones).length : Int) := by
      simp [List.length_cons]
    irevert Hbi0; rw [hlen_new]; iintro Hbi0
    imod Hclose_na $$ [Hbi0 Halive0 Hcl_auth' HnaPool'] with HnaPool''
    · iframe HnaPool'
      inext
      iexists (cid_new :: clones)
      isplitl []; · ipureintro; exact List.nodup_cons.mpr ⟨hnot_mem, hnd_cl⟩
      isplitl [Hbi0 Halive0]
      · simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
        isplitl [Hbi0]; · iapply bi_of_eq $$ Hbi0
        · iexact Halive0
      · iexact Hcl_auth'
    ihave Hprem_post : ⌜(rcid, cid_new).1 = rcid⌝ ∗ RcCtx (GF := GF) γt τ rcid hv_in $$ []
    · isplitl []; · ipureintro; rfl
      · unfold RcCtx P_rc_unsync; iexact Hctx_cp
    irevert Hprem_post; unfold RcCtx P_rc_unsync; iintro Hprem_post
    ispecialize Hpost $$ %(rcid, cid_new) Hprem_post
    irevert Hpost; erw [hinv_base_to_gs']; iintro Hpost
    imod Hpost with HΨ
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) =
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) from fun _ => rfl]
    imodintro
    inext
    imodintro
    isplitl [Hloc Hcells HnaPool'']
    · iexists Ω
      isplitl []; · ipureintro; exact hΩ_llbc
      iframe Hloc Hcells HnaPool''
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact rcCloneSig_noMut τ name
    have hret_sz : i.fd.retTy.sizeof = 1 := by rw [hi_fd]; rfl
    have hplain_ret : OwnPlainValTy (.adt (rcSpec τ))
        (.adt (rcSpec τ) (.prod (.nat rcid) (.nat cid_new)) (.nat bi) [.ptr ⟨bi, 0⟩])
        (.adt "Rc" (.prod (.nat rcid) (.nat cid_new))) :=
      OwnPlainValTy.adt (s := rcSpec τ) (mv := .prod (.nat rcid) (.nat cid_new))
        (ownAux := .nat bi) (vs := [.ptr ⟨bi, 0⟩]) (by constructor <;> constructor) rfl
    have htm_ret : TyMatchesLLBC i.fd.retTy
        (.adt (rcSpec τ) (.prod (.nat rcid) (.nat cid_new)) (.nat bi) [.ptr ⟨bi, 0⟩])
        (.adt "Rc" (.prod (.nat rcid) (.nat cid_new))) := by
      rw [hi_fd]; exact .plain rfl hplain_ret
    iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
      (.adt (rcSpec τ) (.prod (.nat rcid) (.nat cid_new)) (.nat bi) [.ptr ⟨bi, 0⟩])
      (.adt "Rc" (.prod (.nat rcid) (.nat cid_new)))
      hno_mut (by rw [hret_sz]; rfl) rfl rfl (by rw [hret_sz]; rfl) htm_ret (by rw [hi_fd]; rfl)) $$
      [Htok_new] [HΨ]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      · isplitl []; · ipureintro; rfl
        erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
        dsimp only [rcSemAdtEntry]
        unfold rcAdtOwn rcCloneTok
        iexists rcid, cid_new, bi, γ_cl, γ_dr, γ_dead, hv_in
        isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl⟩
        iframe Hreg Htok_new
    · erw [show ∀ P : IProp GF,
          (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase.toPLGS).invGS; iprop(|={E}=> P)) =
          (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
      imodintro
      have hwrap := wrapReturnData_eq_of_noMut_rc
        (rcCloneSigOf τ name).toSymbolicStub (rcCloneSig_noMut τ name)
        h_ret (rcid, cid_new)
      have hdt_rc : toDataVal (rcCloneSigOf τ name).toSymbolicStub.retTy (rcid, cid_new) =
          .adt "Rc" (.prod (.nat rcid) (.nat cid_new)) := rfl
      rw [hdt_rc] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd, hv_in_llbc, hx_shr]
      dsimp only [rcCloneExternOf, ExternFun.ofFnLean, rcCloneSigOf, LLBC.FunSig.toSymbolicStub,
        FunDecl.regions, FunDecl.params, List.map, List.zip, List.zipWith]
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [toSymbolicTy, llbcLoansAt, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, shrTokAt, List.filter, beq_self_eq_true, List.map, Bool.not_false]
      rw [show LLBC.toModelVal (rcSpec τ).model x = .prod (.nat rcid) (.nat cid) from hm_eq]
      ihave #Haddr_gs : (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
      · iapply bi_of_eq $$ Haddr
      ihave Hcells_gs :
          (@LLBC.Iris.shrValCells hlc GF instGS' γt q a
            (.adtShr (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r)) $$ [Ha_r Htok_cid]
      · unfold LLBC.Iris.shrValCells
        erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
        dsimp only [rcSemAdtEntry]
        unfold rcAdtShr rcCloneTok
        iexists rcid, cid, bi, γ_cl, γ_dr, γ_dead, hv_in
        isplitl []; · ipureintro; exact ⟨rfl, hshr_eq⟩
        isplitl [Ha_r]; · iapply bi_of_eq $$ Ha_r
        iframe Hreg Htok_cid
      iapply (@rc_clone_unitBack_absInterp hlc GF instGS' { mspecs := MSpecs γt }
        γt E ℓ_pl a F_in q (.adtShr (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r)) $$
        Haddr_gs [Hrem Hcells_gs]
      isplitl [Hrem]
      · iapply bi_of_eq $$ Hrem
      · iexact Hcells_gs

/-! #### 3. `rc_deref` Soundness (`emitBack := false`) -/

open PL.Iris in
private theorem wp_rc_deref_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_r retBlock : PL.BlockId}
    {a : PL.Addr} {q_r : _root_.Iris.Qp} {bi : PL.BlockId} {Φ : RtVal → IProp GF}
    (hr : calleeEnv "r" = some b_r) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (a ↦cell{.own q_r} .ptr ⟨bi, 0⟩) -∗
      (⟨b_r, 0⟩ ↦cell .ptr a) -∗
      (⟨retBlock, 0⟩ ↦cell .bot) -∗
      (b_r ↦sz 1) -∗
      ((a ↦cell{.own q_r} .ptr ⟨bi, 0⟩) -∗
       (⟨b_r, 0⟩ ↦cell .ptr a) -∗
       (⟨retBlock, 0⟩ ↦cell .ptr ⟨bi, 1⟩) -∗
       (b_r ↦sz 1) -∗
       WP (Expr.callWrap [b_r] retBlock 1 (.val (.eff .ret))) @ st; E {{ Φ }}) -∗
      WP (Expr.callWrap [b_r] retBlock 1
        (toRuntimeStmt calleeEnv
          (.seq (.assign (.var "ret") (.rawPtr (.proj (.deref (.deref (.var "r"))) 1))) .ret))) @ st; E {{ Φ }} := by
  iintro Ha_r Hbr_c Hret_c Hbr_sz Hcont
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hr, hret]
  dsimp only
  pl_steps
  rw [show ({ blockId := bi, offset := 0 } : PL.Addr).shift 1 = ⟨bi, 1⟩ from rfl,
      show ({ blockId := bi, offset := 1 } : PL.Addr).shift 0 = ⟨bi, 1⟩ from rfl]
  iapply Hcont $$ Ha_r Hbr_c Hret_c Hbr_sz

open PL.Iris in
private theorem wp_rc_deref_atomic_ret {hlc : HasLC} {st : Stuckness} {E1 E2 : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {b_r retBlock : PL.BlockId} {a : PL.Addr} {bi : PL.BlockId}
    {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (|={E1, E2}=>
        (b_r ↦sz 1) ∗ (⟨b_r, 0⟩ ↦cell .ptr a) ∗
        (retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦cell .ptr ⟨bi, 1⟩) ∗
        ▷ (|={E2, E1}=> Φ (.val [.ptr ⟨bi, 1⟩]))) -∗
      WP (Expr.callWrap [b_r] retBlock 1 (.val (.eff .ret))) @ st; E1 {{ Φ }} := by
  iintro H
  iapply (_root_.Iris.wp_atomic (E1 := E1) (E2 := E2))
  imod H with ⟨Hbr_sz, Hbr_c, Hret_sz, Hret_c, Hpost⟩
  imodintro
  iapply (wp_callWrap_ret [(b_r, [.ptr a])]
    (localBlocks := [b_r]) (retSz := 1) (v_ret := [.ptr ⟨bi, 1⟩]) rfl rfl) $$
    [Hbr_sz Hbr_c] Hret_sz [Hret_c]
  · dsimp only [ownBlocks]; iframe Hbr_sz
    isplitl [Hbr_c]
    · iapply (pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a)).mpr $$ Hbr_c
    · ipureintro; trivial
  · iapply (pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.ptr ⟨bi, 1⟩)).mpr $$ Hret_c
  · iintro !>; iexact Hpost

open PL.Iris in
private theorem rc_deref_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset)
    (ℓ_out : LLBC.Loan) (F_out : LLBCSharp.IrisWP.PosFrac) (u_out : LLBC.Val)
    (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac) (u_in : LLBC.Val) :
    ⊢@{IProp GF}
      (LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_out, F_out.toShrFrac, u_out)] ={E}=∗
       LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_pl, F_in.toShrFrac, u_in)]) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E [] []
        [(ℓ_out, F_out.toShrFrac, u_out)] [(ℓ_pl, F_in.toShrFrac, u_in)]
        (LLBCSharp.IrisWP.unitBackITree (Eff := SpecE)) Bool.true := by
  iintro Hreclaim
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hbag; iapply Hreclaim $$ Hbag
  · iintro %loanHVs %Φ_panic2 %Ψ2 %hlen_l Hwp_b _ Hbag
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [LLBCSharp.IrisWP.unitBackITree, LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro Hwp_b
    imod Hwp_b
    imod Hreclaim $$ Hbag with Hbag'
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe Hwp_b Hbag'
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
    ipureintro; trivial

theorem rcDeref_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (rcDerefExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRcMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (rcDerefExternOf τ hnb name) := by
  intro instGS hrc_adt hm
  refine externFnBodySound_unary_shr (ef := rcDerefExternOf τ hnb name)
    (fLean := rcDerefFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x ℓ_pl F_in q_r v_in a hvs_in hv_in_llbc hhvs_eq hx_shr
    hshr_plain hv_sz calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS'
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasRcMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS) _ MSpecs :=
    hasRcMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
  subst hlb_nil
  have hr_env : calleeEnv "r" = some b_r := by
    simpa [PL.lookupVarBlock, rcDerefExternOf, ExternFun.ofFnLean, rcDerefPLDeclOf] using henv "r"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, rcDerefExternOf, ExternFun.ofFnLean, rcDerefPLDeclOf] using henv "ret"
  let rcid : Nat := x.1
  let cid : Nat := x.2
  dsimp only [toSymbolicTy] at hshr_plain
  cases hshr_plain with
  | @adt s_r mv_r aux_r hmv_r =>
    have hm_eq : LLBC.toModelVal (rcSpec τ).model x = .prod (.nat rcid) (.nat cid) := rfl
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem_r Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl _
    iclear Hprog Hall
    icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a)).mp $$ Hbr_sl with Hbr_c
    irevert Hret_sz Hret_sl
    dsimp only [rcDerefExternOf, rcDerefPLDeclOf, ExternFun.ofFnLean]
    rw [show List.replicate 1 PL.Cell.bot = [PL.Cell.bot] from rfl]
    iintro Hret_sz Hret_sl
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    irevert Hshr_cells; rw [hm_eq]
    unfold LLBC.Iris.shrValCells
    erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
    dsimp only [rcSemAdtEntry]
    unfold rcAdtShr
    iintro ⟨%rcid', %cid', %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv_eq, %hshr_eq⟩, Ha_r, #Hreg, Htok_cid⟩
    injection hmv_eq with hrcid_eq hcid_eq
    injection hrcid_eq with hrcid_eq; injection hcid_eq with hcid_eq
    subst hrcid_eq hcid_eq
    irevert Hwp
    erw [cast_eq]
    dsimp only [rcDerefFnOf]
    have h_ret : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (rcDerefSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, rcDerefSig_noMut τ hnb name]
      simp [rcDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_rc_cast h_ret]
    dsimp only [rcDerefCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    unfold LLBC.Iris.LWP
    iintro Hth
    unfold LLBC.Iris.LLBCThread
    icases Hth with ⟨%Ω, %hΩ_llbc, Hloc, Hcells, HnaPool⟩
    iapply _root_.Iris.fupd_wp
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
    imod (wpWith_rc_unpack hm'
        { domain := "rc", op := "deref", args := [.adt "Rc" (.prod (.nat rcid) (.nat cid))],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ RcCtx γt τ rcid hv),
          Post := fun hv res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) }
        rfl) $$ Hwp with
      ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, #Hctx⟩, Hpost⟩
    irevert Hctx
    unfold RcCtx
    iintro ⟨%bi', %γ_cl', %γ_dr', %γ_dead', %u_shr, %hshr_plain, #Hreg', #Hna_inv, #Hsync_inv⟩
    icases rcReg_agree $$ Hreg Hreg' with %hinfo_eq
    rcases hinfo_eq with ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    have hshr_sym : ShrPlainValTy (toSymbolicTy τ) u_shr hv_in := by
      apply ShrPlainValTy.to_llbc.mpr
      simpa [toLLBCTy_toSymbolicTy] using hshr_plain
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hshr_sym.valHasType
    ispecialize Hpost $$ %z_out [//]
    imod Hpost with Hcont
    irevert Hcont
    rw [wpWith_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) =
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) from fun _ => rfl]
    imodintro
    -- Execute `PL` body up to `callWrap_ret`
    irevert Ha_r Hbr_c Hret_c Hbr_sz Hret_sz
    rw [show (@PL.Iris.pointsToCell hlc GF _ a (.own q_r) (.ptr ⟨bi, 0⟩)) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own q_r) (.ptr ⟨bi, 0⟩)) from rfl,
        show (@PL.Iris.pointsToCell hlc GF instBase.toPLGS ⟨b_r, 0⟩ (.own 1) (.ptr a)) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨b_r, 0⟩ (.own 1) (.ptr a)) from rfl,
        show (@PL.Iris.pointsToCell hlc GF instBase.toPLGS ⟨retBlock, 0⟩ (.own 1) .bot) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) .bot) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_r (.own 1) 1) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS b_r (.own 1) 1) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS retBlock (.own 1) 1) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) 1) from rfl]
    iintro Ha_r Hbr_c Hret_c Hbr_sz Hret_sz
    iapply (@wp_rc_deref_pl_body hlc st E GF instGS'.toLLBCBaseGS.toPLGS
        calleeEnv b_r retBlock a q_r bi _ hr_env hret_env) $$
      Ha_r Hbr_c Hret_c Hbr_sz
    iintro Ha_r Hbr_c Hret_c Hbr_sz
    -- Open `inv (libSyncN .@ rcid)` around atomic `callWrap_ret` to strip `▷` from `P_rc_sync`!
    have hsub_sync : (↑(LLBC.Iris.libSyncN .@ rcid) : CoPset) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_rcid_sub_syncN rcid) hsub
    iapply (@wp_rc_deref_atomic_ret hlc st E (E \ ↑(LLBC.Iris.libSyncN .@ rcid))
      GF instGS'.toLLBCBaseGS.toPLGS b_r retBlock a bi)
    erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
      (@uPred_fupd_instance GF hlc _) from rfl]
    imod (_root_.Iris.inv_acc hsub_sync) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
    imodintro
    iframe Hbr_sz Hbr_c Hret_sz Hret_c
    · iintro !>
      erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
        (@uPred_fupd_instance GF hlc _) from rfl]
      irevert Ha_r
      rw [show (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS a (.own q_r) (.ptr ⟨bi, 0⟩)) =
          (iprop(a ↦cell{.own q_r} .ptr ⟨bi, 0⟩)) from rfl]
      iintro Ha_r
      irevert HP_sync; unfold P_rc_sync
      iintro (H_alive | H_freed)
      · icases H_alive with ⟨%derefs, %q_rem, ⟨%hnd_dr, %hsum_dr⟩, Hbi_sz, Halive1, Hdr_auth,
          Hderef_toks, HI_shr⟩
        -- Split `rcCloneTok γ_cl cid q_r` and `I_T.shr γt q_rem ⟨bi, 1⟩ u_shr`
        irevert Htok_cid; rw [← _root_.Iris.Qp.half_add_half q_r]; iintro Htok_cid
        icases (Fractional.fractional (Φ := fun q => rcCloneTok (GF := GF) γ_cl cid q)
            q_r.half q_r.half).mp $$ Htok_cid with
          ⟨Htok_keep, Htok_inv⟩
        irevert HI_shr; erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; rw [← _root_.Iris.Qp.half_add_half q_rem]; iintro HI_shr
        icases ((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt ⟨bi, 1⟩ u_shr).fractional
            q_rem.half q_rem.half |>.mp $$ HI_shr with
          ⟨HI_shr_keep, HI_shr_out⟩
        let did : Nat := freshNatKey (derefs.map Prod.fst)
        have hnot_mem_did : did ∉ derefs.map Prod.fst := freshNatKey_not_mem (derefs.map Prod.fst)
        have hnone_did : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
            (derefsToMap derefs) did = none := by
          cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (derefsToMap derefs) did with
          | none => rfl
          | some info =>
            exfalso
            have hm := (derefsToMap_get?_iff derefs hnd_dr did info).mp h
            exact hnot_mem_did (List.mem_map.mpr ⟨_, hm, rfl⟩)
        imod (_root_.Iris.ghost_map_insert did (q_rem.half, cid, q_r.half) hnone_did) $$
            Hdr_auth with ⟨Hdr_auth', Hderef_tok⟩
        have hmap_dr' : _root_.Iris.Std.PartialMap.insert (M := NatMapF) (derefsToMap derefs)
            did (q_rem.half, cid, q_r.half) =
            derefsToMap ((did, q_rem.half, cid, q_r.half) :: derefs) := rfl
        irevert Hdr_auth'; rw [hmap_dr']; iintro Hdr_auth'
        have hnd_dr' : (((did, q_rem.half, cid, q_r.half) :: derefs).map Prod.fst).Nodup := by
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨hnot_mem_did, hnd_dr⟩
        have hsum_dr' : match qSumDerefs ((did, q_rem.half, cid, q_r.half) :: derefs) with
            | none => q_rem.half = 1
            | some sg => q_rem.half + sg = 1 := by
          cases hq : qSumDerefs derefs with
          | none =>
            have hnil : derefs = [] := by
              cases derefs with
              | nil => rfl
              | cons x xs =>
                obtain ⟨s1, hs1⟩ := qSumDerefs_some_of_ne_nil (x :: xs) (by nofun)
                rw [hq] at hs1; cases hs1
            subst hnil
            rw [hq] at hsum_dr
            simp only [qSumDerefs]
            rw [hsum_dr]; exact _root_.Iris.Qp.half_add_half 1
          | some sg =>
            rw [hq] at hsum_dr
            rw [qSumDerefs_cons_ne hq]
            apply Subtype.ext
            have h1 := congrArg (fun x : _root_.Iris.Qp => x.val) hsum_dr
            have h2 := congrArg (fun x : _root_.Iris.Qp => x.val) (_root_.Iris.Qp.half_add_half q_rem)
            change q_rem.val + sg.val = 1 at h1
            change q_rem.half.val + q_rem.half.val = q_rem.val at h2
            change q_rem.half.val + (q_rem.half.val + sg.val) = 1
            grind
        imod Hclose_sync $$ [Hbi_sz Halive1 Hdr_auth' Hderef_toks Htok_inv HI_shr_keep] with -
        · inext
          ileft
          iexists ((did, q_rem.half, cid, q_r.half) :: derefs), q_rem.half
          isplitl []; · ipureintro; exact ⟨hnd_dr', hsum_dr'⟩
          iframe Hbi_sz Halive1 Hdr_auth' HI_shr_keep
          rw [BigSepL.bigSepL_cons.to_eq]
          iframe Htok_inv Hderef_toks
        -- Mint loan address `ℓ_out` for `&'0 T`
        imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, 1⟩) with ⟨%ℓ_out, #Haddr_out⟩
        ihave Hshr_cells_out : LLBC.Iris.shrValCells (GF := GF) γt q_rem.half ⟨bi, 1⟩ u_shr $$ [HI_shr_out]
        · irevert HI_shr_out
          erw [show lp.adtEnv = LLBC.Iris.LLBCGS.adtEnv from rfl]
          iintro HI_shr_out
          iapply (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mp
          iapply bi_of_eq $$ HI_shr_out
        let F_out : PosFrac := PosFrac.const q_rem.half
        ihave Hshr_loan_out : shrLoanTokFrac (GF := GF) γt ℓ_out F_out.toShrFrac u_shr $$ [Hshr_cells_out]
        · rw [PosFrac.const_toShrFrac]
          iapply (shrLoanTokFrac_const_equiv γt ℓ_out q_rem.half u_shr).mpr
          unfold LLBC.Iris.shrLoanTok
          iexists ⟨bi, 1⟩
          isplitl []; · iapply bi_of_eq $$ Haddr_out
          · iexact Hshr_cells_out
        -- Build `Hreclaim` for `'0`'s `ConcreteAbsInterpG` (0 steps, no `LLBCThread`)
        have h_reclaim :
            (rcReg (GF := GF) rcid (γt, bi, γ_cl, γ_dr, γ_dead, hv_in) ∗
             (ℓ_out ↦addr ⟨bi, 1⟩) ∗
             (ℓ_pl ↦addr a) ∗
             _root_.Iris.inv (LLBC.Iris.libSyncN .@ rcid)
               (P_rc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt bi γ_cl γ_dr γ_dead u_shr) ∗
             rcDerefTok (GF := GF) γ_dr did (q_rem.half, cid, q_r.half) ∗
             (a ↦cell{.own q_r} .ptr ⟨bi, 0⟩) ∗
             rcCloneTok γ_cl cid q_r.half ∗
             (LLBC.Iris.shrLoanTok γt ℓ_pl q_r (.adtShr (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r) -∗
               shrLoanTokFrac γt ℓ_pl F_in.toShrFrac (.adtShr (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r))) ⊢@{IProp GF}
              rawShrTokBag γt [(ℓ_out, F_out.toShrFrac, u_shr)] ={E}=∗
                rawShrTokBag γt [(ℓ_pl, F_in.toShrFrac,
                  (.adtShr (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r))] := by
          iintro ⟨#Hreg_in, #Haddr_out_in, #Haddr_in, #Hsync_inv_in, Hdtok, Ha_r_in, Htok_keep_in, Hrem_in⟩ Hbag_out
          irevert Hbag_out
          dsimp only [rawShrTokBag, rawShrTok]
          iintro ⟨⟨%a_out, Hloan_out, _⟩, _⟩
          have Hloan_out' :
              shrLoanTokFrac (GF := GF) γt ℓ_out F_out.toShrFrac u_shr ⊢
                ∃ a_out', (ℓ_out ↦addr a_out') ∗ LLBC.Iris.shrValCells γt q_rem.half a_out' u_shr := by
            rw [PosFrac.const_toShrFrac]
            exact (shrLoanTokFrac_const_equiv γt ℓ_out q_rem.half u_shr).mp
          icases Hloan_out' $$ Hloan_out with ⟨%a_out', #Haddr_out', Hshr_out_cells⟩
          icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_out_in Haddr_out' with %ha_out_eq
          subst ha_out_eq
          icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mpr $$ Hshr_out_cells with HI_out_ret
          -- Open `inv (libSyncN .@ rcid)` in 0 steps without `LLBCThread`!
          imod (_root_.Iris.inv_acc hsub_sync) $$ Hsync_inv_in with ⟨HP_sync2, Hclose_sync2⟩
          irevert HP_sync2; unfold P_rc_sync
          iintro (H_alive2 | H_freed2)
          · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
            icases H_alive2 with ⟨%derefs2, H_alive2⟩
            icases H_alive2 with ⟨%q_rem2, H_alive2⟩
            icases H_alive2 with ⟨>⟨%hnd2, %hsum2⟩, Hbi_sz2, Halive2, >Hdr_auth2, >Htoks2, HI_shr2⟩
            irevert Hdtok; unfold rcDerefTok; iintro Hdtok
            icases _root_.Iris.ghost_map_lookup $$ Hdr_auth2 Hdtok with %hlook_dr2
            have hmem_dr2 : (did, q_rem.half, cid, q_r.half) ∈ derefs2 :=
              (derefsToMap_get?_iff derefs2 hnd2 did _).mp hlook_dr2
            imod (_root_.Iris.ghost_map_delete did (q_rem.half, cid, q_r.half)) $$
                Hdr_auth2 Hdtok with Hdr_auth2'
            irevert Hdr_auth2'; rw [derefsToMap_delete_eq derefs2 hnd2 did]; iintro Hdr_auth2'
            icases bigSepL_derefs_extract γ_cl derefs2 hnd2 hmem_dr2 $$ Htoks2 with
              ⟨Htok_ret, Htoks2'⟩
            -- Merge `▷ I_T.shr γt q_rem2` and `I_T.shr γt q_rem.half` UNDER `▷`!
            ihave HI_shr2_lat :
                ▷ (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt
                  (q_rem2 + q_rem.half) ⟨bi, 1⟩ u_shr $$ [HI_shr2 HI_out_ret]
            · ihave H_both : (▷ (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt
                    q_rem2 ⟨bi, 1⟩ u_shr ∗
                  ▷ (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt
                    q_rem.half ⟨bi, 1⟩ u_shr) $$ [HI_shr2 HI_out_ret]
              · isplitl [HI_shr2]
                · iapply bi_of_eq $$ HI_shr2
                · inext; iapply bi_of_eq $$ HI_out_ret
              icases _root_.Iris.BI.later_sep.mpr $$ H_both with H_lat_pair
              iapply (_root_.Iris.BI.later_mono
                (((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt ⟨bi, 1⟩ u_shr).fractional
                  q_rem2 q_rem.half).mpr) $$ H_lat_pair
            have hsum2' :
                match qSumDerefs (derefs2.filter (fun p => p.1 != did)) with
                | none => q_rem2 + q_rem.half = 1
                | some sg' => (q_rem2 + q_rem.half) + sg' = 1 := by
              obtain ⟨sg2, hsg2⟩ := qSumDerefs_some_of_ne_nil derefs2 (by intro h; subst h; cases hmem_dr2)
              rw [hsg2] at hsum2
              rcases qSumDerefs_erase hnd2 hmem_dr2 hsg2 with ⟨h_nil, rfl⟩ | ⟨sg', hne', hsg', rfl⟩
              · rw [h_nil]; exact hsum2
              · rw [hsg']
                apply Subtype.ext
                have h1 := congrArg (fun x : _root_.Iris.Qp => x.val) hsum2
                change q_rem2.val + (q_rem.half.val + sg'.val) = 1 at h1
                change (q_rem2.val + q_rem.half.val) + sg'.val = 1
                grind
            imod Hclose_sync2 $$ [Hbi_sz2 Halive2 Hdr_auth2' Htoks2' HI_shr2_lat] with -
            · iapply (_root_.Iris.BI.later_mono _root_.Iris.BI.or_intro_l)
              iapply _root_.Iris.BI.later_exists_mp
              iexists (derefs2.filter (fun p => p.1 != did))
              iapply _root_.Iris.BI.later_exists_mp
              iexists (q_rem2 + q_rem.half)
              repeat iapply _root_.Iris.BI.later_sep.mpr
              isplitl []; · inext; ipureintro; exact ⟨nodup_map_fst_filter_deref derefs2 did hnd2, hsum2'⟩
              isplitl [Hbi_sz2]; · iapply bi_of_eq $$ Hbi_sz2
              isplitl [Halive2]; · iexact Halive2
              isplitl [Hdr_auth2']; · inext; iexact Hdr_auth2'
              isplitl [Htoks2']; · inext; iexact Htoks2'
              · erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; iapply bi_of_eq $$ HI_shr2_lat
            icases (Fractional.fractional (Φ := fun q => rcCloneTok (GF := GF) γ_cl cid q)
                q_r.half q_r.half).mpr $$ [$Htok_keep_in $Htok_ret] with Htok_full
            irevert Htok_full; rw [_root_.Iris.Qp.half_add_half]; iintro Htok_full
            imodintro
            isplitl [Ha_r_in Htok_full Hrem_in]
            · iexists a
              isplitl [Ha_r_in Htok_full Hrem_in]
              · iapply Hrem_in
                unfold LLBC.Iris.shrLoanTok LLBC.Iris.shrValCells
                erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
                dsimp only [rcSemAdtEntry]
                iexists a
                isplitl []; · iapply bi_of_eq $$ Haddr_in
                unfold rcAdtShr
                iexists rcid, cid, bi, γ_cl, γ_dr, γ_dead, hv_in
                isplitl []; · ipureintro; exact ⟨rfl, hshr_eq⟩
                iframe Ha_r_in Hreg_in Htok_full
              · iapply bi_of_eq $$ Haddr_in
            · ipureintro; trivial
          · icases H_freed2 with ⟨_, >Hdr_emp⟩
            irevert Hdtok; unfold rcDerefTok; iintro Hdtok
            icases _root_.Iris.ghost_map_lookup $$ Hdr_emp Hdtok with %hbad
            exfalso
            change _root_.Iris.Std.PartialMap.get? (M := NatMapF)
              (∅ : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)) did =
              some _ at hbad
            rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
            cases hbad
        irevert Ha_r; rw [_root_.Iris.Qp.half_add_half]; iintro Ha_r'
        ihave Hreclaim :
            rawShrTokBag γt [(ℓ_out, F_out.toShrFrac, u_shr)] ={E}=∗
              rawShrTokBag γt [(ℓ_pl, F_in.toShrFrac,
                (.adtShr (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r))] $$
            [Hderef_tok Ha_r' Htok_keep Hrem_r]
        · iapply h_reclaim
          unfold rcDerefTok P_rc_sync LLBC.Iris.shrLoanTok LLBC.Iris.shrValCells
          erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
          dsimp only [rcSemAdtEntry]
          unfold rcAdtShr
          iframe Hreg
          isplitl []; · iapply bi_of_eq $$ Haddr_out
          isplitl []; · iapply bi_of_eq $$ Haddr
          iframe Hsync_inv Hderef_tok Ha_r' Htok_keep Hrem_r
        imodintro
        isplitl [Hloc Hcells HnaPool]
        · iexists Ω
          isplitl []; · ipureintro; exact hΩ_llbc
          iframe Hloc Hcells HnaPool
        unfold funSpecPost
        rw [hi_fd, hv_in_llbc, hx_shr]
        simp only [rcDerefExternOf, ExternFun.ofFnLean,
          rcDerefSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasMutSignature,
          toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.any, List.map, Bool.or_false,
          hasMutBorrows_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]
        iexists (.borrowShr ℓ_out), hv_in, [], [(0, ℓ_out, F_out, u_shr)]
        isplitl []
        · ipureintro
          refine ⟨rfl, rfl, rfl, rfl, .shr hnb, rfl, ?_⟩
          exact List.Forall₂.cons ⟨rfl, rfl, hshr_sym, hshr_sym.sizeof_eq⟩ .nil
        isplitl []
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplitl []
          · iexists ⟨bi, 1⟩
            erw [show (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_out ⟨bi, 1⟩) =
              (@LLBC.Iris.loanAddrTok hlc GF instBase.toLLBCBaseGpreS ℓ_out ⟨bi, 1⟩) from rfl]
            iframe Haddr_out; ipureintro; rfl
          · ipureintro; trivial
        isplitl [Hshr_loan_out]
        · dsimp only [List.map, rawShrTokBag, rawShrTok]
          isplitl [Hshr_loan_out]
          · iexists ⟨bi, 1⟩
            erw [show (@LLBC.Iris.loanAddrTok hlc GF instGS'.toLLBCBaseGS.toLLBCBaseGpreS ℓ_out ⟨bi, 1⟩) =
              (@LLBC.Iris.loanAddrTok hlc GF instBase.toLLBCBaseGpreS ℓ_out ⟨bi, 1⟩) from rfl]
            iframe Hshr_loan_out Haddr_out
          · ipureintro; trivial
        isplitl [HΨ]
        · erw [show ∀ P : IProp GF,
              (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase.toPLGS).invGS; iprop(|={E}=> P)) =
              (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
          imodintro
          have hwrap := wrapReturnData_eq_of_noMut_rc
            (rcDerefSigOf τ name).toSymbolicStub (rcDerefSig_noMut τ hnb name)
            h_ret (dataToEraseTy (toSymbolicTy τ) z_out)
          rw [show toDataVal (rcDerefSigOf τ name).toSymbolicStub.retTy
              (dataToEraseTy (toSymbolicTy τ) z_out) = hv_in by
            simp only [rcDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
              LLBCSharp.toDataVal_ref_eq, toDataVal_dataToEraseTy, hz_out]] at hwrap
          irevert HΨ; erw [hwrap]; iintro $
        dsimp only [List.zip, List.zipWith_cons_cons, List.zipWith_nil_left]
        iapply BigSepL.bigSepL_singleton.mpr
        dsimp only [Prod.fst, Prod.snd]
        rw [show LLBC.toModelVal (rcSpec τ).model x = .prod (.nat rcid) (.nat cid) from hm_eq]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          llbcLoansAt, shrTokAt, List.filter, beq_self_eq_true, List.map, Bool.not_false]
        iapply (@rc_deref_absInterp hlc GF instGS' { mspecs := MSpecs γt }
          γt E ℓ_out F_out u_shr ℓ_pl F_in
          (.adtShr (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r)) $$ [Hreclaim]
        iapply bi_of_eq $$ Hreclaim
      · -- `P_rc_sync` is `Freed`: refute using `NonAtomicInvariant.inv` + `rcCloneTok γ_cl cid q_r`!
        icases H_freed with ⟨Hdead, _⟩
        have hdisj_na_sync : (↑(LLBC.Iris.unsyncN .@ rcid) : CoPset) ⊆
            E \ ↑(LLBC.Iris.libSyncN .@ rcid) := by
          intro x hx
          refine _root_.Iris.Std.LawfulSet.mem_diff.mpr
            ⟨CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub x hx, ?_⟩
          intro hbad
          exact LLBC.Iris.unsyncN_disj_libSyncN x
            ⟨nclose_subseteq _ _ _ hx, nclose_subseteq _ _ _ hbad⟩
        imod (_root_.Iris.NonAtomicInvariant.inv_acc hdisj_na_sync CoPset.subseteq_top) $$
            Hna_inv HnaPool with ⟨Hlat_na, _, _⟩
        imod Hlat_na with Hna_inner
        irevert Hna_inner; unfold P_rc_unsync
        iintro ⟨%clones, _, Hbi0_dead, Hcl_auth⟩
        irevert Htok_cid; unfold rcCloneTok; iintro Htok_cid
        icases _root_.Iris.ghost_map_lookup $$ Hcl_auth Htok_cid with %hlook_cid
        have hmem_cid : cid ∈ clones := (clonesToMap_get?_iff clones cid).mp hlook_cid
        have hnot_emp : clones.isEmpty = false := by
          cases clones with
          | nil => cases hmem_cid
          | cons _ _ => rfl
        irevert Hbi0_dead; rw [hnot_emp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro ⟨_, Halive0⟩
        iexfalso
        iapply rcAlive_dead_false $$ Halive0 Hdead

/-! #### 4. `rc_drop` Soundness -/

theorem rcDrop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (rcDropExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRcMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (rcDropExternOf τ name) := by
  intro instGS hrc_adt hm
  refine externFnBodySound_unary_plain (ef := rcDropExternOf τ name)
    (fLean := rcDropFnOf τ name) hfind_sem rfl rfl rfl rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd x vs_in v_arg_llbc hvs_in hv_arg_llbc hhvs_eq hshr_nil
    hplain_in calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS'
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasRcMagicSpecs hlc GF instGS' (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS) _ MSpecs :=
    hasRcMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  obtain ⟨b_cnt, b_cond, b_ncnt, rfl⟩ : ∃ b0 b1 b2, localBlocks' = [b0, b1, b2] := by
    rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;>
      simp_all [rcDropExternOf, ExternFun.ofFnLean, rcDropPLDeclOf]
  have hr_env : calleeEnv "r" = some b_r := by
    simpa [PL.lookupVarBlock, rcDropExternOf, ExternFun.ofFnLean, rcDropPLDeclOf] using henv "r"
  have hcnt_env : calleeEnv "cnt" = some b_cnt := by
    simpa [PL.lookupVarBlock, rcDropExternOf, ExternFun.ofFnLean, rcDropPLDeclOf] using henv "cnt"
  have hcond_env : calleeEnv "cond" = some b_cond := by
    simpa [PL.lookupVarBlock, rcDropExternOf, ExternFun.ofFnLean, rcDropPLDeclOf] using henv "cond"
  have hncnt_env : calleeEnv "ncnt" = some b_ncnt := by
    simpa [PL.lookupVarBlock, rcDropExternOf, ExternFun.ofFnLean, rcDropPLDeclOf] using henv "ncnt"
  have hret_env : calleeEnv "ret" = some retBlock := by
    simpa [PL.lookupVarBlock, rcDropExternOf, ExternFun.ofFnLean, rcDropPLDeclOf] using henv "ret"
  let rcid : Nat := x.1
  let cid : Nat := x.2
  dsimp only [toSymbolicTy] at hplain_in
  cases hplain_in with
  | @adt s_r mv_r aux_r vs_r hmv_r hlen_r =>
    have hm_eq : LLBC.toModelVal (rcSpec τ).model x = .prod (.nat rcid) (.nat cid) := rfl
    iintro #Hprog #Hall Hown_r Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc_blocks
    iclear Hprog Hall
    irevert Hown_r; rw [hm_eq]; iintro Hown_r
    have hunpack_r :
        LLBC.Iris.ownVal (GF := GF) γt
          (.adt (rcSpec τ) (.prod (.nat rcid) (.nat cid)) aux_r vs_r) vs_in ⊢
          ⌜vs_in = vs_r⌝ ∗ rcAdtOwn γt (.prod (.nat rcid) (.nat cid)) aux_r vs_r := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%h1, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact h1
      irevert Hadt
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
      dsimp only [rcSemAdtEntry]
      iintro Hadt; iexact Hadt
    icases hunpack_r $$ Hown_r with ⟨%hvs_eq, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold rcAdtOwn
    iintro ⟨%rcid', %cid', %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv_eq, %haux_eq, %hvs_r⟩, #Hreg, Htok_cid⟩
    injection hmv_eq with hrcid_eq hcid_eq
    injection hrcid_eq with hrcid_eq; injection hcid_eq with hcid_eq
    subst hrcid_eq hcid_eq hvs_r
    irevert Hret_sz Hret_sl Hloc_blocks
    dsimp only [rcDropExternOf, rcDropPLDeclOf, ExternFun.ofFnLean]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
      PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    rw [show List.replicate 1 PL.Cell.bot = [PL.Cell.bot] from rfl]
    iintro Hret_sz Hret_sl ⟨Hbc_sz, Hbc_sl, Hbd_sz, Hbd_sl, Hbn_sz, Hbn_sl, _⟩
    icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)).mp $$ Hbr_sl with Hbr_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cnt, 0⟩ (.own 1) .bot).mp $$ Hbc_sl with Hbc_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbd_sl with Hbd_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_ncnt, 0⟩ (.own 1) .bot).mp $$ Hbn_sl with Hbn_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    irevert Hwp
    erw [cast_eq]
    dsimp only [rcDropFnOf]
    have h_ret : Unit = EraseReturn (E := SpecE) (rcDropSigOf τ name).toSymbolicStub := by
      simp [EraseReturn, rcDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_rc_cast h_ret]
    dsimp only [rcDropCore, SpecE.call]
    iintro Hwp
    unfold LLBC.Iris.LWP
    iintro Hth
    unfold LLBC.Iris.LLBCThread
    icases Hth with ⟨%Ω, %hΩ_llbc, Hloc, Hcells, HnaPool⟩
    iapply _root_.Iris.fupd_wp
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) =
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
    imod (wpWith_rc_unpack hm'
        { domain := "rc", op := "drop", args := [.adt "Rc" (.prod (.nat rcid) (.nat cid))],
          extra := some (1, .bot τ), ret := .data .unit } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
            RcCtx γt τ rcid hv),
          Post := fun _ _ => iprop(True) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨_, #Hctx⟩, Hpost⟩
    irevert Hctx
    unfold RcCtx
    iintro ⟨%bi', %γ_cl', %γ_dr', %γ_dead', %u_shr, %hshr_plain, #Hreg', #Hna_inv, #Hsync_inv⟩
    icases rcReg_agree $$ Hreg Hreg' with %hinfo_eq
    rcases hinfo_eq with ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    imod Hpost $$ %() [] with HΨ
    · ipureintro; trivial
    erw [show ∀ P : IProp GF,
        (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) =
        (letI := (@PL.Iris.instIrisGS_PL hlc GF _).invGS; iprop(|={E}=> P)) from fun _ => rfl]
    imodintro
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hr_env, hcnt_env, hcond_env, hncnt_env, hret_env]
    dsimp only
    irevert Hbr_c Hbc_c Hbd_c Hbn_c Hret_c Hbr_sz Hbc_sz Hbd_sz Hbn_sz Hret_sz
    erw [show (@PL.Iris.pointsToCell hlc GF instBase.toPLGS ⟨b_r, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨b_r, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)) from rfl,
        show (@PL.Iris.pointsToCell hlc GF instBase.toPLGS ⟨b_cnt, 0⟩ (.own 1) .bot) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨b_cnt, 0⟩ (.own 1) .bot) from rfl,
        show (@PL.Iris.pointsToCell hlc GF instBase.toPLGS ⟨b_cond, 0⟩ (.own 1) .bot) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨b_cond, 0⟩ (.own 1) .bot) from rfl,
        show (@PL.Iris.pointsToCell hlc GF instBase.toPLGS ⟨b_ncnt, 0⟩ (.own 1) .bot) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨b_ncnt, 0⟩ (.own 1) .bot) from rfl,
        show (@PL.Iris.pointsToCell hlc GF instBase.toPLGS ⟨retBlock, 0⟩ (.own 1) .bot) =
        (@PL.Iris.pointsToCell hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨retBlock, 0⟩ (.own 1) .bot) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_r (.own 1) [PL.Cell.ptr ⟨bi, 0⟩].length) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS b_r (.own 1) [PL.Cell.ptr ⟨bi, 0⟩].length) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_cnt (.own 1) [PL.Cell.bot].length) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS b_cnt (.own 1) [PL.Cell.bot].length) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_cond (.own 1) [PL.Cell.bot].length) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS b_cond (.own 1) [PL.Cell.bot].length) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS b_ncnt (.own 1) [PL.Cell.bot].length) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS b_ncnt (.own 1) [PL.Cell.bot].length) from rfl,
        show (@PL.Iris.blockSize hlc GF instBase.toPLGS retBlock (.own 1) 1) =
        (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) 1) from rfl]
    iintro Hbr_c Hbc_c Hbd_c Hbn_c Hret_c Hbr_sz Hbc_sz Hbd_sz Hbn_sz Hret_sz
    rw [show PL.Iris.Expr.callWrap [b_r, b_cnt, b_cond, b_ncnt] retBlock 1 _ =
        (PL.Iris.EctxItem.callWrap [b_r, b_cnt, b_cond, b_ncnt] retBlock 1).fillItem _ from rfl]
    iapply (@PL.Iris.wp_bind_fillItem hlc GF instGS'.toLLBCBaseGS.toPLGS st E _
      (.callWrap [b_r, b_cnt, b_cond, b_ncnt] retBlock 1))
    iapply (@PL.Iris.wp_seq hlc GF instGS'.toLLBCBaseGS.toPLGS st E _)
    rw [show PL.Iris.Expr.store (.val (.val [.ptr ⟨b_cnt, 0⟩]))
        (.load (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) =
        (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_cnt, 0⟩]))).fillItem
          (.load (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) from rfl]
    iapply (@PL.Iris.wp_bind_fillItem hlc GF instGS'.toLLBCBaseGS.toPLGS st E _
      (.storeR (.val (.val [.ptr ⟨b_cnt, 0⟩]))))
    rw [show PL.Iris.Expr.load (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1 =
        (PL.Iris.EctxItem.load 1).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) from rfl]
    iapply (@PL.Iris.wp_bind_fillItem hlc GF instGS'.toLLBCBaseGS.toPLGS st E _ (.load 1))
    iapply (@PL.Iris.wp_load_cell hlc GF instGS'.toLLBCBaseGS.toPLGS st E _ ⟨b_r, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)) $$ Hbr_c
    iintro !> Hbr_c'
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply _root_.Iris.fupd_wp
    erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
      (@uPred_fupd_instance GF hlc _) from rfl]
    imod (_root_.Iris.NonAtomicInvariant.inv_acc
        (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
        CoPset.subseteq_top) $$ Hna_inv HnaPool with
      ⟨Hlat_na, HnaPool', Hclose_na⟩
    imod Hlat_na with Hna_inner
    irevert Hna_inner; unfold P_rc_unsync
    iintro ⟨%clones, %hnd_cl, Hbi0_dead, Hcl_auth⟩
    irevert Htok_cid; unfold rcCloneTok; iintro Htok_cid
    icases _root_.Iris.ghost_map_lookup $$ Hcl_auth Htok_cid with %hlook_cid
    have hmem_cid : cid ∈ clones := (clonesToMap_get?_iff clones cid).mp hlook_cid
    have hnot_emp : clones.isEmpty = false := by
      cases clones with
      | nil => cases hmem_cid
      | cons _ _ => rfl
    irevert Hbi0_dead; rw [hnot_emp]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨Hbi0, Halive0⟩
    ihave Hbi0_sl : (@PL.Iris.pointsToSlice hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨bi, 0⟩ (.own 1) [.lit (.int clones.length)]) $$ [Hbi0]
    · iapply (@PL.Iris.pointsToSlice_singleton hlc GF instGS'.toLLBCBaseGS.toPLGS ⟨bi, 0⟩ (.own 1) (.lit (.int clones.length))).mpr
      iapply bi_of_eq $$ Hbi0
    imodintro
    iapply (@PL.Iris.wp_begin_load hlc GF instGS'.toLLBCBaseGS.toPLGS st E
      _ ⟨bi, 0⟩ 1 (.own 1) [.lit (.int clones.length)] rfl (by nofun)) $$ Hbi0_sl
    iintro !> Hra0
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]
      simp [rcDropExternOf, ExternFun.ofFnLean, rcDropSigOf, LLBC.FunSig.toSymbolicStub,
        FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
    have hret_sz : i.fd.retTy.sizeof = 1 := by rw [hi_fd]; rfl
    by_cases h_len1 : clones.length = 1
    · -- Case `count = 1`: open `inv (libSyncN .@ rcid)` around atomic `endLoad` to strip `▷`!
      have hclones_eq : clones = [cid] := by
        cases clones with
        | nil => cases h_len1
        | cons c cs =>
          cases cs with
          | nil =>
            simp only [List.mem_singleton] at hmem_cid
            subst hmem_cid; rfl
          | cons _ _ => simp at h_len1
      subst hclones_eq
      have hsub_sync : (↑(LLBC.Iris.libSyncN .@ rcid) : CoPset) ⊆ E :=
        CoPset.subseteq_trans (libSyncN_rcid_sub_syncN rcid) hsub
      iapply (_root_.Iris.wp_atomic (E1 := E) (E2 := E \ ↑(LLBC.Iris.libSyncN .@ rcid)))
      erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF _).invGS) =
        (@uPred_fupd_instance GF hlc (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS)) from rfl]
      imod (_root_.Iris.inv_acc hsub_sync) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
      imodintro
      iapply (@PL.Iris.wp_end_load hlc GF instGS'.toLLBCBaseGS.toPLGS st (E \ ↑(LLBC.Iris.libSyncN .@ rcid))
        _ ⟨bi, 0⟩ 1 (.own 1) [.lit (.int ([cid].length : Int))] rfl (by nofun)) $$ Hra0
      iintro !> Hbi0_sl'
      erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS) =
        (@uPred_fupd_instance GF hlc _) from rfl]
      irevert Hclose_sync
      erw [show ∀ P : IProp GF,
          (letI := (@PL.Iris.instIrisGS_PL hlc GF instGS'.toLLBCBaseGS.toPLGS).invGS; iprop(|={E \ ↑(LLBC.Iris.libSyncN .@ rcid), E}=> P)) =
          (letI := (@PL.Iris.PLGS.invGS hlc GF _); iprop(|={E \ ↑(LLBC.Iris.libSyncN .@ rcid), E}=> P)) from fun _ => rfl]
      iintro Hclose_sync
      irevert HP_sync; unfold P_rc_sync
      iintro (H_alive | H_freed)
      · icases H_alive with ⟨%derefs, %q_rem, ⟨%hnd_dr, %hsum_dr⟩, Hbi_sz, Halive1, Hdr_auth,
            Hderef_toks, HI_shr⟩
        have hderefs_nil_bi :
            ([∗list] p ∈ derefs, rcCloneTok (GF := GF) γ_cl p.2.2.1 p.2.2.2) -∗
            (γ_cl ↪●MAP clonesToMap [cid]) -∗
            (γ_cl ↪◯MAP[cid] ()) -∗
            ⌜derefs = []⌝ := by
          cases derefs with
          | nil => iintro _ _ _; ipureintro; rfl
          | cons d rest =>
            iintro ⟨Htok_d, _⟩ Hcl_a Htok_c
            irevert Htok_d; unfold rcCloneTok; iintro Htok_d
            icases _root_.Iris.ghost_map_lookup $$ Hcl_a Htok_d with %hlook_d
            have hmem_d : d.2.2.1 ∈ [cid] := (clonesToMap_get?_iff [cid] d.2.2.1).mp hlook_d
            simp only [List.mem_singleton] at hmem_d
            irevert Htok_d; rw [hmem_d]; iintro Htok_d
            iexfalso
            icombine Htok_c Htok_d gives ⟨%hv, -⟩
            exact absurd (_root_.Iris.DFrac.valid_own_op hv)
              (by have := d.2.2.2.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)
        icases hderefs_nil_bi $$ Hderef_toks Hcl_auth Htok_cid with %hd_nil
        subst hd_nil
        subst hsum_dr
        imod (rcAlive_persist (GF := GF)) $$ Halive0 Halive1 with #Hdead
        imod (_root_.Iris.ghost_map_delete cid ()) $$ Hcl_auth Htok_cid with Hcl_auth'
        have hdel_emp : _root_.Iris.Std.PartialMap.delete (M := NatMapF) (clonesToMap [cid]) cid =
            clonesToMap [] := by
          rw [clonesToMap_delete_eq]
          simp
        irevert Hcl_auth'; rw [hdel_emp]; iintro Hcl_auth'
        irevert Hdr_auth; rw [show derefsToMap [] = (∅ : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)) from rfl]; iintro Hdr_auth
        imod Hclose_sync $$ [Hdr_auth] with -
        · inext
          iright
          iframe Hdead Hdr_auth
        irevert HI_shr; erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; iintro HI_shr
        imod ((LLBC.Iris.evalTySem lp.adtEnv τ).unshare hsub) $$ [HI_shr] with
          ⟨%v_own, %vs_T, ⟨%hrel, _, _, _⟩, Hbi1_sl, HI_own_T⟩
        · iapply bi_of_eq $$ HI_shr
        icases (_root_.Iris.BI.persistent_entails_left
            ((LLBC.Iris.evalTySem lp.adtEnv τ).own_wf γt v_own vs_T)) $$ HI_own_T with
          ⟨_, ⟨%hlen_T, _⟩⟩
        imod Hclose_na $$ [Hcl_auth' HnaPool'] with HnaPool''
        · iframe HnaPool'
          inext
          iexists []
          isplitl []; · ipureintro; exact List.nodup_nil
          isplitl []; · simp only [List.isEmpty, ↓reduceIte]; iexact Hdead
          · iexact Hcl_auth'
        icases (PL.Iris.pointsToSlice_singleton ⟨bi, 0⟩ (.own 1) (.lit (.int 1))).mp $$ Hbi0_sl' with Hbi0_c
        imodintro
        iapply PL.Iris.wp_store_cell $$ Hbc_c
        iintro !> Hbc_c
        iintro !>
        iapply _root_.Iris.twp.to_wp
        ihave Hret_sz_hold : iprop(True ∗ (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) 1)) $$ [Hret_sz]
        · isplitl []; · ipureintro; trivial
          · iexact Hret_sz
        pl_steps
        dsimp only [PL.Iris.evalBinOp]
        rw [show (if (([cid].length : Nat) : Int) = 1 then (1 : Int) else 0) = 1 from rfl]
        pl_steps
        ihave Hbi_full_sl : (⟨bi, 0⟩ ↦slice (.lit (.int 1) :: vs_T)) $$ [Hbi0_c Hbi1_sl]
        · rw [PL.Iris.pointsToSlice_cons,
            show ({ blockId := bi, offset := 0 } : PL.Addr).shift 1 = ⟨bi, 1⟩ from rfl]
          isplitl [Hbi0_c]; · iapply bi_of_eq $$ Hbi0_c
          · iapply bi_of_eq $$ Hbi1_sl
        have hplain_own_llbc : LLBC.OwnPlainValTyLLBC τ v_own hv_in :=
          (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel).mpr hshr_plain
        have hplain_own : OwnPlainValTy (toSymbolicTy τ) v_own hv_in :=
          OwnPlainValTy.to_llbc.mpr (by rwa [toLLBCTy_toSymbolicTy])
        have hlen_full : (PL.Cell.lit (.int 1) :: vs_T).length = 1 + τ.sizeof := by
          have hvsz : v_own.sizeof = τ.sizeof := by
            have hlen_p := hplain_own.sizeof_eq
            rwa [toSymbolicTy_sizeof_eq] at hlen_p
          simp only [List.length_cons]
          omega
        iapply (PL.Iris.twp_free hlen_full) $$ [Hbi_sz] [Hbi_full_sl]
        · iapply bi_of_eq $$ Hbi_sz
        · iapply bi_of_eq $$ Hbi_full_sl
        dsimp only
        pl_steps
        icases Hret_sz_hold with ⟨_, Hret_sz⟩
        iapply _root_.Iris.fupd_wp
        erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF _).invGS) =
          (@uPred_fupd_instance GF hlc (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS)) from rfl]
        imodintro
        pl_steps
        · iintro !>
          isplitl [Hloc Hcells HnaPool'']
          · iexists Ω; isplitl []; · ipureintro; exact hΩ_llbc
            iframe Hloc Hcells HnaPool''
          iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
            (.lit .unit) .unit
            hno_mut (by rw [hret_sz]; rfl) rfl rfl (by rw [hret_sz]; rfl)
            (by rw [hi_fd]; exact .plain rfl .unit) (by rw [hi_fd]; rfl)) $$ [] [HΨ]
          · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            ipureintro; exact ⟨rfl, trivial⟩
          · erw [show ∀ P : IProp GF,
                (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase.toPLGS).invGS; iprop(|={E}=> P)) =
                (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
            imodintro
            have hwrap := wrapReturnData_eq_of_noRegions_rc
              (rcDropSigOf τ name).toSymbolicStub rfl h_ret ()
            rw [show toDataVal (rcDropSigOf τ name).toSymbolicStub.retTy () = .lit .unit by rfl] at hwrap
            irevert HΨ; erw [hwrap]; iintro HΨ
            iexact HΨ
          · rw [hi_fd]
            dsimp only [rcDropExternOf, ExternFun.ofFnLean, rcDropSigOf, LLBC.FunSig.toSymbolicStub,
              FunDecl.regions, List.map, List.zip, List.zip_nil_left]
            iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      · icases H_freed with ⟨Hdead, _⟩
        iexfalso
        iapply rcAlive_dead_false $$ Halive0 Hdead
    · -- Case `count > 1`: finish `endLoad`, decrement `count`, delete `cid` from `clones`, close `NaInv`!
      have hlen_gt1 : 1 < clones.length := by
        cases clones with
        | nil => cases hmem_cid
        | cons c cs =>
          cases cs with
          | nil => simp at h_len1
          | cons _ _ => simp
      have hne_int : (clones.length : Int) ≠ 1 := by omega
      iapply (@PL.Iris.wp_end_load hlc GF instGS'.toLLBCBaseGS.toPLGS st E
        _ ⟨bi, 0⟩ 1 (.own 1) [.lit (.int clones.length)] rfl (by nofun)) $$ Hra0
      iintro !> Hbi0_sl'
      icases (PL.Iris.pointsToSlice_singleton ⟨bi, 0⟩ (.own 1) (.lit (.int clones.length))).mp $$ Hbi0_sl' with Hbi0_c
      iapply PL.Iris.wp_store_cell $$ Hbc_c
      iintro !> Hbc_c
      iintro !>
      iapply _root_.Iris.twp.to_wp
      ihave Hret_sz_hold : iprop(True ∗ (@PL.Iris.blockSize hlc GF instGS'.toLLBCBaseGS.toPLGS retBlock (.own 1) 1)) $$ [Hret_sz]
      · isplitl []; · ipureintro; trivial
        · iexact Hret_sz
      pl_steps
      dsimp only [PL.Iris.evalBinOp]
      simp only [hne_int, ↓reduceIte]
      pl_steps
      dsimp only [PL.Iris.evalBinOp]
      pl_steps
      icases Hret_sz_hold with ⟨_, Hret_sz⟩
      iapply _root_.Iris.fupd_wp
      erw [show (@uPred_fupd_instance GF hlc (@PL.Iris.instIrisGS_PL hlc GF _).invGS) =
        (@uPred_fupd_instance GF hlc (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS)) from rfl]
      imod (_root_.Iris.ghost_map_delete cid ()) $$ Hcl_auth Htok_cid with Hcl_auth'
      irevert Hcl_auth'; rw [clonesToMap_delete_eq]; iintro Hcl_auth'
      have hflt_len := length_filter_erase_nat clones hnd_cl hmem_cid
      have hflt_ne : (clones.filter (· != cid)).isEmpty = false := by
        cases h : (clones.filter (· != cid)) with
        | nil => rw [h, List.length_nil] at hflt_len; omega
        | cons _ _ => rfl
      have hcnt_sub : ((clones.length : Int) - 1) = ((clones.filter (· != cid)).length : Int) := by
        omega
      irevert Hbi0_c; rw [hcnt_sub]; iintro Hbi0_c
      imod Hclose_na $$ [Hbi0_c Halive0 Hcl_auth' HnaPool'] with HnaPool''
      · iframe HnaPool'
        inext
        iexists (clones.filter (· != cid))
        isplitl []; · ipureintro; exact nodup_filter_nat clones cid hnd_cl
        simp only [hflt_ne, Bool.false_eq_true, ↓reduceIte]
        iframe Hbi0_c Halive0 Hcl_auth'
      imodintro
      irevert Hbn_c; rw [← hcnt_sub]; iintro Hbn_c
      pl_steps
      · iintro !>
        isplitl [Hloc Hcells HnaPool'']
        · iexists Ω; isplitl []; · ipureintro; exact hΩ_llbc
          iframe Hloc Hcells HnaPool''
        iapply (@extern_post_plain hlc GF instGS' SpecE { mspecs := MSpecs γt } γt E lp.toSymbolicProg i _
          (.lit .unit) .unit
          hno_mut (by rw [hret_sz]; rfl) rfl rfl (by rw [hret_sz]; rfl)
          (by rw [hi_fd]; exact .plain rfl .unit) (by rw [hi_fd]; rfl)) $$ [] [HΨ]
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          ipureintro; exact ⟨rfl, trivial⟩
        · erw [show ∀ P : IProp GF,
              (letI := (@PL.Iris.instIrisGS_PL hlc GF instBase.toPLGS).invGS; iprop(|={E}=> P)) =
              (letI := (@PL.Iris.PLGS.invGS hlc GF instBase.toPLGS); iprop(|={E}=> P)) from fun _ => rfl]
          imodintro
          have hwrap := wrapReturnData_eq_of_noRegions_rc
            (rcDropSigOf τ name).toSymbolicStub rfl h_ret ()
          rw [show toDataVal (rcDropSigOf τ name).toSymbolicStub.retTy () = .lit .unit by rfl] at hwrap
          irevert HΨ; erw [hwrap]; iintro HΨ
          iexact HΨ
        · rw [hi_fd]
          dsimp only [rcDropExternOf, ExternFun.ofFnLean, rcDropSigOf, LLBC.FunSig.toSymbolicStub,
            FunDecl.regions, List.map, List.zip, List.zip_nil_left]
          iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

end RcSoundness

/-! ## Section 5: Composed `Rc<Cell<Int>>` End-to-End Verified Adequacy (`rc_cell_adequate == 42`) -/

namespace RcCellDemo

abbrev cellNewIntExtern : ExternFun SpecE := cellNewExternOf .int "cell_new"
abbrev cellGetIntExtern : ExternFun SpecE := cellGetExternOf .int rfl "cell_get"
abbrev cellSetIntExtern : ExternFun SpecE := cellSetExternOf .int rfl "cell_set"
abbrev rcNewCellExtern : ExternFun SpecE := rcNewExternOf (.adt (cellSpec .int)) "rc_new"
abbrev rcCloneCellExtern : ExternFun SpecE := rcCloneExternOf (.adt (cellSpec .int)) "rc_clone"
abbrev rcDerefCellExtern : ExternFun SpecE :=
  rcDerefExternOf (.adt (cellSpec .int)) rfl "rc_deref"
abbrev rcDropCellExtern : ExternFun SpecE := rcDropExternOf (.adt (cellSpec .int)) "rc_drop"

def externFuns : List (ExternFun SpecE) :=
  [cellNewIntExtern, cellGetIntExtern, cellSetIntExtern,
   rcNewCellExtern, rcCloneCellExtern, rcDerefCellExtern, rcDropCellExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("cell_new", cellNewIntExtern.fSem),
     ("cell_get", cellGetIntExtern.fSem),
     ("cell_set", cellSetIntExtern.fSem),
     ("rc_new", rcNewCellExtern.fSem),
     ("rc_clone", rcCloneCellExtern.fSem),
     ("rc_deref", rcDerefCellExtern.fSem),
     ("rc_drop", rcDropCellExtern.fSem)]
    fun _ => none

/-!
#### Safe `LLBC` Client (`mainRcCellDecl`)

```rust
fn main_rc_cell() -> int {
    let c0 : Cell<int> = cell_new(10);
    let r1 : Rc<Cell<int>> = rc_new(move c0);
    let r1_sh : &'0 Rc<Cell<int>> = &r1;
    let r2 : Rc<Cell<int>> = rc_clone(move r1_sh);
    let r2_sh : &'1 Rc<Cell<int>> = &r2;
    let p2 : &'1 Cell<int> = rc_deref(move r2_sh);
    cell_set(move p2, 42);
    let r1_sh2 : &'2 Rc<Cell<int>> = &r1;
    let p1 : &'2 Cell<int> = rc_deref(move r1_sh2);
    let res : int = cell_get(move p1);
    rc_drop(move r2);
    rc_drop(move r1);
    res
}
```
-/

private def cellIntTy : LLBC.Ty := .adt (cellSpec .int)
private def rcCellIntTy : LLBC.Ty := .adt (rcSpec cellIntTy)

private def C0 : TypedVar := Var.of "c0" cellIntTy
private def R1 : TypedVar := Var.of "r1" rcCellIntTy
private def R1_SH : TypedVar := Var.of "r1_sh" (.ref 0 rcCellIntTy)
private def R2 : TypedVar := Var.of "r2" rcCellIntTy
private def R2_SH : TypedVar := Var.of "r2_sh" (.ref 1 rcCellIntTy)
private def P2 : TypedVar := Var.of "p2" (.ref 1 cellIntTy)
private def R1_SH2 : TypedVar := Var.of "r1_sh2" (.ref 2 rcCellIntTy)
private def P1 : TypedVar := Var.of "p1" (.ref 2 cellIntTy)
private def U1 : TypedVar := Var.of "_u1" .unit
private def U2 : TypedVar := Var.of "_u2" .unit
private def U3 : TypedVar := Var.of "_u3" .unit
private def RET_V : TypedVar := Var.of "ret" .int

def mainRcCellDecl : LLBC.FunDecl :=
  { name := "main_rc_cell"
    regions := [0, 1, 2]
    params := []
    locals := [C0.decl, R1.decl, R1_SH.decl, R2.decl, R2_SH.decl, P2.decl,
      R1_SH2.decl, P1.decl, U1.decl, U2.decl, U3.decl]
    retVar := RET_V
    retTy := .int
    body := seq [
      call C0 "cell_new" [i 10],
      call R1 "rc_new" [C0.moved],
      R1_SH.assign_to (R1.borrowed Shr),
      call R2 "rc_clone" [R1_SH.moved],
      R2_SH.assign_to (R2.borrowed Shr),
      call P2 "rc_deref" [R2_SH.moved],
      call U1 "cell_set" [P2.moved, i 42],
      R1_SH2.assign_to (R1.borrowed Shr),
      call P1 "rc_deref" [R1_SH2.moved],
      call RET_V "cell_get" [P1.moved],
      call U2 "rc_drop" [R2.moved],
      call U3 "rc_drop" [R1.moved],
      ret
    ] }

def safeFuns : List LLBC.FunDecl := [mainRcCellDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainRcCellDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  adtEnv := rcCellAdtEnvOrEmpty
  safeFnEnv := LLBCSharp.buildFnEnv
    [("main_rc_cell", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRcCellDecl) main_rc_cell)]
    fun _ => none
  adtEnv_wf := rcCellAdtEnvOrEmpty_wf

theorem mainRcCell_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainRcCellDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRcCellDecl) main_rc_cell) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) main_rc_cell_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainRcCellDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainRcCellDecl).body.calledFuns,
      x = "cell_new" ∨ x = "rc_new" ∨ x = "rc_clone" ∨ x = "rc_deref" ∨
        x = "cell_set" ∨ x = "cell_get" ∨ x = "rc_drop" := by decide
  rcases hall fn hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl
  exact ⟨_, rfl, mainRcCell_borrowChecksSem⟩

theorem wp_main_rc_cell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (rcCellMagicSpecs γt) ⊤ (main_rc_cell ()) (fun r => iprop(⌜r = 42⌝)) := by
  dsimp only [main_rc_cell, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  -- Step 1: `cell_new 10`
  itree_steps
  wp_bind
  have h1 := fun Φ => wpWith_cell_new (GF := GF) (cellMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int (10 : Int) Φ (DataValHasTy.litInt 10)
  dsimp only [cellNewCore, SpecE.call, toSymbolicTy, toDataVal] at h1
  iapply (h1 _)
  iintro %cid_c Hcell10
  imodintro
  -- Step 2: `rc_new`
  itree_steps
  wp_bind
  have hval_c : DataValHasTy (toDataVal (toSymbolicTy cellIntTy) cid_c)
      (eraseTyData (toSymbolicTy cellIntTy)) := by
    exact .adt rfl (by constructor)
  have h2 := fun Φ => wpWith_rc_new (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    cellIntTy cid_c Φ hval_c
  dsimp only [rcNewCore, SpecE.call, toSymbolicTy, toDataVal, cellIntTy] at h2
  iapply (h2 _)
  iintro %p1 #Hctx_r
  imodintro
  -- Step 3: `rc_clone`
  itree_steps
  wp_bind
  have h3 := fun Φ => wpWith_rc_clone (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    cellIntTy p1 (toDataVal (toSymbolicTy cellIntTy) cid_c) hval_c Φ
  dsimp only [rcCloneCore, SpecE.call, toSymbolicTy, toDataVal, cellIntTy] at h3
  iapply (h3 _) $$ Hctx_r
  iintro %p2 %hp2 #Hctx_r2
  imodintro
  -- Step 4: `rc_deref`
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "rc", op := "deref",
      args := [.adt "Rc" (.prod (.nat p2.1) (.nat p2.2))],
      extra := some (1, .bot (.adt (cellSpec .int))),
      ret := .data (.adt (cellSpec .int).name (cellSpec .int).model) })]
  have h4 := fun Φ => wpWith_rc_deref (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    cellIntTy p2 (toDataVal (toSymbolicTy cellIntTy) cid_c) hval_c Φ
  dsimp only [rcDerefCore, SpecE.call, toSymbolicTy, toDataVal, dataToEraseTy, eraseDataTy, eraseTyData,
    cellIntTy] at h4
  irevert Hctx_r2; rw [← hp2]; iintro #Hctx_r2'
  iapply (h4 _) $$ Hctx_r2'
  iintro %cid_2 %hcid2_eq
  imodintro
  have hcid2 : cid_2 = cid_c := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData, toSymbolicTy, toDataVal,
      cellIntTy, cellSpec] at hcid2_eq
    cases hcid2_eq; rfl
  subst hcid2
  -- Step 5: `cell_set 42`
  itree_steps
  wp_bind
  have h5 := wpWith_cell_set (GF := GF) (cellMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_2 (.lit (.int 10)) (42 : Int) (DataValHasTy.litInt 42)
  dsimp only [cellSetCore, SpecE.call, toSymbolicTy, toDataVal] at h5
  iapply h5 $$ Hcell10
  iintro Hcell42
  imodintro
  -- Step 6: `rc_deref`
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "rc", op := "deref",
      args := [.adt "Rc" (.prod (.nat p2.1) (.nat p1.2))],
      extra := some (1, .bot (.adt (cellSpec .int))),
      ret := .data (.adt (cellSpec .int).name (cellSpec .int).model) })]
  have h6 := fun Φ => wpWith_rc_deref (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    cellIntTy (p2.1, p1.2) (toDataVal (toSymbolicTy cellIntTy) cid_2) hval_c Φ
  dsimp only [rcDerefCore, SpecE.call, toSymbolicTy, toDataVal, dataToEraseTy, eraseDataTy, eraseTyData,
    cellIntTy] at h6
  iapply (h6 _) $$ Hctx_r
  iintro %cid_1 %hcid1_eq
  imodintro
  have hcid1 : cid_1 = cid_2 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData, toSymbolicTy, toDataVal,
      cellIntTy, cellSpec] at hcid1_eq
    cases hcid1_eq; rfl
  subst hcid1
  -- Step 7: `cell_get`
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "cell", op := "get", args := [.adt "Cell" (.nat cid_1)],
      extra := some (1, .bot .int), ret := .data .int })]
  have h7 := fun Φ => wpWith_cell_get (GF := GF) (cellMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int cid_1 (.lit (.int 42)) (DataValHasTy.litInt 42) Φ
  dsimp only [cellGetCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h7
  iapply (h7 _) $$ Hcell42
  iintro %res %hres_eq _
  imodintro
  have hres : res = 42 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData] at hres_eq
    cases hres_eq; rfl
  subst hres
  -- Step 8: `rc_drop` (clone 2)
  itree_steps
  wp_bind
  have h8 := wpWith_rc_drop (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    cellIntTy p2 (toDataVal (toSymbolicTy cellIntTy) cid_1) hval_c
  dsimp only [rcDropCore, SpecE.call, toSymbolicTy, toDataVal, cellIntTy] at h8
  iapply h8 $$ Hctx_r2'
  imodintro
  -- Step 9: `rc_drop` (clone 1)
  itree_steps
  wp_bind
  have h9 := wpWith_rc_drop (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    cellIntTy (p2.1, p1.2) (toDataVal (toSymbolicTy cellIntTy) cid_1) hval_c
  dsimp only [rcDropCore, SpecE.call, toSymbolicTy, toDataVal, cellIntTy] at h9
  iapply h9 $$ Hctx_r
  imodintro
  itree_steps

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  intro ef hef
  simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cellNew_wellFormed .int
  · exact cellGet_wellFormed .int rfl
  · exact cellSet_wellFormed .int rfl
  · exact rcNew_wellFormed cellIntTy
  · exact rcClone_wellFormed cellIntTy
  · exact rcDeref_wellFormed cellIntTy rfl
  · exact rcDrop_wellFormed cellIntTy

private theorem linkedProg_extern_sound {hlc : HasLC} [LLBC.Iris.LLBCBaseGS hlc RcCellS] :
    let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
    let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
    let _ : LLBC.Iris.LLBCGS hlc RcCellS := LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound .NotStuck (rcCellMagicSpecs (hlc := hlc) (GF := RcCellS)) linkedProg ef := by
  intro _ _ _ ef hef
  have hcell_adt : HasCellAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasCellAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  have hrc_adt : HasRcAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasRcAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  have hef' : ef ∈ RcCellDemo.externFuns := hef
  simp only [RcCellDemo.externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef'
  rcases hef' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cellNew_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellGet_externFnBodySound .int rfl rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellSet_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact rcNew_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcClone_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDeref_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDrop_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell

theorem rc_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rc_cell" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := RcCellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem (.int 42) (sig := mainRcCellDecl.sig)
    rfl rfl rfl
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRcCellDecl) main_rc_cell) rfl ?_
  intro instBase γt
  letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := RcCellS)
  letI : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
  letI : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
  letI : LLBC.Iris.LLBCGS .hasLC RcCellS :=
    LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
  imodintro
  iexists (rcCellMagicSpecs (hlc := .hasLC) (GF := RcCellS))
  isplitl []
  · ipureintro; exact linkedProg_extern_sound
  · have hsem : wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRcCellDecl) main_rc_cell [] =
        ITree.bind (main_rc_cell ()) (fun r => .ret (.lit (.int r), [])) := by
      simp [wrapFnToSem, LLBCSharp.toSymbolicFunDecl, mainRcCellDecl, List.map,
        ofDataTuple, wrapReturnData, toSymbolicTy, toDataVal, EraseReturn,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
      congr 1
    rw [hsem]
    iapply ITree.Iris.wp_bind
    iapply (ITree.Iris.wp_wand (Φ₁ := fun x => iprop(⌜x = (42 : Int)⌝)))
    · iintro %r %hr; subst hr
      rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
    · iapply (wp_main_rc_cell γt)

end RcCellDemo

/-! ## Section 6: Composed `Cell<Rc<Int>>` End-to-End Verified Adequacy (`cell_rc_adequate == 106`) -/

namespace CellRcDemo

abbrev rcNewIntExtern : ExternFun SpecE := rcNewExternOf .int "rc_new"
abbrev rcDerefIntExtern : ExternFun SpecE := rcDerefExternOf .int rfl "rc_deref"
abbrev rcDropIntExtern : ExternFun SpecE := rcDropExternOf .int "rc_drop"
abbrev cellNewRcExtern : ExternFun SpecE := cellNewExternOf (.adt (rcSpec .int)) "cell_new"
abbrev cellIntoInnerRcExtern : ExternFun SpecE :=
  cellIntoInnerExternOf (.adt (rcSpec .int)) "cell_into_inner"
abbrev cellReplaceRcExtern : ExternFun SpecE :=
  cellReplaceExternOf (.adt (rcSpec .int)) rfl "cell_replace"

def externFuns : List (ExternFun SpecE) :=
  [rcNewIntExtern, rcDerefIntExtern, rcDropIntExtern,
   cellNewRcExtern, cellIntoInnerRcExtern, cellReplaceRcExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("rc_new", rcNewIntExtern.fSem),
     ("rc_deref", rcDerefIntExtern.fSem),
     ("rc_drop", rcDropIntExtern.fSem),
     ("cell_new", cellNewRcExtern.fSem),
     ("cell_into_inner", cellIntoInnerRcExtern.fSem),
     ("cell_replace", cellReplaceRcExtern.fSem)]
    fun _ => none

/-!
#### Safe `LLBC` Client (`mainCellRcDecl`)

```rust
fn main_cell_rc() -> int {
    let r1 : Rc<int> = rc_new(7);
    let c : Cell<Rc<int>> = cell_new(move r1);
    let r2 : Rc<int> = rc_new(99);
    let c_sh : &'0 Cell<Rc<int>> = &c;
    let old : Rc<int> = cell_replace(move c_sh, move r2);
    let old_sh : &'1 Rc<int> = &old;
    let p1 : &'1 int = rc_deref(move old_sh);
    let a : int = *p1;
    rc_drop(move old);
    let r : Rc<int> = cell_into_inner(move c);
    let r_sh : &'2 Rc<int> = &r;
    let p2 : &'2 int = rc_deref(move r_sh);
    let b : int = *p2;
    rc_drop(move r);
    a + b
}
```
-/

private def rcIntTy : LLBC.Ty := .adt (rcSpec .int)
private def cellRcIntTy : LLBC.Ty := .adt (cellSpec rcIntTy)

private def R1 : TypedVar := Var.of "r1" rcIntTy
private def C : TypedVar := Var.of "c" cellRcIntTy
private def R2 : TypedVar := Var.of "r2" rcIntTy
private def C_SH : TypedVar := Var.of "c_sh" (.ref 0 cellRcIntTy)
private def OLD : TypedVar := Var.of "old" rcIntTy
private def OLD_SH : TypedVar := Var.of "old_sh" (.ref 1 rcIntTy)
private def P1 : TypedVar := Var.of "p1" (.ref 1 .int)
private def A : TypedVar := Var.of "a" .int
private def U1 : TypedVar := Var.of "_u1" .unit
private def R : TypedVar := Var.of "r" rcIntTy
private def R_SH : TypedVar := Var.of "r_sh" (.ref 2 rcIntTy)
private def P2 : TypedVar := Var.of "p2" (.ref 2 .int)
private def B : TypedVar := Var.of "b" .int
private def U2 : TypedVar := Var.of "_u2" .unit
private def RET_V : TypedVar := Var.of "ret" .int

def mainCellRcDecl : LLBC.FunDecl :=
  { name := "main_cell_rc"
    regions := [0, 1, 2]
    params := []
    locals := [R1.decl, C.decl, R2.decl, C_SH.decl, OLD.decl, OLD_SH.decl, P1.decl, A.decl,
      U1.decl, R.decl, R_SH.decl, P2.decl, B.decl, U2.decl]
    retVar := RET_V
    retTy := .int
    body := seq [
      call R1 "rc_new" [i 7],
      call C "cell_new" [R1.moved],
      call R2 "rc_new" [i 99],
      C_SH.assign_to (C.borrowed Shr),
      call OLD "cell_replace" [C_SH.moved, R2.moved],
      OLD_SH.assign_to (OLD.borrowed Shr),
      call P1 "rc_deref" [OLD_SH.moved],
      A.assign_to P1.deref.copied,
      call U1 "rc_drop" [OLD.moved],
      call R "cell_into_inner" [C.moved],
      R_SH.assign_to (R.borrowed Shr),
      call P2 "rc_deref" [R_SH.moved],
      B.assign_to P2.deref.copied,
      call U2 "rc_drop" [R.moved],
      RET_V.assign_to (A.copied.add B.copied),
      ret
    ] }

def safeFuns : List LLBC.FunDecl := [mainCellRcDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainCellRcDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  adtEnv := rcCellAdtEnvOrEmpty
  safeFnEnv := LLBCSharp.buildFnEnv
    [("main_cell_rc", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCellRcDecl) main_cell_rc)]
    fun _ => none
  adtEnv_wf := rcCellAdtEnvOrEmpty_wf

theorem mainCellRc_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainCellRcDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCellRcDecl) main_cell_rc) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) main_cell_rc_borrow_checks
  have hmem' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainCellRcDecl).body.calledFuns := hmem
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainCellRcDecl).body.calledFuns,
      x = "rc_new" ∨ x = "cell_new" ∨ x = "cell_replace" ∨ x = "rc_deref" ∨
        x = "rc_drop" ∨ x = "cell_into_inner" := by decide
  rcases hall fn hmem' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl
  exact ⟨_, rfl, mainCellRc_borrowChecksSem⟩

theorem wp_main_cell_rc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (rcCellMagicSpecs γt) ⊤ (main_cell_rc ()) (fun r => iprop(⌜r = 106⌝)) := by
  dsimp only [main_cell_rc, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  itree_steps
  wp_bind
  have h1 := fun Φ => wpWith_rc_new (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int (7 : Int) Φ (DataValHasTy.litInt 7)
  dsimp only [rcNewCore, SpecE.call, toSymbolicTy, toDataVal] at h1
  iapply (h1 _)
  iintro %p1 #Hctx1
  imodintro
  itree_steps
  wp_bind
  have hval_p1 : DataValHasTy (toDataVal (toSymbolicTy rcIntTy) p1)
      (eraseTyData (toSymbolicTy rcIntTy)) := by
    exact .adt rfl (by constructor <;> constructor)
  have h2 := fun Φ => wpWith_cell_new (GF := GF) (cellMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    rcIntTy p1 Φ hval_p1
  dsimp only [cellNewCore, SpecE.call, toSymbolicTy, toDataVal, rcIntTy] at h2
  iapply (h2 _)
  iintro %cid_c Hcell1
  imodintro
  itree_steps
  wp_bind
  have h3 := fun Φ => wpWith_rc_new (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int (99 : Int) Φ (DataValHasTy.litInt 99)
  dsimp only [rcNewCore, SpecE.call, toSymbolicTy, toDataVal] at h3
  iapply (h3 _)
  iintro %p2 #Hctx2
  imodintro
  itree_steps
  wp_bind
  have hval_p2 : DataValHasTy (toDataVal (toSymbolicTy rcIntTy) p2)
      (eraseTyData (toSymbolicTy rcIntTy)) := by
    exact .adt rfl (by constructor <;> constructor)
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "cell", op := "replace",
      args := [.adt "Cell" (.nat cid_c),
        .adt (rcSpec .int).name (LLBC.toModelVal (rcSpec .int).model p2)],
      extra := some (1, .bot (.adt (rcSpec .int))),
      ret := .data (.adt (rcSpec .int).name (rcSpec .int).model) })]
  have h4 := fun Φ => wpWith_cell_replace (GF := GF) (cellMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    rcIntTy cid_c (toDataVal (toSymbolicTy rcIntTy) p1) p2 hval_p1 hval_p2 Φ
  dsimp only [cellReplaceCore, SpecE.call, toSymbolicTy, toDataVal, dataToEraseTy, eraseDataTy,
    eraseTyData, rcIntTy] at h4
  iapply (h4 _) $$ Hcell1
  iintro %p_old %hp_old Hcell2
  imodintro
  have hold_eq : p_old = p1 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData, toSymbolicTy, toDataVal, rcIntTy, rcSpec,
      LLBC.toModelVal] at hp_old
    injection hp_old with _ hp_mv
    injection hp_mv with h1' h2'
    injection h1' with h1''; injection h2' with h2''
    exact Prod.ext h1'' h2''
  subst hold_eq
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "rc", op := "deref",
      args := [.adt "Rc" (.prod (.nat p_old.1) (.nat p_old.2))],
      extra := some (1, .bot .int), ret := .data .int })]
  have h5 := fun Φ => wpWith_rc_deref (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int p_old (.lit (.int 7)) (DataValHasTy.litInt 7) Φ
  dsimp only [rcDerefCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h5
  iapply (h5 _) $$ Hctx1
  iintro %a_val %ha_eq
  imodintro
  have ha : a_val = 7 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData] at ha_eq
    cases ha_eq; rfl
  subst ha
  itree_steps
  wp_bind
  have h6 := wpWith_rc_drop (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int p_old (.lit (.int 7)) (DataValHasTy.litInt 7)
  dsimp only [rcDropCore, SpecE.call, toSymbolicTy] at h6
  iapply h6 $$ Hctx1
  imodintro
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "cell", op := "into_inner",
      args := [.adt "Cell" (.nat cid_c)],
      extra := some (1, .bot (.adt (rcSpec .int))),
      ret := .data (.adt (rcSpec .int).name (rcSpec .int).model) })]
  have h7 := fun Φ => wpWith_cell_into_inner (GF := GF) (cellMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    rcIntTy cid_c (toDataVal (toSymbolicTy rcIntTy) p2) hval_p2 Φ
  dsimp only [cellIntoInnerCore, SpecE.call, toSymbolicTy, toDataVal, dataToEraseTy, eraseDataTy,
    eraseTyData, rcIntTy] at h7
  iapply (h7 _) $$ Hcell2
  iintro %p_r %hpr_eq
  imodintro
  have hr_eq : p_r = p2 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData, toSymbolicTy, toDataVal, rcIntTy, rcSpec,
      LLBC.toModelVal] at hpr_eq
    injection hpr_eq with _ hp_mv
    injection hp_mv with h1' h2'
    injection h1' with h1''; injection h2' with h2''
    exact Prod.ext h1'' h2''
  subst hr_eq
  itree_steps
  wp_bind
  rw [← LeanDev.ITree.bind_ret_right (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
    { domain := "rc", op := "deref",
      args := [.adt "Rc" (.prod (.nat p_r.1) (.nat p_r.2))],
      extra := some (1, .bot .int), ret := .data .int })]
  have h8 := fun Φ => wpWith_rc_deref (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int p_r (.lit (.int 99)) (DataValHasTy.litInt 99) Φ
  dsimp only [rcDerefCore, SpecE.call, toSymbolicTy, dataToEraseTy, eraseDataTy, eraseTyData] at h8
  iapply (h8 _) $$ Hctx2
  iintro %b_val %hb_eq
  imodintro
  have hb : b_val = 99 := by
    dsimp only [toDataValD, eraseTyData, eraseTyToData] at hb_eq
    cases hb_eq; rfl
  subst hb
  itree_steps
  wp_bind
  have h9 := wpWith_rc_drop (GF := GF) (rcMagicSpecsIn_rcCell γt) (M := ⊤) (Φ_panic := iprop(False))
    .int p_r (.lit (.int 99)) (DataValHasTy.litInt 99)
  dsimp only [rcDropCore, SpecE.call, toSymbolicTy] at h9
  iapply h9 $$ Hctx2
  imodintro
  itree_steps

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  intro ef hef
  simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rcNew_wellFormed .int
  · exact rcDeref_wellFormed .int rfl
  · exact rcDrop_wellFormed .int
  · exact cellNew_wellFormed rcIntTy
  · exact cellIntoInner_wellFormed rcIntTy
  · exact cellReplace_wellFormed rcIntTy rfl

private theorem linkedProg_extern_sound {hlc : HasLC} [LLBC.Iris.LLBCBaseGS hlc RcCellS] :
    let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
    let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
    let _ : LLBC.Iris.LLBCGS hlc RcCellS := LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
    ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound .NotStuck (rcCellMagicSpecs (hlc := hlc) (GF := RcCellS)) linkedProg ef := by
  intro _ _ _ ef hef
  have hcell_adt : HasCellAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasCellAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  have hrc_adt : HasRcAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasRcAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  have hef' : ef ∈ CellRcDemo.externFuns := hef
  simp only [CellRcDemo.externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef'
  rcases hef' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rcNew_externFnBodySound .int rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDeref_externFnBodySound .int rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDrop_externFnBodySound .int rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact cellNew_externFnBodySound rcIntTy rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellIntoInner_externFnBodySound rcIntTy rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellReplace_externFnBodySound rcIntTy rfl rfl hcell_adt hasCellMagicSpecs_rcCell

theorem cell_rc_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cell_rc" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 106)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := RcCellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem (.int 106) (sig := mainCellRcDecl.sig)
    rfl rfl rfl
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCellRcDecl) main_cell_rc) rfl ?_
  intro instBase γt
  letI := PL.Iris.PLGS.invGS (hlc := .hasLC) (GF := RcCellS)
  letI : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
  letI : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
  letI : LLBC.Iris.LLBCGS .hasLC RcCellS :=
    LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
  imodintro
  iexists (rcCellMagicSpecs (hlc := .hasLC) (GF := RcCellS))
  isplitl []
  · ipureintro; exact linkedProg_extern_sound
  · have hsem : wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCellRcDecl) main_cell_rc [] =
        ITree.bind (main_cell_rc ()) (fun r => .ret (.lit (.int r), [])) := by
      simp [wrapFnToSem, LLBCSharp.toSymbolicFunDecl, mainCellRcDecl, List.map,
        ofDataTuple, wrapReturnData, toSymbolicTy, toDataVal, EraseReturn,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
      congr 1
    rw [hsem]
    iapply ITree.Iris.wp_bind
    iapply (ITree.Iris.wp_wand (Φ₁ := fun x => iprop(⌜x = (106 : Int)⌝)))
    · iintro %r %hr; subst hr
      rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
    · iapply (wp_main_cell_rc γt)

end CellRcDemo

/-! ## Section 7: Top-Level Exports & IO Demo -/

theorem rc_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rc_cell" [])
      (initPLProgRtState RcCellDemo.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) :=
  RcCellDemo.rc_cell_adequate

theorem cell_rc_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cell_rc" [])
      (initPLProgRtState CellRcDemo.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 106)]) :=
  CellRcDemo.cell_rc_adequate

def example_unsafe_rc : IO Unit := do
  IO.println "=== unsafe_rc (`Rc<T>`, `Rc<Cell<Int>> == 42`, `Cell<Rc<Int>> == 106`) ==="
  IO.println s!"Rc<Cell<Int>> Linked PL:\n{PL.Prog.toStr (PL.compileProg RcCellDemo.safeFuns ++ RcCellDemo.externFuns.map (·.plDecl))}\n"
  IO.println s!"Cell<Rc<Int>> Linked PL:\n{PL.Prog.toStr (PL.compileProg CellRcDemo.safeFuns ++ CellRcDemo.externFuns.map (·.plDecl))}\n"

end LeanDev.LLBC.UnsafeRc
