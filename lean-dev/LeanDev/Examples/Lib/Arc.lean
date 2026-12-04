import LeanDev.UnsafeAutomation
import Iris.Algebra.Lib.DFracAgree

/-!
# Reusable Parametric `Arc<T>` Library (`LeanDev/Examples/Lib/Arc.lean`)

Provides a composable, parametric (`τ : LLBC.Ty`) cross-thread reference-counted smart pointer
`Arc<T>` on top of `LLBC.Iris`, `PL.Iris` 1-step atomics (`atomicLoad`, `cas`), and `SpecE`:

1. **Composable Ghost State (`ArcGpreS`, `ArcS`)**:
   - `ArcRegF`: persistent `Agree` registry `(γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_inner)`.
   - `ArcCloneMapF`: `GhostMap Nat Unit` tracking live `Arc` handles `cid`.
   - `ArcDerefMapF`: `GhostMap Nat (Qp × Nat × Qp)` tracking active `arc_deref` shared borrows.
   - `ArcDeadF`: `DFracAgree Bool` tracking liveness (`arcAlive` / `arcDead`).
2. **Open `SemAdtEntry` (`arcSpec`, `arcSemAdtEntry`, `HasArcAdtEnv`)**:
   - `arcSpec τ`: `sizeof = 1`, `model = .prod .nat .nat`, `isFreeze = false`,
     `isSend = τ.isSend && τ.isSync`, `isSync = τ.isSend && τ.isSync`.
   - 100% `Timeless` `arcAdtOwn` / `arcAdtShr` with 0-step `share`/`unshare` and pure guard
     `(τ.isSend = true ∧ τ.isSync = true) ∨ γt = γt_orig` (pinning non-`Send+Sync` `Arc<T>` to
     `γt_orig` while allowing `Send+Sync` `Arc<T>` to move/share freely across threads).
3. **Single Cross-Thread Spine Invariant (`P_arc_sync`, `ArcCtx`)**:
   - Block layout at `bi` of size `1 + τ.sizeof`: `⟨bi, 0⟩` atomic strong refcount,
     `⟨bi, 1⟩ .. ⟨bi, τ.sizeof⟩` shared payload `I_T.shr γt_orig q_rem ⟨bi, 1⟩ u_shr`.
   - Single Iris invariant `inv (libSyncN .@ arcid) (P_arc_sync ...)` (no `NonAtomicInvariant`).
   - Persistent `γt`-free client token `ArcCtx τ arcid hv` (aliased `arcInner`).
4. **5 Parametric External Operations (`domain := "arc"`)**:
   - `arc_new (x : τ) -> Arc<τ>`
   - `arc_clone<'0> (r : &'0 Arc<τ>) -> Arc<τ>` (`emitBack := false`; atomic `atomicLoad` + `cas` spin loop)
   - `arc_deref<'0> (r : &'0 Arc<τ>) -> &'0 τ` (`emitBack := false`)
   - `arc_drop (a : Arc<τ>) -> ()` (atomic `atomicLoad` + `cas` spin loop; `unshare` + `free` at `1 → 0`)
   - `arc_try_unwrap (a : Arc<τ>) -> Sum<τ, Arc<τ>>` (single `cas(ptr, 1, 0)`; `unshare` + load + `free` on success, `Sum.inr a` on failure).
-/

namespace LeanDev.LLBC.ArcLib

open LeanDev
open LeanDev.UnsafeAutomation
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Composable Ghost State (`ArcGpreS`, `ArcS`) -/

section GhostState

abbrev NatMapF (V : Type) : Type := Std.ExtTreeMap Nat V compare

abbrev ArcRegF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.Iris.Agree
      (_root_.Iris.DiscreteO
        (LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal)))

abbrev ArcCloneMapF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.HeapView Nat (_root_.Iris.Agree (_root_.Iris.DiscreteO Unit)) NatMapF)

abbrev ArcDerefMapF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView Nat (_root_.Iris.Agree (_root_.Iris.DiscreteO (_root_.Iris.Qp × Nat × _root_.Iris.Qp))) NatMapF)

abbrev ArcDeadF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Bool))

/-- Composable functor presence class for `Arc<T>` ghost resources. -/
class ArcGpreS (GF : BundledGFunctors) where
  arcRegElem : _root_.Iris.ElemG GF ArcRegF
  arcCloneElem : _root_.Iris.GhostMapG GF Nat Unit NatMapF
  arcDerefElem : _root_.Iris.GhostMapG GF Nat (_root_.Iris.Qp × Nat × _root_.Iris.Qp) NatMapF
  arcDeadElem : _root_.Iris.ElemG GF ArcDeadF

attribute [reducible, instance] ArcGpreS.arcRegElem
attribute [reducible, instance] ArcGpreS.arcCloneElem
attribute [reducible, instance] ArcGpreS.arcDerefElem
attribute [reducible, instance] ArcGpreS.arcDeadElem

/-- Standalone `BundledGFunctors` extending `LLBC.Iris.LLBCS` (`0..12`) with `Arc` CMRAs (`13..16`). -/
def ArcS : BundledGFunctors :=
  extendLLBCS [⟨ArcRegF⟩, ⟨ArcCloneMapF⟩, ⟨ArcDerefMapF⟩, ⟨ArcDeadF⟩]

instance instLLBCBaseGpreS_ArcS : LLBC.Iris.LLBCBaseGpreS .hasLC ArcS :=
  instLLBCBaseGpreS_extendLLBCS _

instance instArcGpreS_ArcS : ArcGpreS ArcS where
  arcRegElem := ⟨13, rfl⟩
  arcCloneElem := ⟨⟨14, rfl⟩⟩
  arcDerefElem := ⟨⟨15, rfl⟩⟩
  arcDeadElem := ⟨16, rfl⟩

section GhostLemmas

variable {GF : BundledGFunctors} [A : ArcGpreS GF]

def arcReg (arcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    IProp GF :=
  _root_.Iris.iOwn (E := A.arcRegElem) arcid (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk info))

instance instTimelessArcReg (arcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (arcReg arcid info) := by
  unfold arcReg; infer_instance

instance instPersistentArcReg (arcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    BI.Persistent (PROP := IProp GF) (arcReg arcid info) := by
  unfold arcReg; infer_instance

theorem arcReg_alloc
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    ⊢@{IProp GF} |==> ∃ arcid : _root_.Iris.GName, arcReg arcid info :=
  _root_.Iris.iOwn_alloc (E := A.arcRegElem)
    (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk info))
    _root_.Iris.Agree.toAgree_valid

theorem arcReg_agree {arcid : _root_.Iris.GName}
    {i₁ i₂ : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal} :
    ⊢@{IProp GF} arcReg arcid i₁ -∗ arcReg arcid i₂ -∗ ⌜i₁ = i₂⌝ := by
  unfold arcReg
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := A.arcRegElem) (γ := arcid)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv))

def arcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) : IProp GF :=
  γ_cl ↪◯MAP[cid]{.own q} ()

instance instTimelessArcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (arcCloneTok γ_cl cid q) := by
  unfold arcCloneTok; infer_instance

instance instFractionalArcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) :
    Fractional (PROP := IProp GF) (fun q => arcCloneTok γ_cl cid q) :=
  _root_.Iris.ghost_map_elem_fractional γ_cl cid ()

instance instAsFractionalArcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) :
    AsFractional (PROP := IProp GF) (arcCloneTok γ_cl cid q) ioΦ
      (fun p => arcCloneTok γ_cl cid p) ioq q :=
  fractional_as_fractional (Φ := fun p => arcCloneTok γ_cl cid p) q

theorem arcCloneTok_gt_one_false {γ_cl : _root_.Iris.GName} {cid : Nat} {q : _root_.Iris.Qp} :
    ⊢@{IProp GF} arcCloneTok γ_cl cid 1 -∗ arcCloneTok γ_cl cid q -∗ False := by
  unfold arcCloneTok
  iintro H1 H2
  icombine H1 H2 gives ⟨%hv, -⟩
  exact absurd (_root_.Iris.DFrac.valid_own_op hv) (by have := q.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)

def arcDerefTok (γ_dr : _root_.Iris.GName) (did : Nat)
    (info : _root_.Iris.Qp × Nat × _root_.Iris.Qp) : IProp GF :=
  γ_dr ↪◯MAP[did] info

instance instTimelessArcDerefTok (γ_dr : _root_.Iris.GName) (did : Nat)
    (info : _root_.Iris.Qp × Nat × _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (arcDerefTok γ_dr did info) := by
  unfold arcDerefTok; infer_instance

def arcAlive (γ_dead : _root_.Iris.GName) (q : _root_.Iris.Qp) : IProp GF :=
  _root_.Iris.iOwn (E := A.arcDeadElem) γ_dead
    (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own q) ⟨true⟩ :
      ArcDeadF.ap (IProp GF))

def arcDead (γ_dead : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := A.arcDeadElem) γ_dead
    (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ :
      ArcDeadF.ap (IProp GF))

instance instTimelessArcAlive (γ_dead : _root_.Iris.GName) (q : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (arcAlive γ_dead q) := by
  unfold arcAlive; infer_instance

instance instTimelessArcDead (γ_dead : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (arcDead γ_dead) := by
  unfold arcDead; infer_instance

instance instPersistentArcDead (γ_dead : _root_.Iris.GName) :
    BI.Persistent (PROP := IProp GF) (arcDead γ_dead) := by
  unfold arcDead; infer_instance

theorem arcAlive_alloc :
    ⊢@{IProp GF} |==> ∃ γ_dead : _root_.Iris.GName, arcAlive γ_dead 1 := by
  have hv : ✓ (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
      (.own 1) ⟨true⟩ : ArcDeadF.ap (IProp GF)) :=
    _root_.Iris.DFracAgree.mk_valid.mpr _root_.Iris.DFrac.valid_own_one
  imod (_root_.Iris.iOwn_alloc (E := A.arcDeadElem)
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own 1) ⟨true⟩ : ArcDeadF.ap (IProp GF)) hv) with ⟨%γ_dead, Hown⟩
  imodintro
  iexists γ_dead
  unfold arcAlive
  iexact Hown

theorem arcAlive_dead_false {γ_dead : _root_.Iris.GName} {q : _root_.Iris.Qp} :
    ⊢@{IProp GF} arcAlive γ_dead q -∗ arcDead γ_dead -∗ False := by
  unfold arcAlive arcDead
  iintro Ha Hd
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := A.arcDeadElem) (γ := γ_dead)) $$ [$Ha $Hd]
  ipureintro
  obtain ⟨_, heq⟩ := (_root_.Iris.DFracAgree.op_valid).mp hv
  exact absurd (congrArg _root_.Iris.DiscreteO.car heq) (by decide)

theorem arcAlive_persist {γ_dead : _root_.Iris.GName} :
    ⊢@{IProp GF} arcAlive γ_dead 1 ==∗ arcDead γ_dead := by
  unfold arcAlive arcDead
  iintro H1
  have hupd1 :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨true⟩ :
        ArcDeadF.ap (IProp GF)) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨false⟩ :=
    @_root_.Iris.Update.exclusive _ _ _ _ _root_.Iris.DFracAgree.mk_exclusive
      (_root_.Iris.DFracAgree.mk_valid.mpr _root_.Iris.DFrac.valid_own_one)
  have hupd2 :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨false⟩ :
        ArcDeadF.ap (IProp GF)) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ :=
    _root_.Iris.DFracAgree.persist
  iapply (_root_.Iris.iOwn_update (E := A.arcDeadElem) (_root_.Iris.Update.trans hupd1 hupd2))
  iexact H1

end GhostLemmas

end GhostState

/-! ## Section 2: `Arc<T>` Open `SemAdtEntry` (`arcSpec`, `arcSemAdtEntry`, `HasArcAdtEnv`) -/

section OpenAdt

/-- `LLBC.AdtSpec` for `Arc<τ>`: `!Freeze`, `Send` iff `τ : Send ∧ τ : Sync`,
    `Sync` iff `τ : Send ∧ τ : Sync`, `sizeof = 1` (`szMinusOne = 0`),
    logical model `.prod .nat .nat` carrying `(arcid, cid)`. -/
@[reducible] def arcSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "Arc" (.cons τ .nil) 0 (.prod .nat .nat)
    { isFreeze := Bool.false
      isSend := τ.isSend && τ.isSync
      isSync := τ.isSend && τ.isSync }

@[simp]
theorem arcSpec_sizeof (τ : LLBC.Ty) : (arcSpec τ).sizeof = 1 := rfl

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

theorem bigSepL_derefs_extract {GF : BundledGFunctors} [ArcGpreS GF]
    (γ_cl : _root_.Iris.GName)
    (xs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup)
    {did cid : Nat} {q_d q_c : _root_.Iris.Qp}
    (hmem : (did, q_d, cid, q_c) ∈ xs) :
    ([∗list] p ∈ xs, arcCloneTok (GF := GF) γ_cl p.2.2.1 p.2.2.2) ⊢@{IProp GF}
      arcCloneTok γ_cl cid q_c ∗
      ([∗list] p ∈ xs.filter (fun p => p.1 != did), arcCloneTok γ_cl p.2.2.1 p.2.2.2) := by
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

/-- Semantic owned `Arc<T>` invariant (100% `Timeless` for all `T`;
    `Send` when `τ : Send ∧ τ : Sync`, else pinned to `γt_orig`). -/
def arcAdtOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    (τ : LLBC.Ty) (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) :
    IProp GF := iprop%
  ∃ (arcid cid : Nat) (γt_orig : LLBC.ThreadId) (bi : PL.BlockId)
    (γ_cl γ_dr γ_dead : _root_.Iris.GName) (hv_in : LLBCSharp.DataVal),
    ⌜mv = .prod (.nat arcid) (.nat cid) ∧ ownAux = .nat bi ∧ vs = [.ptr ⟨bi, 0⟩] ∧
      ((τ.isSend = Bool.true ∧ τ.isSync = Bool.true) ∨ γt = γt_orig)⌝ ∗
    arcReg arcid (γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in) ∗
    arcCloneTok γ_cl cid 1

/-- Semantic shared `&Arc<T>` invariant (100% `Timeless`, `Fractional` in `q`, 0-step `share`/`unshare`). -/
def arcAdtShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    (τ : LLBC.Ty) (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr)
    (mv shrAux : LLBC.ModelVal) : IProp GF := iprop%
  ∃ (arcid cid : Nat) (γt_orig : LLBC.ThreadId) (bi : PL.BlockId)
    (γ_cl γ_dr γ_dead : _root_.Iris.GName) (hv_in : LLBCSharp.DataVal),
    ⌜mv = .prod (.nat arcid) (.nat cid) ∧ shrAux = .nat bi ∧
      ((τ.isSend = Bool.true ∧ τ.isSync = Bool.true) ∨ γt = γt_orig)⌝ ∗
    (a ↦cell{.own q} .ptr ⟨bi, 0⟩) ∗
    arcReg arcid (γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in) ∗
    arcCloneTok γ_cl cid q

/-- Reusable `SemAdtEntry` for `Arc<T>` (`!Freeze`, `Send` iff `τ : Send ∧ τ : Sync`,
    `Sync` iff `τ : Send ∧ τ : Sync`). -/
def arcSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    (τ : LLBC.Ty) : LLBC.Iris.SemAdtEntry hlc GF (arcSpec τ) where
  adtOwn := arcAdtOwn τ
  adtShr := arcAdtShr τ
  timeless_own _ _ _ _ := by
    unfold arcAdtOwn; infer_instance
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold arcAdtShr
      iintro ⟨%arcid, %cid, %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
        %hpure, Ha, #Hreg, Htok⟩
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => (a ↦cell{.own r} .ptr ⟨bi, 0⟩)) p q).mp $$ Ha with ⟨Ha1, Ha2⟩
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => arcCloneTok (GF := GF) γ_cl cid r) p q).mp $$ Htok with ⟨Htok1, Htok2⟩
      isplitl [Ha1 Htok1]
      · iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
        isplitl []; · ipureintro; exact hpure
        iframe Ha1 Hreg Htok1
      · iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
        isplitl []; · ipureintro; exact hpure
        iframe Ha2 Hreg Htok2
    · unfold arcAdtShr
      iintro ⟨⟨%arcid1, %cid1, %γt_orig1, %bi1, %γ_cl1, %γ_dr1, %γ_dead1, %hv1,
                ⟨%hmv1, %haux1, %hguard1⟩, Ha1, #Hreg1, Htok1⟩,
              ⟨%arcid2, %cid2, %γt_orig2, %bi2, %γ_cl2, %γ_dr2, %γ_dead2, %hv2,
                ⟨%hmv2, %haux2, _⟩, Ha2, #Hreg2, Htok2⟩⟩
      rw [hmv1] at hmv2
      injection hmv2 with harcid hcid
      injection harcid with harcid; injection hcid with hcid
      subst harcid hcid
      icases arcReg_agree $$ Hreg1 Hreg2 with %hinfo
      rcases hinfo with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => (a ↦cell{.own r} .ptr ⟨bi1, 0⟩)) p q).mpr $$ [$Ha1 $Ha2] with Ha
      icases (Fractional.fractional (PROP := IProp GF)
          (Φ := fun r => arcCloneTok (GF := GF) γ_cl1 cid1 r) p q).mpr $$ [$Htok1 $Htok2] with Htok
      iexists arcid1, cid1, γt_orig1, bi1, γ_cl1, γ_dr1, γ_dead1, hv1
      isplitl []; · ipureintro; exact ⟨hmv1, haux1, hguard1⟩
      iframe Ha Hreg1 Htok
  share {E γt a mv ownAux vs} _ := by
    unfold arcAdtOwn
    iintro ⟨Hsl, %arcid, %cid, %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv, %haux, %hvs, %hguard⟩, #Hreg, Htok⟩
    subst hvs
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr ⟨bi, 0⟩)).mp $$ Hsl with Hcell
    imodintro
    iexists (.nat bi)
    unfold arcAdtShr
    iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
    isplitl []; · ipureintro; exact ⟨hmv, rfl, hguard⟩
    iframe Hcell Hreg Htok
  unshare {E γt a mv shrAux} _ := by
    unfold arcAdtShr
    iintro ⟨%arcid, %cid, %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv, %haux, %hguard⟩, Hcell, #Hreg, Htok⟩
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr ⟨bi, 0⟩)).mpr $$ Hcell with Hsl
    imodintro
    iexists (.nat bi), [.ptr ⟨bi, 0⟩]
    isplitl []; · ipureintro; rfl
    iframe Hsl
    unfold arcAdtOwn
    iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
    isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, hguard⟩
    iframe Hreg Htok
  hSend hsend_s := by
    intro mv aux vs γt γt' _
    dsimp only [arcSpec, LLBC.AdtSpec.flags] at hsend_s
    simp only [Bool.and_eq_true] at hsend_s
    unfold arcAdtOwn
    iintro ⟨%arcid, %cid, %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv, %haux, %hvs, _⟩, #Hreg, Htok⟩
    iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
    isplitl []; · ipureintro; exact ⟨hmv, haux, hvs, .inl hsend_s⟩
    iframe Hreg Htok
  hSync hsync_s := by
    intro mv aux q a γt γt' _
    dsimp only [arcSpec, LLBC.AdtSpec.flags] at hsync_s
    simp only [Bool.and_eq_true] at hsync_s
    unfold arcAdtShr
    iintro ⟨%arcid, %cid, %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv, %haux, _⟩, Hcell, #Hreg, Htok⟩
    iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
    isplitl []; · ipureintro; exact ⟨hmv, haux, .inl hsync_s⟩
    iframe Hcell Hreg Htok
  hForget := by intros; iintro _; imodintro; istop; exact BI.BigSepL.bigSepL_nil_intro

/-- Standalone open `SemAdtEnv` handling `Arc<T>`. -/
def arcAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', _I_T)] =>
    if h : s = arcSpec τ ∧ τ' = τ then
      h.1 ▸ arcSemAdtEntry τ
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

/-- Extensible predicate stating `adtEnv` handles `arcSpec τ` via `arcSemAdtEntry τ`. -/
def HasArcAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (arcSpec τ) = arcSemAdtEntry τ

theorem arcAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (arcAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries arcAdtEnv

theorem arcAdtEnv_hasArcAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF] :
    HasArcAdtEnv (arcAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [arcAdtEnv]
  rw [show (arcSpec τ).typeArgs = .cons τ .nil from rfl]
  rw [show LLBC.Iris.evalTyListSem arcAdtEnv (.cons τ .nil) =
      [(τ, LLBC.Iris.evalTySem arcAdtEnv τ)] from rfl]
  dsimp only
  exact dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)

end OpenAdt

/-! ## Section 3: Data Codec Helpers, Spine Invariant (`ArcCtx`), Signatures, `PL`, & `SpecE` -/

section CodecHelpers

def eraseTyToData : (σ : LLBCSharp.Ty) → eraseTy σ → eraseDataTy (eraseTyData σ)
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (eraseTyToData τ₀ x₀, eraseTyToData τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (eraseTyToData τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (eraseTyToData τ₁ x₁)
  | .ref _ τ, x => eraseTyToData τ x
  | .refMut _ τ, x => eraseTyToData τ x
  | .rawPtr _, a => a
  | .unsafeCell _, a => a
  | .adt _, a => a

def dataToEraseTy : (σ : LLBCSharp.Ty) → eraseDataTy (eraseTyData σ) → eraseTy σ
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (dataToEraseTy τ₀ x₀, dataToEraseTy τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (dataToEraseTy τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (dataToEraseTy τ₁ x₁)
  | .ref _ τ, x => dataToEraseTy τ x
  | .refMut _ τ, x => dataToEraseTy τ x
  | .rawPtr _, a => a
  | .unsafeCell _, a => a
  | .adt _, a => a

@[simp] theorem toDataValD_eraseTyToData (σ : LLBCSharp.Ty) (x : eraseTy σ) :
    toDataValD (eraseTyData σ) (eraseTyToData σ x) = toDataVal σ x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [eraseTyData, eraseTyToData, toDataValD, toDataVal, ih₀ x.1, ih₁ x.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyData, eraseTyToData, toDataValD, toDataVal, ih₀ x₀]
    | inr x₁ => simp only [eraseTyData, eraseTyToData, toDataValD, toDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp] theorem toDataVal_dataToEraseTy (σ : LLBCSharp.Ty)
    (x : eraseDataTy (eraseTyData σ)) :
    toDataVal σ (dataToEraseTy σ x) = toDataValD (eraseTyData σ) x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp only [eraseTyData, dataToEraseTy, toDataValD, toDataVal, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyData, dataToEraseTy, toDataValD, toDataVal, ih₀ x₀]
    | inr x₁ => simp only [eraseTyData, dataToEraseTy, toDataValD, toDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp] theorem dataToEraseTy_eraseTyToData (σ : LLBCSharp.Ty) (x : eraseTy σ) :
    dataToEraseTy σ (eraseTyToData σ x) = x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp only [eraseTyToData, dataToEraseTy, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyToData, dataToEraseTy, ih₀ x₀]
    | inr x₁ => simp only [eraseTyToData, dataToEraseTy, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp] theorem eraseTyToData_dataToEraseTy (σ : LLBCSharp.Ty)
    (x : eraseDataTy (eraseTyData σ)) :
    eraseTyToData σ (dataToEraseTy σ x) = x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp only [eraseTyData, eraseTyToData, dataToEraseTy, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp only [eraseTyData, eraseTyToData, dataToEraseTy, ih₀ x₀]
    | inr x₁ => simp only [eraseTyData, eraseTyToData, dataToEraseTy, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

theorem toLLBCTy_toSymbolicTy (τ : LLBC.Ty) : toLLBCTy (toSymbolicTy τ) = τ := by
  induction τ <;> simp [toSymbolicTy, toLLBCTy, *]

theorem toSymbolicTy_sizeof_eq (τ : LLBC.Ty) : (toSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, *]

theorem hasBorrows_toSymbolicTy (τ : LLBC.Ty) : (toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  induction τ <;> simp [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, *]

theorem hasMutBorrows_eq_false_of_hasBorrows_false {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) :
    σ.hasMutBorrows = Bool.false :=
  LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb

theorem llbcShrLeaves_eq_nil_of_hasBorrows_false :
    ∀ {σ : LLBCSharp.Ty} (_hnb : σ.hasBorrows = Bool.false) (v : LLBC.Val) (hv : DataVal),
      llbcShrLeaves σ v hv = []
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ | .adt _, _, _, _ => rfl
  | .unsafeCell _, _, _, _ => rfl
  | .ref _ _, hnb, _, _ | .refMut _ _, hnb, _, _ => by
    simp [LLBCSharp.Ty.hasBorrows] at hnb
  | .pair τ₀ τ₁, hnb, v, hv => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    have ih₀ := fun v₀ hv₀ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.1 v₀ hv₀
    have ih₁ := fun v₁ hv₁ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.2 v₁ hv₁
    cases v <;> cases hv <;> simp [llbcShrLeaves]
    exact ⟨ih₀ _ _, ih₁ _ _⟩
  | .sum τ₀ τ₁, hnb, v, hv => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    have ih₀ := fun v₀ hv₀ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.1 v₀ hv₀
    have ih₁ := fun v₁ hv₁ => llbcShrLeaves_eq_nil_of_hasBorrows_false hnb.2 v₁ hv₁
    cases v <;> cases hv <;> simp [llbcShrLeaves] <;> first | exact ih₀ _ _ | exact ih₁ _ _

end CodecHelpers

section ArcSpecs

theorem libSyncN_arcid_sub_syncN (arcid : Nat) :
    (↑(LLBC.Iris.libSyncN .@ arcid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN

/-- Single cross-thread spine invariant body for `Arc<T>`:
    - Left (`Alive`): `clones ≠ []`, atomic refcount cell `⟨bi, 0⟩ ↦cell .lit (.int clones.length)`,
      `bi ↦sz (1 + τ.sizeof)`, `arcAlive γ_dead 1`, `γ_cl ↪●MAP clonesToMap clones`,
      `γ_dr ↪●MAP derefsToMap derefs`, active borrow clone tokens, and `I_T.shr γt_orig q_rem ⟨bi, 1⟩ u_shr`
      with `q_rem + sum(derefs) = 1`.
    - Right (`Freed`): `arcDead γ_dead ∗ (γ_cl ↪●MAP ∅) ∗ (γ_dr ↪●MAP ∅)`. -/
def P_arc_sync {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt_orig : LLBC.ThreadId)
    (bi : PL.BlockId) (γ_cl γ_dr γ_dead : _root_.Iris.GName)
    (u_shr : LLBC.Val) : IProp GF := iprop%
  (∃ (clones : List Nat) (derefs : List (Nat × _root_.Iris.Qp × Nat × _root_.Iris.Qp))
     (q_rem : _root_.Iris.Qp),
    ⌜clones ≠ [] ∧ clones.Nodup ∧ (derefs.map Prod.fst).Nodup ∧
      (match qSumDerefs derefs with | none => q_rem = 1 | some sg => q_rem + sg = 1)⌝ ∗
    (⟨bi, 0⟩ ↦cell .lit (.int clones.length)) ∗
    (bi ↦sz (1 + τ.sizeof)) ∗
    arcAlive γ_dead 1 ∗
    (γ_cl ↪●MAP clonesToMap clones) ∗
    (γ_dr ↪●MAP derefsToMap derefs) ∗
    ([∗list] p ∈ derefs, arcCloneTok γ_cl p.2.2.1 p.2.2.2) ∗
    I_T.shr γt_orig q_rem ⟨bi, 1⟩ u_shr) ∨
  (arcDead γ_dead ∗
    (γ_cl ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
    (γ_dr ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp))))

/-- Persistent, `γt`-independent `Arc` context linking `(τ, arcid, hv)` to the single
    cross-thread spine invariant `inv (libSyncN .@ arcid)`.
    Can be captured and shared across spawned threads (`Send + Sync`). -/
def ArcCtx {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (τ : LLBC.Ty) (arcid : Nat) (hv : LLBCSharp.DataVal) : IProp GF := iprop%
  ∃ (γt_orig : LLBC.ThreadId) (bi : PL.BlockId) (γ_cl γ_dr γ_dead : _root_.Iris.GName)
    (u_shr : LLBC.Val),
    ⌜LLBC.ShrPlainValTyLLBC τ u_shr hv⌝ ∗
    arcReg arcid (γt_orig, bi, γ_cl, γ_dr, γ_dead, hv) ∗
    _root_.Iris.inv (LLBC.Iris.libSyncN .@ arcid)
      (P_arc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt_orig bi γ_cl γ_dr γ_dead u_shr)

/-- Persistent client alias for `ArcCtx`. -/
abbrev arcInner := @ArcCtx

instance instPersistentArcCtx {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (τ : LLBC.Ty) (arcid : Nat) (hv : LLBCSharp.DataVal) :
    BI.Persistent (PROP := IProp GF) (ArcCtx τ arcid hv) := by
  unfold ArcCtx; infer_instance

/-! ### `Arc<T>` Signatures & `PL` Implementations -/

@[reducible] def arcNewSigOf (τ : LLBC.Ty) (name : String := "arc_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .adt (arcSpec τ) }

@[reducible] def arcCloneSigOf (τ : LLBC.Ty) (name : String := "arc_clone") : LLBC.FunSig :=
  { name, regions := [0], params := [("r", .ref 0 (.adt (arcSpec τ)))],
    retTy := .adt (arcSpec τ), emitBack := Bool.false }

@[reducible] def arcDerefSigOf (τ : LLBC.Ty) (name : String := "arc_deref") : LLBC.FunSig :=
  { name, regions := [0], params := [("r", .ref 0 (.adt (arcSpec τ)))],
    retTy := .ref 0 τ, emitBack := Bool.false }

@[reducible] def arcDropSigOf (τ : LLBC.Ty) (name : String := "arc_drop") : LLBC.FunSig :=
  { name, regions := [], params := [("a", .adt (arcSpec τ))], retTy := .unit }

@[reducible] def arcTryUnwrapSigOf (τ : LLBC.Ty) (name : String := "arc_try_unwrap") : LLBC.FunSig :=
  { name, regions := [], params := [("a", .adt (arcSpec τ))],
    retTy := .sum τ (.adt (arcSpec τ)) }

def arcNewPLDeclOf (τ : LLBC.Ty) (name : String := "arc_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [("blk", 1)], retVar := "ret", retSz := 1,
    body := .seq (.alloc (.var "blk") (1 + τ.sizeof))
      (.seq (.assign (.deref (.var "blk")) (.op (.lit (.int 1))))
        (.seq (.assign (.proj (.deref (.var "blk")) 1) (.op (.copy (.var "x") τ.sizeof)))
          (.seq (.assign (.var "ret") (.op (.copy (.var "blk") 1))) .ret))) }

def arcClonePLDeclOf (name : String := "arc_clone") : PL.FunDecl :=
  { name, params := ["r"], locals := [("ptr", 1), ("cnt", 1), ("ncnt", 1), ("cas_ok", 1)],
    retVar := "ret", retSz := 1,
    body :=
      .seq (.assign (.var "ptr") (.op (.copy (.deref (.var "r")) 1)))
        (.seq
          (.loop
            (.seq (.atomicLoad (.var "cnt") (.copy (.var "ptr") 1))
              (.seq (.assign (.var "ncnt") (.binop .add (.copy (.var "cnt") 1) (.lit (.int 1))))
                (.seq (.cas (.var "cas_ok") (.copy (.var "ptr") 1) (.copy (.var "cnt") 1) (.copy (.var "ncnt") 1))
                  (.ite (.copy (.var "cas_ok") 1) (.brk 0) (.cont 0))))))
          (.seq (.assign (.var "ret") (.op (.copy (.var "ptr") 1))) .ret)) }

def arcDerefPLDeclOf (name : String := "arc_deref") : PL.FunDecl :=
  { name, params := ["r"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret") (.rawPtr (.proj (.deref (.deref (.var "r"))) 1))) .ret }

def arcDropPLDeclOf (name : String := "arc_drop") : PL.FunDecl :=
  { name, params := ["a"], locals := [("cnt", 1), ("ncnt", 1), ("cas_ok", 1), ("cond", 1)],
    retVar := "ret", retSz := 1,
    body :=
      .seq
        (.loop
          (.seq (.atomicLoad (.var "cnt") (.copy (.var "a") 1))
            (.seq (.assign (.var "ncnt") (.binop .sub (.copy (.var "cnt") 1) (.lit (.int 1))))
              (.seq (.cas (.var "cas_ok") (.copy (.var "a") 1) (.copy (.var "cnt") 1) (.copy (.var "ncnt") 1))
                (.ite (.copy (.var "cas_ok") 1) (.brk 0) (.cont 0))))))
        (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "cnt") 1) (.lit (.int 1))))
          (.seq (.ite (.copy (.var "cond") 1)
              (.free (.copy (.var "a") 1))
              .skip)
            (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret))) }

def arcTryUnwrapPLDeclOf (τ : LLBC.Ty) (name : String := "arc_try_unwrap") : PL.FunDecl :=
  { name, params := ["a"], locals := [("cas_ok", 1)],
    retVar := "ret", retSz := 1 + max τ.sizeof 1,
    body :=
      .seq (.cas (.var "cas_ok") (.copy (.var "a") 1) (.lit (.int 1)) (.lit (.int 0)))
        (.seq (.ite (.copy (.var "cas_ok") 1)
            (.seq (.assign (.var "ret") (.op (.left (.copy (.proj (.deref (.var "a")) 1) τ.sizeof) 1)))
              (.free (.copy (.var "a") 1)))
            (.assign (.var "ret") (.op (.right (.copy (.var "a") 1) τ.sizeof))))
          .ret) }

/-! ### `ITree` Models (`SpecE`, `domain := "arc"`) -/

def arcNewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) (Nat × Nat) :=
  SpecE.call "arc" "new" [toDataVal (toSymbolicTy τ) x]
    (.data (.adt "Arc" (.prod .nat .nat))) (some (1, .bot τ))

def arcNewFnOf (τ : LLBC.Ty) (name : String := "arc_new") :
    FnLean SpecE (arcNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (arcNewCore τ x)

private theorem arcSpec_hasBorrows_eq (τ : LLBC.Ty) :
    (arcSpec τ).hasBorrows = (toSymbolicTy τ).hasBorrows := by
  simp [arcSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
    LLBC.TyList.hasBorrows, toSymbolicTy_hasBorrows]

private theorem arcSpec_hasMutBorrows (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) :
    (LLBCSharp.Ty.adt (arcSpec τ)).hasMutBorrows = Bool.false :=
  LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by
    dsimp only [LLBCSharp.Ty.hasBorrows]
    rw [arcSpec_hasBorrows_eq]
    exact hnb)

private theorem arcCloneSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (arcCloneSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [arcCloneSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  have h1 : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false :=
    arcSpec_hasMutBorrows τ hnb
  rw [h1]

private theorem arcDerefSig_noMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    (arcDerefSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [arcDerefSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  have h1 : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false :=
    arcSpec_hasMutBorrows τ hnb
  have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_eq_false_of_hasBorrows_false hnb
  rw [h1, h2]

def arcCloneCore (τ : LLBC.Ty) (p : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) (Nat × Nat) :=
  SpecE.call "arc" "clone" [.adt "Arc" (.prod (.nat p.1) (.nat p.2))]
    (.data (.adt "Arc" (.prod .nat .nat))) (some (1, .bot τ))

def arcCloneFnOf (τ : LLBC.Ty) (name : String := "arc_clone") :
    FnLean SpecE (arcCloneSigOf τ name).toSymbolicStub :=
  fun p =>
    if h : (arcCloneSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false then
      cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
          (by rw [EraseReturn, h]
              simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy, arcSpec, eraseTy,
                LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]))
        (arcCloneCore τ p)
    else
      ITree.panic

def arcDerefCore (τ : LLBC.Ty) (p : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "arc" "deref" [.adt "Arc" (.prod (.nat p.1) (.nat p.2))]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def arcDerefFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "arc_deref") :
    FnLean SpecE (arcDerefSigOf τ name).toSymbolicStub :=
  fun p =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [EraseReturn, arcDerefSig_noMut τ hnb name]
            simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (arcDerefCore τ p)

def arcDropCore (τ : LLBC.Ty) (p : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) Unit :=
  SpecE.call "arc" "drop" [.adt "Arc" (.prod (.nat p.1) (.nat p.2))]
    (.data .unit) (some (1, .bot τ))

def arcDropFnOf (τ : LLBC.Ty) (name : String := "arc_drop") :
    FnLean SpecE (arcDropSigOf τ name).toSymbolicStub :=
  fun p =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (arcDropCore τ p)

def arcTryUnwrapCore (τ : LLBC.Ty) (p : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ) ⊕ (Nat × Nat)) :=
  ITree.bind
    (SpecE.call "arc" "try_unwrap" [.adt "Arc" (.prod (.nat p.1) (.nat p.2))]
      (.data (.sum (eraseTyData (toSymbolicTy τ)) (.adt "Arc" (.prod .nat .nat))))
      (some (1, .bot τ)))
    fun z =>
      match z with
      | .inl x => .ret (.inl (dataToEraseTy (toSymbolicTy τ) x))
      | .inr p' => .ret (.inr p')

def arcTryUnwrapFnOf (τ : LLBC.Ty) (name : String := "arc_try_unwrap") :
    FnLean SpecE (arcTryUnwrapSigOf τ name).toSymbolicStub :=
  fun p =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (arcTryUnwrapCore τ p)

/-! ### `ExternFun` Packagers -/

abbrev arcNewExternOf (τ : LLBC.Ty) (name : String := "arc_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (arcNewSigOf τ name) (arcNewPLDeclOf τ name) (arcNewFnOf τ name)

abbrev arcCloneExternOf (τ : LLBC.Ty) (name : String := "arc_clone") : ExternFun SpecE :=
  ExternFun.ofFnLean (arcCloneSigOf τ name) (arcClonePLDeclOf name) (arcCloneFnOf τ name)

abbrev arcDerefExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "arc_deref") : ExternFun SpecE :=
  ExternFun.ofFnLean (arcDerefSigOf τ name) (arcDerefPLDeclOf name) (arcDerefFnOf τ hnb name)

abbrev arcDropExternOf (τ : LLBC.Ty) (name : String := "arc_drop") : ExternFun SpecE :=
  ExternFun.ofFnLean (arcDropSigOf τ name) (arcDropPLDeclOf name) (arcDropFnOf τ name)

abbrev arcTryUnwrapExternOf (τ : LLBC.Ty) (name : String := "arc_try_unwrap") : ExternFun SpecE :=
  ExternFun.ofFnLean (arcTryUnwrapSigOf τ name) (arcTryUnwrapPLDeclOf τ name)
    (arcTryUnwrapFnOf τ name)

/-! ### `HoareMagicSpec` for `domain := "arc"` -/

def arcMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"arc", "new", [hv_x], some (_, .bot τ), .data (.adt "Arc" (.prod .nat .nat))⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝)
        Post := fun hv res => iprop(ArcCtx τ res.1 hv) }
  | ⟨"arc", "clone", [.adt "Arc" (.prod (.nat arcid) (.nat _cid))], some (_, .bot τ),
      .data (.adt "Arc" (.prod .nat .nat))⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
          ArcCtx τ arcid hv)
        Post := fun hv res => iprop(⌜res.1 = arcid⌝ ∗ ArcCtx τ arcid hv) }
  | ⟨"arc", "deref", [.adt "Arc" (.prod (.nat arcid) (.nat _cid))], some (_, .bot τ), .data dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ ArcCtx τ arcid hv)
        Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝) }
  | ⟨"arc", "drop", [.adt "Arc" (.prod (.nat arcid) (.nat _cid))], some (_, .bot τ), .data .unit⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
          ArcCtx τ arcid hv)
        Post := fun _ _ => iprop(True) }
  | ⟨"arc", "try_unwrap", [.adt "Arc" (.prod (.nat arcid) (.nat _cid))], some (_, .bot τ),
      .data (.sum dt (.adt "Arc" (.prod .nat .nat)))⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ ArcCtx τ arcid hv)
        Post := fun hv res =>
          Sum.elim
            (fun z => iprop(⌜toDataValD dt z = hv⌝))
            (fun (res_p : Nat × Nat) => iprop(⌜res_p.1 = arcid⌝ ∗ ArcCtx τ arcid hv))
            res }
  | _ => none

def arcMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF] :
    MagicSpecs GF SpecE :=
  MagicSpecs.ofHoare arcMagicSpec

def HasArcMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "arc" →
    (MSpecs γt).run c M Ψ ⊢ |={M}=> (arcMagicSpecs (hlc := hlc) (GF := GF)).run c M Ψ

theorem hasArcMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF] :
    HasArcMagicSpecs (fun _ => arcMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _ _; exact fupd_intro

theorem hasArcMagicSpecs_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (specs : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (harc : ∀ γt, specs γt "arc" = arcMagicSpecs) :
    HasArcMagicSpecs (fun γt => MagicSpecs.ofDomains (specs γt)) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, harc γt]
  exact fupd_intro

theorem hasArcMagicSpecs_ofDomainsFix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra]
    (h_base : ∀ γt, base γt "arc" = arcMagicSpecs)
    (h_extra : ∀ self γt, extra self γt "arc" = MagicSpecs.empty) :
    HasArcMagicSpecs (MagicSpecs.ofDomainsFix base extra) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or]
  rw [hdom, h_base γt, h_extra _ γt, MagicSpecs.empty_run]
  iintro H
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

def ArcMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (MSpec : MagicSpecs GF SpecE) : Prop :=
  ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "arc" →
    (arcMagicSpecs (hlc := hlc) (GF := GF)).run c M Ψ ⊢ MSpec.run c M Ψ

theorem arcMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF] :
    ArcMagicSpecsIn (arcMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _; exact .rfl

theorem arcMagicSpecsIn_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (specs : String → MagicSpecs GF SpecE)
    (harc : specs "arc" = arcMagicSpecs) :
    ArcMagicSpecsIn (MagicSpecs.ofDomains specs) := by
  intro c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, harc]

theorem arcMagicSpecsIn_ofDomainsFix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra]
    (γt : LLBC.ThreadId) (h_base : base γt "arc" = arcMagicSpecs) :
    ArcMagicSpecsIn (MagicSpecs.ofDomainsFix base extra γt) := by
  intro c M Ψ hdom
  have h := MagicSpecs.ofDomainsFix_base base extra γt c M Ψ
  rw [hdom, h_base] at h
  exact h

/-! ### High-Level `ITree` WP Lemmas for `Arc<T>` -/

theorem wpWith_arc_new {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) (Φ : Nat × Nat → IProp GF)
    (hval : LLBCSharp.DataValHasTy (toDataVal (toSymbolicTy τ) x) (eraseTyData (toSymbolicTy τ))) :
    (∀ (p : Nat × Nat),
      ArcCtx τ p.1 (toDataVal (toSymbolicTy τ) x) ={M}=∗ Φ p) -∗
    wpWith MSpec M Φ_panic (arcNewCore τ x) Φ := by
  iintro Hk
  dsimp only [arcNewCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [arcMagicSpecs, MagicSpecs.ofHoare, arcMagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, hval⟩
  · iintro %res #Hctx
    iapply Hk $$ Hctx

theorem wpWith_arc_clone {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : Nat × Nat → IProp GF) :
    ArcCtx τ p.1 hv -∗
    (∀ (p' : Nat × Nat), ⌜p'.1 = p.1⌝ -∗ ArcCtx τ p.1 hv ={M}=∗ Φ p') -∗
    wpWith MSpec M Φ_panic (arcCloneCore τ p) Φ := by
  iintro #Hctx Hk
  dsimp only [arcCloneCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [arcMagicSpecs, MagicSpecs.ofHoare, arcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []; · ipureintro; exact hval
    · iexact Hctx
  · iintro %res ⟨%hres, #Hctx'⟩
    iapply Hk $$ %res [] Hctx'
    ipureintro; exact hres

theorem wpWith_arc_deref {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    ArcCtx τ p.1 hv -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ ={M}=∗ Φ x) -∗
    wpWith MSpec M Φ_panic (arcDerefCore τ p) Φ := by
  iintro #Hctx Hk
  dsimp only [arcDerefCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [arcMagicSpecs, MagicSpecs.ofHoare, arcMagicSpec]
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

theorem wpWith_arc_drop {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : Unit → IProp GF) :
    ArcCtx τ p.1 hv -∗
    (|={M}=> Φ ()) -∗
    wpWith MSpec M Φ_panic (arcDropCore τ p) Φ := by
  iintro #Hctx Hk
  dsimp only [arcDropCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [arcMagicSpecs, MagicSpecs.ofHoare, arcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []; · ipureintro; exact hval
    · iexact Hctx
  · iintro %_ _
    iexact Hk

theorem wpWith_arc_try_unwrap {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) ⊕ (Nat × Nat) → IProp GF) :
    ArcCtx τ p.1 hv -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ ={M}=∗ Φ (.inl x)) -∗
    (∀ (p' : Nat × Nat), ⌜p'.1 = p.1⌝ -∗ ArcCtx τ p.1 hv ={M}=∗ Φ (.inr p')) -∗
    wpWith MSpec M Φ_panic (arcTryUnwrapCore τ p) Φ := by
  iintro #Hctx Hk_l Hk_r
  dsimp only [arcTryUnwrapCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [arcMagicSpecs, MagicSpecs.ofHoare, arcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hctx
  · iintro %z
    cases z with
    | inl x =>
      rw [wpWith_ret]
      dsimp only [Sum.elim]
      iintro %hz
      iapply Hk_l $$ %(dataToEraseTy (toSymbolicTy τ) x) []
      ipureintro
      rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
      exact hz
    | inr p' =>
      rw [wpWith_ret]
      dsimp only [Sum.elim]
      iintro ⟨%hp', #Hctx'⟩
      iapply Hk_r $$ %p' [] Hctx'
      ipureintro; exact hp'

/-! ### Trigger-Level Direct-Style `ITree` WPs for `Arc<T>` (for `wp_apply`) -/

theorem wp_arc_new_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "arc", op := "new", args := [toDataVal (toSymbolicTy τ) x],
            extra := some (1, .bot τ), ret := .data (.adt "Arc" (.prod .nat .nat)) })
        (fun p => ArcCtx τ p.1 (toDataVal (toSymbolicTy τ) x)) := by
  have h := wpWith_arc_new (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ x
    (fun p => ArcCtx τ p.1 (toDataVal (toSymbolicTy τ) x)) (toDataVal_hasTy (toSymbolicTy τ) x)
  dsimp only [arcNewCore, SpecE.call] at h
  iapply h
  iintro %p #Hctx
  imodintro
  iexact Hctx

theorem wp_arc_clone_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) {hv : LLBCSharp.DataVal} (x : eraseTy (toSymbolicTy τ))
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      ArcCtx τ p.1 hv -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "arc", op := "clone",
            args := [.adt "Arc" (.prod (.nat p.1) (.nat p.2))],
            extra := some (1, .bot τ), ret := .data (.adt "Arc" (.prod .nat .nat)) })
        (fun p' => iprop(⌜p'.1 = p.1⌝ ∗ ArcCtx τ p'.1 hv)) := by
  have hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)) := by
    subst hx; exact toDataVal_hasTy _ _
  have h := wpWith_arc_clone (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ p hv hval
    (fun p' => iprop(⌜p'.1 = p.1⌝ ∗ ArcCtx τ p'.1 hv))
  dsimp only [arcCloneCore, SpecE.call] at h
  iintro #Hctx
  iapply h $$ Hctx
  iintro %p' %hp' #Hctx'
  imodintro
  isplitl []; · ipureintro; exact hp'
  · rw [hp']; iexact Hctx'

theorem wp_arc_deref_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (p : Nat × Nat) {hv : LLBCSharp.DataVal}
    (x : eraseTy (toSymbolicTy τ))
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      ArcCtx τ p.1 hv -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "arc", op := "deref",
            args := [.adt "Arc" (.prod (.nat p.1) (.nat p.2))],
            extra := some (1, .bot τ), ret := .data dt })
        (fun z => iprop(⌜z = LLBCSharp.fromDataValD dt hv⌝)) := by
  iintro #Hctx
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [arcMagicSpecs, MagicSpecs.ofHoare, arcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []
    · ipureintro; refine ⟨hdt, ?_⟩; subst hx; subst hdt; exact toDataVal_hasTy _ _
    · iexact Hctx
  · iintro %z %hz
    imodintro
    ipureintro
    subst hz
    exact (LLBCSharp.fromDataValD_toDataValD dt z).symm

theorem wp_arc_drop_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (p : Nat × Nat) {hv : LLBCSharp.DataVal} (x : eraseTy (toSymbolicTy τ))
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      ArcCtx τ p.1 hv -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "arc", op := "drop",
            args := [.adt "Arc" (.prod (.nat p.1) (.nat p.2))],
            extra := some (1, .bot τ), ret := .data .unit })
        (fun _ => iprop(True)) := by
  have hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)) := by
    subst hx; exact toDataVal_hasTy _ _
  have h := wpWith_arc_drop (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ p hv hval (fun _ => iprop(True))
  dsimp only [arcDropCore, SpecE.call] at h
  iintro #Hctx
  iapply h $$ Hctx
  imodintro
  ipureintro; trivial

theorem wp_arc_try_unwrap_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpec : MagicSpecs GF SpecE}
    (hin : ArcMagicSpecsIn MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (p : Nat × Nat) {hv : LLBCSharp.DataVal}
    (x : eraseTy (toSymbolicTy τ))
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      ArcCtx τ p.1 hv -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "arc", op := "try_unwrap",
            args := [.adt "Arc" (.prod (.nat p.1) (.nat p.2))],
            extra := some (1, .bot τ),
            ret := .data (.sum dt (.adt "Arc" (.prod .nat .nat))) })
        (fun z =>
          match z with
          | .inl z_l => iprop(⌜z_l = LLBCSharp.fromDataValD dt hv⌝)
          | .inr p' => iprop(⌜p'.1 = p.1⌝ ∗ ArcCtx τ p'.1 hv)) := by
  iintro #Hctx
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [arcMagicSpecs, MagicSpecs.ofHoare, arcMagicSpec]
  imodintro
  iexists hv
  isplitl []
  · isplitl []
    · ipureintro; refine ⟨hdt, ?_⟩; subst hx; subst hdt; exact toDataVal_hasTy _ _
    · iexact Hctx
  · iintro %z Hz
    cases z with
    | inl z_l =>
      imodintro
      irevert Hz; dsimp only [Sum.elim]; iintro %hz; ipureintro
      subst hz
      exact (LLBCSharp.fromDataValD_toDataValD dt z_l).symm
    | inr p' =>
      irevert Hz; dsimp only [Sum.elim]
      iintro ⟨%hp', #Hctx'⟩
      imodintro
      isplitl []; · ipureintro; exact hp'
      · rw [hp']; iexact Hctx'

end ArcSpecs

/-! ## Section 4: `WellFormed` and Parametric `ExternFnBodySound` Proofs for `Arc<T>` -/

section ArcSoundness

theorem arcNew_wellFormed (τ : LLBC.Ty) (name : String := "arc_new") :
    (arcNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [arcNewExternOf, ExternFun.ofFnLean, arcNewPLDeclOf, arcNewSigOf,
      List.map, List.cons_append, List.nil_append]; decide)

theorem arcClone_wellFormed (τ : LLBC.Ty) (name : String := "arc_clone") :
    (arcCloneExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [arcCloneExternOf, ExternFun.ofFnLean, arcClonePLDeclOf, arcCloneSigOf,
      List.map, List.cons_append, List.nil_append]; decide)

theorem arcDeref_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "arc_deref") :
    (arcDerefExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [arcDerefExternOf, ExternFun.ofFnLean, arcDerefPLDeclOf, arcDerefSigOf,
      List.map, List.cons_append, List.nil_append]; decide)

theorem arcDrop_wellFormed (τ : LLBC.Ty) (name : String := "arc_drop") :
    (arcDropExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [arcDropExternOf, ExternFun.ofFnLean, arcDropPLDeclOf, arcDropSigOf,
      List.map, List.cons_append, List.nil_append]; decide)

theorem arcTryUnwrap_wellFormed (τ : LLBC.Ty) (name : String := "arc_try_unwrap") :
    (arcTryUnwrapExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp [arcTryUnwrapExternOf, arcTryUnwrapPLDeclOf, arcTryUnwrapSigOf,
      LLBC.Ty.sizeof, arcSpec, LLBC.AdtSpec.sizeof]
  · simp only [arcTryUnwrapExternOf, ExternFun.ofFnLean, arcTryUnwrapPLDeclOf, arcTryUnwrapSigOf,
      List.map, List.cons_append, List.nil_append]; decide
  · simp only [arcTryUnwrapExternOf, ExternFun.ofFnLean, arcTryUnwrapSigOf]; decide

private theorem hasArcMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst1 inst2 : LLBC.Iris.LLBCGS hlc GF} [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (h1 : inst1 = inst2)
    (hm : @HasArcMagicSpecs hlc GF inst1 _ _ MSpecs) :
    @HasArcMagicSpecs hlc GF inst2 _ _ MSpecs := by
  subst h1; exact hm

private theorem wpWith_arc_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [ArcGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasArcMagicSpecs MSpecs)
    (c : SpecCall) (hdom : c.domain = "arc")
    {E : CoPset} {Φ_panic : IProp GF} (Ψ : c.ret.TypeOf → IProp GF)
    (s : HoareMagicSpec GF SpecE c)
    (hs : arcMagicSpec (hlc := hlc) (GF := GF) c = some s) :
    wpWith (MSpecs γt) E Φ_panic (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE) c) Ψ ⊢
      |={E}=> ∃ idx : s.Idx, s.Pre idx ∗
        (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res) := by
  rw [wpWith_trigger_inr (E := SpecE)]
  iintro Hwp
  imod (hm γt c E Ψ hdom) $$ Hwp with Harc
  have hrun : (arcMagicSpecs (hlc := hlc) (GF := GF)).run c E Ψ =
      iprop(|={E}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res)) := by
    dsimp only [arcMagicSpecs, MagicSpecs.ofHoare]
    rw [hs]
  irevert Harc; rw [hrun]; iintro Hres; iexact Hres

private theorem arc_shr_transport {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {τ : LLBC.Ty} {u_shr : LLBC.Val} {hv : LLBCSharp.DataVal}
    {q : _root_.Iris.Qp} {a : PL.Addr} {γt₁ γt₂ : LLBC.ThreadId}
    (hguard : (τ.isSend = Bool.true ∧ τ.isSync = Bool.true) ∨ γt₁ = γt₂ ∨ γt₂ = γt₁)
    (hshr : LLBC.ShrPlainValTyLLBC τ u_shr hv) :
    (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt₁ q a u_shr ⊢@{IProp GF}
      (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt₂ q a u_shr := by
  rcases hguard with ⟨_, hsync⟩ | rfl | rfl
  · exact LLBC.Iris.evalTySem_sync hsync hv u_shr q a γt₁ γt₂ hshr
  · exact .rfl
  · exact .rfl

private theorem wp_callWrap_twp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ st ; E [{ v, WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) @ st ; E {{ Φ }} }] -∗
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ st ; E {{ Φ }} := by
  iintro H
  have hb : PL.Iris.Expr.callWrap lbs retBlock retSz e =
      (PL.Iris.EctxItem.callWrap lbs retBlock retSz).fillItem e := rfl
  rw [hb]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz))
  iapply _root_.Iris.twp.to_wp
  dsimp only [PL.Iris.EctxItem.fillItem]
  iexact H

/-! #### 1. `arc_new` Soundness -/

open PL.Iris in
private theorem wp_arc_new_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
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
  pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step
  iapply (twp_load (by rfl) (by nofun)) $$ Hbb_sl
  iintro Hbb_sl
  dsimp only [EctxItem.fillItem]
  pl_step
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

theorem arcNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (arcNewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasArcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasArcMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (arcNewExternOf τ name) := by
  intro _ harc_adt hm
  refine externFnBodySound_unary_plain' (ef := arcNewExternOf τ name)
    (fLean := arcNewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasArcMagicSpecs MSpecs := hasArcMagicSpecs_of_gs_eq rfl hm
  obtain ⟨b_blk, rfl⟩ : ∃ b_blk, localBlocks' = [b_blk] := by
    rcases hx : localBlocks' with _ | ⟨b, _ | _⟩ <;>
      simp_all [arcNewExternOf, ExternFun.ofFnLean, arcNewPLDeclOf]
  unpack_callee_frame
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    have h := OwnPlainValTy.to_llbc.mp hplain_in
    rwa [toLLBCTy_toSymbolicTy] at h
  let hv_x : DataVal := toDataVal (toSymbolicTy τ) x
  iintro #Hprog #Hall Hown_x Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl Hloc
  irevert Hloc
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbb_sz, Hbb_sl, _⟩
  iclear Hprog Hall
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    unfold LLBC.Iris.ownVal
    iintro ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have hlen_p := hplain_in.sizeof_eq
      rwa [toSymbolicTy_sizeof_eq] at hlen_p
    isplitl []
    · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_x with ⟨%hlen_vs, Hown_x⟩
  irevert Hbx_sz; rw [hlen_vs]; iintro Hbx_sz
  ihave Hblocks : PL.Iris.ownBlocks [(b_x, vs_in), (b_blk, [.bot])] $$
      [Hbx_sz Hbx_sl Hbb_sz Hbb_sl]
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    rw [hlen_vs]
    iframe Hbx_sz Hbx_sl Hbb_sz Hbb_sl
  have hown_T :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_arg_llbc vs_in :=
    (LLBC.Iris.evalTySem_own_iff_ownVal hplain_llbc).mpr
  icases hown_T $$ Hown_x with HI_x
  irevert Hwp
  erw [cast_eq]
  dsimp only [arcNewFnOf]
  have hret_eq : (Nat × Nat) = EraseReturn (E := SpecE) (arcNewSigOf τ name).toSymbolicStub := by
    simp [EraseReturn, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      arcSpec, eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [arcNewCore, SpecE.call]
  iintro Hwp
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_arc_new_pl_body (st := st) (E := E) (b_x := b_x) (b_blk := b_blk) (retBlock := retBlock)
    (sz := τ.sizeof) (vs_x := vs_in) τ.sizeof_pos hlen_vs h_x h_blk h_ret) $$
    Hret_sz Hret_sl Hblocks
  iintro %bi Hbi_sz Hbi0 Hbi1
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
  imod (arcAlive_alloc (GF := GF)) with ⟨%γ_dead, Halive⟩
  imod (arcReg_alloc (GF := GF) (γt, bi, γ_cl, γ_dr, γ_dead, hv_x)) with ⟨%arcid, #Hreg⟩
  imod (_root_.Iris.inv_alloc (LLBC.Iris.libSyncN .@ arcid) E
      (P_arc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt bi γ_cl γ_dr γ_dead u_shr)) $$
      [Hbi0 Hbi_sz Halive Hcl_auth' Hdr_auth HI_shr] with #Hsync_inv
  · inext
    unfold P_arc_sync
    ileft
    iexists [0], [], (1 : _root_.Iris.Qp)
    isplitl []
    · ipureintro; exact ⟨by nofun, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, List.nodup_nil, rfl⟩
    rw [show (([0].length : Nat) : Int) = 1 from rfl]
    rw [show (∅ : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)) = derefsToMap [] from rfl]
    iframe Hbi0 Hbi_sz Halive Hcl_auth' Hdr_auth
    isplitl []
    · iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    · erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; iexact HI_shr
  ihave #Hctx : ArcCtx (GF := GF) τ arcid hv_x $$ []
  · unfold ArcCtx
    iexists γt, bi, γ_cl, γ_dr, γ_dead, u_shr
    isplitl []; · ipureintro; exact hshr_plain
    iframe Hreg Hsync_inv
  imod (wpWith_arc_unpack hm'
      { domain := "arc", op := "new", args := [hv_x],
        extra := some (1, .bot τ), ret := .data (.adt "Arc" (.prod .nat .nat)) } rfl _
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = hv_x ∧ DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(ArcCtx τ res.1 hv) }
      rfl) $$ Hwp with
    ⟨%hv_spec, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %(arcid, 0) Hctx
  imod Hpost with HΨ
  imodintro
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hplain_ret : OwnPlainValTy (.adt (arcSpec τ))
      (.adt (arcSpec τ) (.prod (.nat arcid) (.nat 0)) (.nat bi) [.ptr ⟨bi, 0⟩])
      (.adt "Arc" (.prod (.nat arcid) (.nat 0))) :=
    OwnPlainValTy.adt (s := arcSpec τ) (mv := .prod (.nat arcid) (.nat 0))
      (ownAux := .nat bi) (vs := [.ptr ⟨bi, 0⟩]) (by constructor <;> constructor) rfl
  have htm_ret : TyMatchesLLBC i.fd.retTy
      (.adt (arcSpec τ) (.prod (.nat arcid) (.nat 0)) (.nat bi) [.ptr ⟨bi, 0⟩])
      (.adt "Arc" (.prod (.nat arcid) (.nat 0))) := by
    rw [hi_fd]
    exact .plain
      (by simpa [arcNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
        arcSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows,
        toSymbolicTy_hasBorrows] using hnb)
      hplain_ret
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    dsimp only [arcNewSigOf, LLBC.FunSig.toSymbolicStub]
    simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
    have h1 : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false :=
      arcSpec_hasMutBorrows τ hnb
    have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
      hasMutBorrows_eq_false_of_hasBorrows_false hnb
    rw [h1, h2]
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    dsimp only [arcNewSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
    simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
    rw [LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hnb,
      arcSpec_hasBorrows_eq, hnb]
    rfl
  have hlen_vs' : ([PL.Cell.ptr ⟨bi, 0⟩] : PL.PLVal).length = i.fd.retTy.sizeof := by
    rw [hi_fd]; rfl
  have hv_sz' : (LLBC.Val.adt (arcSpec τ) (.prod (.nat arcid) (.nat 0)) (.nat bi) [.ptr ⟨bi, 0⟩]).sizeof =
      i.fd.retTy.sizeof := by
    rw [hi_fd]; rfl
  dsimp only [arcNewSigOf] at hi_fd
  iapply (UnsafeAutomation.extern_post_plain
      (.adt (arcSpec τ) (.prod (.nat arcid) (.nat 0)) (.nat bi) [.ptr ⟨bi, 0⟩])
      (.adt "Arc" (.prod (.nat arcid) (.nat 0)))
      hno_mut hlen_vs' rfl rfl hv_sz' htm_ret (by rw [hi_fd]; rfl)) $$ [Htok0] [HΨ]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    · isplitl []; · ipureintro; rfl
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
      dsimp only [arcSemAdtEntry]
      unfold arcAdtOwn arcCloneTok
      iexists arcid, 0, γt, bi, γ_cl, γ_dr, γ_dead, hv_x
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, .inr rfl⟩
      iframe Hreg Htok0
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (arcNewSigOf τ name).toSymbolicStub rfl (arcid, 0)
    dsimp only [arcNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      arcSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, LLBC.toModelVal] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
    simp_abs_interp
    iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 2. `arc_clone` Soundness (Atomic `atomicLoad` + `cas` Spin Loop) -/

open PL.Iris in
private theorem wp_arc_clone_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ArcGpreS GF]
    {τ : LLBC.Ty} {γt_orig : LLBC.ThreadId} {bi : PL.BlockId}
    {arcid cid : Nat} {γ_cl γ_dr γ_dead : _root_.Iris.GName} {q_r : _root_.Iris.Qp}
    {u_shr : LLBC.Val} {b_ptr b_cnt b_ncnt b_cas : PL.BlockId}
    (hsub : (↑(LLBC.Iris.libSyncN .@ arcid) : CoPset) ⊆ E) :
    let loopBody : PL.Iris.Expr :=
      .seq
        (.store (.val (.val [.ptr ⟨b_cnt, 0⟩]))
          (.atomicLoad (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1)))
        (.seq
          (.store (.val (.val [.ptr ⟨b_ncnt, 0⟩]))
            (.binop .add (.load (.val (.val [.ptr ⟨b_cnt, 0⟩])) 1) (.val (.val [.lit (.int 1)]))))
          (.seq
            (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
              (.cas (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1)
                (.load (.val (.val [.ptr ⟨b_cnt, 0⟩])) 1)
                (.load (.val (.val [.ptr ⟨b_ncnt, 0⟩])) 1)))
            (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
              (.val (.eff (.brk 0))) (.val (.eff (.cont 0))))));
    ⊢@{IProp GF}
      _root_.Iris.inv (LLBC.Iris.libSyncN .@ arcid)
        (P_arc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt_orig bi γ_cl γ_dr γ_dead u_shr) -∗
      (⟨b_ptr, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
      (∃ c_cnt : PL.Cell, ⟨b_cnt, 0⟩ ↦cell c_cnt) -∗
      (∃ c_ncnt : PL.Cell, ⟨b_ncnt, 0⟩ ↦cell c_ncnt) -∗
      (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) -∗
      arcCloneTok γ_cl cid q_r -∗
      WP (PL.Iris.Expr.loop loopBody loopBody) @ st; E {{ w,
        ∃ cid_new : Nat,
          ⌜w = .val [.lit .unit]⌝ ∗
          (⟨b_ptr, 0⟩ ↦cell .ptr ⟨bi, 0⟩) ∗
          (∃ c_cnt : PL.Cell, ⟨b_cnt, 0⟩ ↦cell c_cnt) ∗
          (∃ c_ncnt : PL.Cell, ⟨b_ncnt, 0⟩ ↦cell c_ncnt) ∗
          (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) ∗
          arcCloneTok γ_cl cid q_r ∗
          arcCloneTok γ_cl cid_new 1 }} := by
  intro loopBody
  iintro #Hsync_inv Hbptr Hbcnt Hbncnt Hbcas Htok
  iloeb as IH
  icases Hbcnt with ⟨%c_cnt, Hbcnt⟩
  icases Hbncnt with ⟨%c_ncnt, Hbncnt⟩
  icases Hbcas with ⟨%c_cas, Hbcas⟩
  rw [show PL.Iris.Expr.loop loopBody loopBody =
      (PL.Iris.EctxItem.loop loopBody).fillItem loopBody from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.loop loopBody))
  dsimp only [loopBody]
  iapply PL.Iris.wp_seq
  rw [show PL.Iris.Expr.store (.val (.val [.ptr ⟨b_cnt, 0⟩]))
      (.atomicLoad (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1)) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_cnt, 0⟩]))).fillItem
        (.atomicLoad (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_cnt, 0⟩]))))
  rw [show PL.Iris.Expr.atomicLoad (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1) =
      PL.Iris.EctxItem.atomicLoadCtx.fillItem (.load (.val (.val [.ptr ⟨b_ptr, 0⟩])) 1) from rfl]
  iapply (PL.Iris.wp_bind_fillItem .atomicLoadCtx)
  pl_steps
  -- Step 1: atomic_load(ptr)
  ihave Hld :
      WP (PL.Iris.Expr.atomicLoad (.val (.val [.ptr ⟨bi, 0⟩]))) @ st; E {{ w_ld,
        (∃ c_read : Int, ⌜w_ld = .val [.lit (.int c_read)]⌝) ∗ arcCloneTok γ_cl cid q_r }} $$ [Htok]
  · iapply (_root_.Iris.wp_atomic (E1 := E) (E2 := E \ ↑(LLBC.Iris.libSyncN .@ arcid)))
    imod (_root_.Iris.inv_acc hsub) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
    irevert HP_sync; unfold P_arc_sync
    iintro (H_alive | H_freed)
    · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
      icases H_alive with ⟨%clones, %derefs, %q_rem, >⟨%hne_cl, %hnd_cl, %hnd_dr, %hsum_dr⟩,
        >Hbi0, >Hbi_sz, >Halive, >Hcl_auth, >Hdr_auth, >Hderef_toks, HI_shr⟩
      imodintro
      iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
        (addr := ⟨bi, 0⟩) (c := .lit (.int clones.length))) $$ Hbi0
      iintro !> Hbi0'
      imod Hclose_sync $$ [Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr] with -
      · inext; ileft
        iexists clones, derefs, q_rem
        isplitl []; · ipureintro; exact ⟨hne_cl, hnd_cl, hnd_dr, hsum_dr⟩
        iframe Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr
      imodintro
      isplitl []
      · iexists (clones.length : Int); ipureintro; rfl
      · iexact Htok
    · icases H_freed with ⟨_, >Hcl_emp, _⟩
      irevert Htok; unfold arcCloneTok; iintro Htok
      icases _root_.Iris.ghost_map_lookup $$ Hcl_emp Htok with %hbad
      exfalso
      change _root_.Iris.Std.PartialMap.get? (M := NatMapF) (∅ : NatMapF Unit) cid = some () at hbad
      rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
      cases hbad
  iapply _root_.Iris.wp_wand $$ Hld
  iintro %w_ld ⟨⟨%c_read, %hw_ld⟩, Htok⟩
  subst hw_ld
  pl_steps
  dsimp only [PL.PLVal.int]
  pl_steps
  -- Step 2: cas(ptr, cnt, cnt + 1)
  ihave Hcas :
      WP (PL.Iris.Expr.cas (.val (.val [.ptr ⟨bi, 0⟩]))
          (.val (.val [.lit (.int c_read)])) (.val (.val [.lit (.int (c_read + 1))]))) @ st; E {{ w_cas,
        ((∃ cid_new : Nat, ⌜w_cas = .val [PL.Cell.true]⌝ ∗ arcCloneTok γ_cl cid_new 1) ∨
          ⌜w_cas = .val [PL.Cell.false]⌝) ∗ arcCloneTok γ_cl cid q_r }} $$ [Htok]
  · iapply (_root_.Iris.wp_atomic (E1 := E) (E2 := E \ ↑(LLBC.Iris.libSyncN .@ arcid)))
    imod (_root_.Iris.inv_acc hsub) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
    irevert HP_sync; unfold P_arc_sync
    iintro (H_alive | H_freed)
    · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
      icases H_alive with ⟨%clones2, %derefs2, %q_rem2, >⟨%hne_cl2, %hnd_cl2, %hnd_dr2, %hsum_dr2⟩,
        >Hbi0, >Hbi_sz, >Halive, >Hcl_auth, >Hdr_auth, >Hderef_toks, HI_shr⟩
      by_cases hcas : (clones2.length : Int) = c_read
      · let cid_new : Nat := freshNatKey clones2
        have hnot_mem : cid_new ∉ clones2 := freshNatKey_not_mem clones2
        have hnone_new : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
            (clonesToMap clones2) cid_new = none := by
          cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (clonesToMap clones2) cid_new with
          | none => rfl
          | some u => cases u; exact absurd ((clonesToMap_get?_iff clones2 cid_new).mp h) hnot_mem
        imod (_root_.Iris.ghost_map_insert (GF := GF) (K := Nat) (V := Unit) (H := NatMapF)
            cid_new () hnone_new (γ := γ_cl) (m := clonesToMap clones2)) $$
          Hcl_auth with ⟨Hcl_auth', Htok_new⟩
        have hmap_new : _root_.Iris.Std.PartialMap.insert (M := NatMapF) (clonesToMap clones2) cid_new () =
            clonesToMap (cid_new :: clones2) := rfl
        irevert Hcl_auth'; rw [hmap_new]; iintro Hcl_auth'
        have hlen_new : c_read + 1 = ((cid_new :: clones2).length : Int) := by
          simp [List.length_cons, hcas]
        imodintro
        iapply (PL.Iris.wp_cas_eq (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
          (addr := ⟨bi, 0⟩) (c := .lit (.int clones2.length))
          (c_exp := .lit (.int c_read)) (c_des := .lit (.int (c_read + 1))) (by rw [hcas])) $$ Hbi0
        iintro !> Hbi0'
        irevert Hbi0'; rw [hlen_new]; iintro Hbi0'
        imod Hclose_sync $$ [Hbi0' Hbi_sz Halive Hcl_auth' Hdr_auth Hderef_toks HI_shr] with -
        · inext; ileft
          iexists (cid_new :: clones2), derefs2, q_rem2
          isplitl []
          · ipureintro
            exact ⟨by nofun, List.nodup_cons.mpr ⟨hnot_mem, hnd_cl2⟩, hnd_dr2, hsum_dr2⟩
          iframe Hbi0' Hbi_sz Halive Hcl_auth' Hdr_auth Hderef_toks HI_shr
        imodintro
        isplitl [Htok_new]
        · ileft
          iexists cid_new
          isplitl []; · ipureintro; rfl
          unfold arcCloneTok; iexact Htok_new
        · iexact Htok
      · have hne_cell : PL.Cell.lit (.int clones2.length) ≠ PL.Cell.lit (.int c_read) := by
          intro h; injection h with hl; exact hcas (by injection hl)
        imodintro
        iapply (PL.Iris.wp_cas_ne (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
          (addr := ⟨bi, 0⟩) (c := .lit (.int clones2.length))
          (c_exp := .lit (.int c_read)) (c_des := .lit (.int (c_read + 1))) hne_cell) $$ Hbi0
        iintro !> Hbi0'
        imod Hclose_sync $$ [Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr] with -
        · inext; ileft
          iexists clones2, derefs2, q_rem2
          isplitl []; · ipureintro; exact ⟨hne_cl2, hnd_cl2, hnd_dr2, hsum_dr2⟩
          iframe Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr
        imodintro
        isplitl []
        · iright; ipureintro; rfl
        · iexact Htok
    · icases H_freed with ⟨_, >Hcl_emp, _⟩
      irevert Htok; unfold arcCloneTok; iintro Htok
      icases _root_.Iris.ghost_map_lookup $$ Hcl_emp Htok with %hbad
      exfalso
      change _root_.Iris.Std.PartialMap.get? (M := NatMapF) (∅ : NatMapF Unit) cid = some () at hbad
      rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
      cases hbad
  iapply _root_.Iris.wp_wand $$ Hcas
  iintro %w_cas ⟨(⟨%cid_new, %hw_cas, Htok_new⟩ | %hw_cas), Htok⟩
  · subst hw_cas
    pl_steps
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists cid_new
    isplitl []; · ipureintro; rfl
    iframe Hbptr
    isplitl [Hbcnt]; · iexists (.lit (.int c_read)); iexact Hbcnt
    isplitl [Hbncnt]; · iexists (.lit (.int (c_read + 1))); iexact Hbncnt
    isplitl [Hbcas]; · iexists PL.Cell.true; iexact Hbcas
    iframe Htok Htok_new
  · subst hw_cas
    pl_steps
    iapply PL.Iris.wp_loop_cont_zero
    iintro !>
    iapply IH $$ Hbptr [Hbcnt] [Hbncnt] [Hbcas] Htok
    · iexists (.lit (.int c_read)); iexact Hbcnt
    · iexists (.lit (.int (c_read + 1))); iexact Hbncnt
    · iexists PL.Cell.false; iexact Hbcas

theorem arcClone_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty)
    {name : String} (hfind_sem : lp.fnEnv name = some (arcCloneExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasArcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasArcMagicSpecs MSpecs →
    ∀ (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false := by rfl),
      ExternFnBodySound st MSpecs lp (arcCloneExternOf τ name) := by
  intro _ harc_adt hm hnb
  refine externFnBodySound_unary_shr' (ef := arcCloneExternOf τ name)
    (fLean := arcCloneFnOf τ name) hfind_sem rfl rfl rfl ?_
    (hnb_in := by dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]; rw [arcSpec_hasBorrows_eq]; exact hnb)
  intro instGS γt E hsub i _ hi_fd x ℓ_pl F_in q v_in a _ hv_in_llbc hhvs_eq hx_shr
    hshr_plain hv_sz calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasArcMagicSpecs MSpecs := hasArcMagicSpecs_of_gs_eq rfl hm
  obtain ⟨b_ptr, b_cnt, b_ncnt, b_cas, rfl⟩ : ∃ b0 b1 b2 b3, localBlocks' = [b0, b1, b2, b3] := by
    rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
      simp_all [arcCloneExternOf, ExternFun.ofFnLean, arcClonePLDeclOf]
  unpack_callee_frame
  let arcid : Nat := x.1
  let cid : Nat := x.2
  dsimp only [toSymbolicTy] at hshr_plain
  cases hshr_plain with
  | @adt s_r mv_r aux_r hmv_r =>
    have hm_eq : LLBC.toModelVal (arcSpec τ).model x = .prod (.nat arcid) (.nat cid) := rfl
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc
    irevert Hloc
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbp_sz, Hbp_sl, Hbc_sz, Hbc_sl, Hbn_sz, Hbn_sl, Hbcas_sz, Hbcas_sl, _⟩
    iclear Hprog Hall
    irevert Hshr_cells; rw [hm_eq]
    unfold LLBC.Iris.shrValCells
    erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
    dsimp only [arcSemAdtEntry]
    unfold arcAdtShr
    iintro ⟨%arcid', %cid', %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv_eq, %hshr_eq, %hguard⟩, Ha_r, #Hreg, Htok_cid⟩
    injection hmv_eq with harcid_eq hcid_eq
    injection harcid_eq with harcid_eq; injection hcid_eq with hcid_eq
    subst harcid_eq hcid_eq
    irevert Hwp
    erw [cast_eq]
    dsimp only [arcCloneFnOf]
    simp only [arcCloneSig_noMut τ hnb name, ↓reduceDIte]
    have hret_eq : (Nat × Nat) = EraseReturn (E := SpecE) (arcCloneSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, arcCloneSig_noMut τ hnb name]
      simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy, arcSpec, eraseTy,
        LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [arcCloneCore, SpecE.call]
    iintro Hwp
    unfold LLBC.Iris.LWP
    iintro Hth
    iapply _root_.Iris.fupd_wp
    imod (wpWith_arc_unpack hm'
        { domain := "arc", op := "clone", args := [.adt "Arc" (.prod (.nat arcid) (.nat cid))],
          extra := some (1, .bot τ), ret := .data (.adt "Arc" (.prod .nat .nat)) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
            ArcCtx τ arcid hv),
          Post := fun hv res => iprop(⌜res.1 = arcid⌝ ∗ ArcCtx τ arcid hv) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨_, #Hctx⟩, Hpost⟩
    ihave #Hctx_cp := Hctx
    irevert Hctx
    unfold ArcCtx
    iintro ⟨%γt_orig', %bi', %γ_cl', %γ_dr', %γ_dead', %u_shr', %hshr_plain', #Hreg', #Hsync_inv⟩
    icases arcReg_agree $$ Hreg Hreg' with %hinfo_eq
    rcases hinfo_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    imodintro
    icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a)).mp $$ Hbr_sl with Hbr_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_ptr, 0⟩ (.own 1) .bot).mp $$ Hbp_sl with Hbp_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cnt, 0⟩ (.own 1) .bot).mp $$ Hbc_sl with Hbc_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_ncnt, 0⟩ (.own 1) .bot).mp $$ Hbn_sl with Hbn_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    have hsub_sync : (↑(LLBC.Iris.libSyncN .@ arcid) : CoPset) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_arcid_sub_syncN arcid) hsub
    have hfill_cw : ∀ e',
        PL.Iris.Expr.callWrap [b_r, b_ptr, b_cnt, b_ncnt, b_cas] retBlock 1 e' =
        (PL.Iris.EctxItem.callWrap [b_r, b_ptr, b_cnt, b_ncnt, b_cas] retBlock 1).fillItem e' :=
      fun _ => rfl
    rw [hfill_cw]
    iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_r, b_ptr, b_cnt, b_ncnt, b_cas] retBlock 1))
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_r, h_ptr, h_cnt, h_ncnt, h_cas_ok, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    pl_step; pl_step; pl_step; pl_step; pl_step
    iintro !>
    iapply PL.Iris.wp_seq
    ihave Hloop := wp_arc_clone_loop (τ := τ) (st := st) (E := E) hsub_sync
      $$ Hsync_inv Hbp_c [Hbc_c] [Hbn_c] [Hbcas_c] Htok_cid
    · iexists PL.Cell.bot; iexact Hbc_c
    · iexists PL.Cell.bot; iexact Hbn_c
    · iexists PL.Cell.bot; iexact Hbcas_c
    iapply _root_.Iris.wp_wand $$ Hloop
    iintro %w_loop ⟨%cid_new, %hw_loop, Hbp_c, ⟨%c_cnt, Hbc_c⟩, ⟨%c_ncnt, Hbn_c⟩, ⟨%c_cas, Hbcas_c⟩,
      Htok_cid, Htok_new⟩
    subst hw_loop
    dsimp only
    pl_steps
    iframe Hth
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]; exact arcCloneSig_noMut τ hnb name
    have hno_proj : i.fd.hasProjSig = Bool.false := by
      rw [hi_fd]
      dsimp only [arcCloneSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
      simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
      dsimp only [LLBCSharp.Ty.hasBorrows]
      rw [arcSpec_hasBorrows_eq, hnb]
      rfl
    have hlen_vs' : ([PL.Cell.ptr ⟨bi, 0⟩] : PL.PLVal).length = i.fd.retTy.sizeof := by
      rw [hi_fd]; rfl
    have hv_sz' : (LLBC.Val.adt (arcSpec τ) (.prod (.nat arcid) (.nat cid_new)) (.nat bi) [.ptr ⟨bi, 0⟩]).sizeof =
        i.fd.retTy.sizeof := by
      rw [hi_fd]; rfl
    have hplain_ret : OwnPlainValTy (.adt (arcSpec τ))
        (.adt (arcSpec τ) (.prod (.nat arcid) (.nat cid_new)) (.nat bi) [.ptr ⟨bi, 0⟩])
        (.adt "Arc" (.prod (.nat arcid) (.nat cid_new))) :=
      OwnPlainValTy.adt (s := arcSpec τ) (mv := .prod (.nat arcid) (.nat cid_new))
        (ownAux := .nat bi) (vs := [.ptr ⟨bi, 0⟩]) (by constructor <;> constructor) rfl
    have htm_ret : TyMatchesLLBC i.fd.retTy
        (.adt (arcSpec τ) (.prod (.nat arcid) (.nat cid_new)) (.nat bi) [.ptr ⟨bi, 0⟩])
        (.adt "Arc" (.prod (.nat arcid) (.nat cid_new))) := by
      rw [hi_fd]
      exact .plain
        (by simpa [arcCloneSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
          arcSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows,
          toSymbolicTy_hasBorrows] using hnb)
        hplain_ret
    dsimp only [arcCloneSigOf] at hi_fd
    iapply (UnsafeAutomation.extern_post_plain
        (.adt (arcSpec τ) (.prod (.nat arcid) (.nat cid_new)) (.nat bi) [.ptr ⟨bi, 0⟩])
        (.adt "Arc" (.prod (.nat arcid) (.nat cid_new)))
        hno_mut hlen_vs' rfl rfl hv_sz' htm_ret (by rw [hi_fd]; rfl)) $$ [Htok_new] [Hpost]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      · isplitl []; · ipureintro; rfl
        erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
        dsimp only [arcSemAdtEntry]
        unfold arcAdtOwn arcCloneTok
        iexists arcid, cid_new, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
        isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, hguard⟩
        iframe Hreg Htok_new
    · ispecialize Hpost $$ %(arcid, cid_new) []
      · isplitl []; · ipureintro; rfl
        · iexact Hctx_cp
      imod Hpost with HΨ
      imodintro
      have hwrap := wrapReturnData_eq_of_noMut (E := SpecE)
        (arcCloneSigOf τ name).toSymbolicStub (arcCloneSig_noMut τ hnb name) (arcid, cid_new)
      dsimp only [arcCloneSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
        arcSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, LLBC.toModelVal] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
      simp_abs_interp
      iapply BigSepL.bigSepL_singleton.mpr
      dsimp only [Prod.fst, Prod.snd]
      simp only [beq_self_eq_true, ↓reduceIte, List.map]
      rw [hm_eq]
      iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in
        (.adtShr (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_r)) $$ Haddr
      iapply Hrem
      unfold LLBC.Iris.shrLoanTok
      iexists a
      isplitl []; · iexact Haddr
      unfold LLBC.Iris.shrValCells
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
      dsimp only [arcSemAdtEntry]
      unfold arcAdtShr arcCloneTok
      iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
      isplitl []; · ipureintro; exact ⟨rfl, hshr_eq, hguard⟩
      iframe Ha_r Hreg Htok_cid

/-! #### 3. `arc_deref` Soundness (`emitBack := false`) -/

open PL.Iris in
private theorem wp_arc_deref_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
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
  iapply Hcont $$ Ha_r Hbr_c Hret_c Hbr_sz

open PL.Iris in
private theorem wp_arc_deref_atomic_ret {hlc : HasLC} {st : Stuckness} {E1 E2 : CoPset}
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
private theorem arc_deref_absInterp {hlc : HasLC} {GF : BundledGFunctors}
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

theorem arcDeref_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (arcDerefExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasArcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasArcMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (arcDerefExternOf τ hnb name) := by
  intro _ harc_adt hm
  refine externFnBodySound_unary_shr' (ef := arcDerefExternOf τ hnb name)
    (fLean := arcDerefFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
    (hnb_in := by dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]; rw [arcSpec_hasBorrows_eq]; exact hnb)
  intro instGS γt E hsub i _ hi_fd x ℓ_pl F_in q_r v_in a _ hv_in_llbc hhvs_eq hx_shr
    hshr_plain hv_sz calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasArcMagicSpecs MSpecs := hasArcMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  let arcid : Nat := x.1
  let cid : Nat := x.2
  dsimp only [toSymbolicTy] at hshr_plain
  cases hshr_plain with
  | @adt s_r mv_r aux_r hmv_r =>
    have hm_eq : LLBC.toModelVal (arcSpec τ).model x = .prod (.nat arcid) (.nat cid) := rfl
    iintro #Hprog #Hall #Haddr Hshr_cells Hrem_r Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl _
    iclear Hprog Hall
    icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a)).mp $$ Hbr_sl with Hbr_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    irevert Hshr_cells; rw [hm_eq]
    unfold LLBC.Iris.shrValCells
    erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
    dsimp only [arcSemAdtEntry]
    unfold arcAdtShr
    iintro ⟨%arcid', %cid', %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv_eq, %hshr_eq, %hguard⟩, Ha_r, #Hreg, Htok_cid⟩
    injection hmv_eq with harcid_eq hcid_eq
    injection harcid_eq with harcid_eq; injection hcid_eq with hcid_eq
    subst harcid_eq hcid_eq
    irevert Hwp
    erw [cast_eq]
    dsimp only [arcDerefFnOf]
    have hret_eq : eraseTy (toSymbolicTy τ) = EraseReturn (E := SpecE) (arcDerefSigOf τ name).toSymbolicStub := by
      rw [EraseReturn, arcDerefSig_noMut τ hnb name]
      simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [arcDerefCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    unfold LLBC.Iris.LWP
    iintro Hth
    iapply _root_.Iris.fupd_wp
    imod (wpWith_arc_unpack hm'
        { domain := "arc", op := "deref", args := [.adt "Arc" (.prod (.nat arcid) (.nat cid))],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ ArcCtx τ arcid hv),
          Post := fun hv res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) }
        rfl) $$ Hwp with
      ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, #Hctx⟩, Hpost⟩
    irevert Hctx
    unfold ArcCtx
    iintro ⟨%γt_orig', %bi', %γ_cl', %γ_dr', %γ_dead', %u_shr, %hshr_plain, #Hreg', #Hsync_inv⟩
    icases arcReg_agree $$ Hreg Hreg' with %hinfo_eq
    rcases hinfo_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    imodintro
    -- Execute `PL` body up to `callWrap_ret`
    iapply (wp_arc_deref_pl_body (st := st) (E := E) h_r h_ret) $$
      Ha_r Hbr_c Hret_c Hbr_sz
    iintro Ha_r Hbr_c Hret_c Hbr_sz
    -- Open `inv (libSyncN .@ arcid)` around atomic `callWrap_ret` to strip `▷` from `P_arc_sync`!
    have hsub_sync : (↑(LLBC.Iris.libSyncN .@ arcid) : CoPset) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_arcid_sub_syncN arcid) hsub
    iapply (wp_arc_deref_atomic_ret (st := st) (E1 := E) (E2 := E \ ↑(LLBC.Iris.libSyncN .@ arcid)))
    imod (_root_.Iris.inv_acc hsub_sync) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
    imodintro
    iframe Hbr_sz Hbr_c Hret_sz Hret_c
    · iintro !>
      irevert HP_sync; unfold P_arc_sync
      iintro (H_alive | H_freed)
      · icases H_alive with ⟨%clones, %derefs, %q_rem, ⟨%hne_cl, %hnd_cl, %hnd_dr, %hsum_dr⟩,
          Hbi0, Hbi_sz, Halive, Hcl_auth, Hdr_auth, Hderef_toks, HI_shr⟩
        -- Split `arcCloneTok γ_cl cid q_r` and `I_T.shr γt_orig q_rem ⟨bi, 1⟩ u_shr`
        isplit_half Htok_cid with Htok_keep Htok_inv
        irevert HI_shr; erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]
        rw [← _root_.Iris.Qp.half_add_half q_rem]; iintro HI_shr
        icases ((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt_orig ⟨bi, 1⟩ u_shr).fractional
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
        imod Hclose_sync $$ [Hbi0 Hbi_sz Halive Hcl_auth Hdr_auth' Hderef_toks Htok_inv HI_shr_keep] with -
        · inext
          ileft
          iexists clones, ((did, q_rem.half, cid, q_r.half) :: derefs), q_rem.half
          isplitl []; · ipureintro; exact ⟨hne_cl, hnd_cl, hnd_dr', hsum_dr'⟩
          iframe Hbi0 Hbi_sz Halive Hcl_auth Hdr_auth' HI_shr_keep
          rw [BigSepL.bigSepL_cons.to_eq]
          iframe Htok_inv Hderef_toks
        -- Transport `I_T.shr γt_orig q_rem.half → I_T.shr γt q_rem.half`
        ihave HI_shr_out_t : (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt
            q_rem.half ⟨bi, 1⟩ u_shr $$ [HI_shr_out]
        · erw [show lp.adtEnv = LLBC.Iris.LLBCGS.adtEnv from rfl]
          iapply (arc_shr_transport (hlc := hlc) (GF := GF)
            (hguard := by rcases hguard with h | h; exact .inl h; exact .inr (.inr h))
            hshr_plain)
          erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]
          iexact HI_shr_out
        -- Mint loan address `ℓ_out` for `&'0 T`
        imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, 1⟩) with ⟨%ℓ_out, #Haddr_out⟩
        ihave Hshr_cells_out : LLBC.Iris.shrValCells (GF := GF) γt q_rem.half ⟨bi, 1⟩ u_shr $$ [HI_shr_out_t]
        · irevert HI_shr_out_t
          erw [show lp.adtEnv = LLBC.Iris.LLBCGS.adtEnv from rfl]
          iintro HI_shr_out_t
          iapply (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mp
          iexact HI_shr_out_t
        let F_out : PosFrac := PosFrac.const q_rem.half
        ihave Hshr_loan_out : shrLoanTokFrac (GF := GF) γt ℓ_out F_out.toShrFrac u_shr $$ [Hshr_cells_out]
        · rw [PosFrac.const_toShrFrac]
          iapply (shrLoanTokFrac_const_equiv γt ℓ_out q_rem.half u_shr).mpr
          unfold LLBC.Iris.shrLoanTok
          iexists ⟨bi, 1⟩
          iframe Haddr_out Hshr_cells_out
        -- Build `Hreclaim` for `'0`'s `ConcreteAbsInterpG` (0 steps, no `LLBCThread`)
        have h_reclaim :
            (arcReg (GF := GF) arcid (γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in) ∗
             (ℓ_out ↦addr ⟨bi, 1⟩) ∗
             (ℓ_pl ↦addr a) ∗
             _root_.Iris.inv (LLBC.Iris.libSyncN .@ arcid)
               (P_arc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt_orig bi γ_cl γ_dr γ_dead u_shr) ∗
             arcDerefTok (GF := GF) γ_dr did (q_rem.half, cid, q_r.half) ∗
             (a ↦cell{.own q_r} .ptr ⟨bi, 0⟩) ∗
             arcCloneTok γ_cl cid q_r.half ∗
             (LLBC.Iris.shrLoanTok γt ℓ_pl q_r (.adtShr (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_r) -∗
               shrLoanTokFrac γt ℓ_pl F_in.toShrFrac (.adtShr (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_r))) ⊢@{IProp GF}
              rawShrTokBag γt [(ℓ_out, F_out.toShrFrac, u_shr)] ={E}=∗
                rawShrTokBag γt [(ℓ_pl, F_in.toShrFrac,
                  (.adtShr (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_r))] := by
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
          icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mpr $$ Hshr_out_cells with HI_out_ret_t
          -- Transport back `I_T.shr γt q_rem.half → I_T.shr γt_orig q_rem.half`
          ihave HI_out_ret : (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt_orig
              q_rem.half ⟨bi, 1⟩ u_shr $$ [HI_out_ret_t]
          · erw [show lp.adtEnv = LLBC.Iris.LLBCGS.adtEnv from rfl]
            iapply (arc_shr_transport (hlc := hlc) (GF := GF)
              (hguard := by rcases hguard with h | h; exact .inl h; exact .inr (.inl h))
              hshr_plain)
            erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]
            iexact HI_out_ret_t
          -- Open `inv (libSyncN .@ arcid)` in 0 steps without `LLBCThread`!
          imod (_root_.Iris.inv_acc hsub_sync) $$ Hsync_inv_in with ⟨HP_sync2, Hclose_sync2⟩
          irevert HP_sync2; unfold P_arc_sync
          iintro (H_alive2 | H_freed2)
          · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
            icases H_alive2 with ⟨%clones2, H_alive2⟩
            icases H_alive2 with ⟨%derefs2, H_alive2⟩
            icases H_alive2 with ⟨%q_rem2, H_alive2⟩
            icases H_alive2 with ⟨>⟨%hne_cl2, %hnd_cl2, %hnd2, %hsum2⟩,
              Hbi0_2, Hbi_sz2, Halive2, Hcl_auth2, >Hdr_auth2, >Htoks2, HI_shr2⟩
            irevert Hdtok; unfold arcDerefTok; iintro Hdtok
            icases _root_.Iris.ghost_map_lookup $$ Hdr_auth2 Hdtok with %hlook_dr2
            have hmem_dr2 : (did, q_rem.half, cid, q_r.half) ∈ derefs2 :=
              (derefsToMap_get?_iff derefs2 hnd2 did _).mp hlook_dr2
            imod (_root_.Iris.ghost_map_delete did (q_rem.half, cid, q_r.half)) $$
                Hdr_auth2 Hdtok with Hdr_auth2'
            irevert Hdr_auth2'; rw [derefsToMap_delete_eq derefs2 hnd2 did]; iintro Hdr_auth2'
            icases bigSepL_derefs_extract γ_cl derefs2 hnd2 hmem_dr2 $$ Htoks2 with
              ⟨Htok_ret, Htoks2'⟩
            -- Merge `▷ I_T.shr γt_orig q_rem2` and `I_T.shr γt_orig q_rem.half` UNDER `▷`!
            ihave HI_shr2_lat :
                ▷ (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt_orig
                  (q_rem2 + q_rem.half) ⟨bi, 1⟩ u_shr $$ [HI_shr2 HI_out_ret]
            · ihave H_both : (▷ (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt_orig
                    q_rem2 ⟨bi, 1⟩ u_shr ∗
                  ▷ (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt_orig
                    q_rem.half ⟨bi, 1⟩ u_shr) $$ [HI_shr2 HI_out_ret]
              · iframe HI_shr2
                inext; iexact HI_out_ret
              icases _root_.Iris.BI.later_sep.mpr $$ H_both with H_lat_pair
              iapply (_root_.Iris.BI.later_mono
                (((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt_orig ⟨bi, 1⟩ u_shr).fractional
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
            imod Hclose_sync2 $$ [Hbi0_2 Hbi_sz2 Halive2 Hcl_auth2 Hdr_auth2' Htoks2' HI_shr2_lat] with -
            · iapply (_root_.Iris.BI.later_mono _root_.Iris.BI.or_intro_l)
              iapply _root_.Iris.BI.later_exists_mp
              iexists clones2
              iapply _root_.Iris.BI.later_exists_mp
              iexists (derefs2.filter (fun p => p.1 != did))
              iapply _root_.Iris.BI.later_exists_mp
              iexists (q_rem2 + q_rem.half)
              repeat iapply _root_.Iris.BI.later_sep.mpr
              isplitl []
              · inext; ipureintro; exact ⟨hne_cl2, hnd_cl2, nodup_map_fst_filter_deref derefs2 did hnd2, hsum2'⟩
              iframe Hbi0_2 Hbi_sz2 Halive2 Hcl_auth2
              isplitl [Hdr_auth2']; · inext; iexact Hdr_auth2'
              isplitl [Htoks2']; · inext; iexact Htoks2'
              · erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; iexact HI_shr2_lat
            icombine_half Htok_keep_in Htok_ret as Htok_full
            imodintro
            isplitl [Ha_r_in Htok_full Hrem_in]
            · iexists a
              isplitl [Ha_r_in Htok_full Hrem_in]
              · iapply Hrem_in
                unfold LLBC.Iris.shrLoanTok LLBC.Iris.shrValCells
                erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
                dsimp only [arcSemAdtEntry]
                iexists a
                isplitl []; · iexact Haddr_in
                unfold arcAdtShr
                iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
                isplitl []; · ipureintro; exact ⟨rfl, hshr_eq, hguard⟩
                iframe Ha_r_in Hreg_in Htok_full
              · iexact Haddr_in
            · ipureintro; trivial
          · icases H_freed2 with ⟨_, _, >Hdr_emp⟩
            irevert Hdtok; unfold arcDerefTok; iintro Hdtok
            icases _root_.Iris.ghost_map_lookup $$ Hdr_emp Hdtok with %hbad
            exfalso
            change _root_.Iris.Std.PartialMap.get? (M := NatMapF)
              (∅ : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)) did =
              some _ at hbad
            rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
            cases hbad
        ihave Hreclaim :
            rawShrTokBag γt [(ℓ_out, F_out.toShrFrac, u_shr)] ={E}=∗
              rawShrTokBag γt [(ℓ_pl, F_in.toShrFrac,
                (.adtShr (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_r))] $$
            [Hderef_tok Ha_r Htok_keep Hrem_r]
        · iapply h_reclaim
          unfold arcDerefTok P_arc_sync LLBC.Iris.shrLoanTok LLBC.Iris.shrValCells
          erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
          dsimp only [arcSemAdtEntry]
          unfold arcAdtShr
          iframe Hreg Haddr_out Haddr Hsync_inv Hderef_tok Ha_r Htok_keep Hrem_r
        imodintro
        iframe Hth
        have hno_mut : i.fd.hasMutSignature = Bool.false := by
          rw [hi_fd]; exact arcDerefSig_noMut τ hnb name
        have hno_proj : i.fd.hasProjSig = Bool.false := by
          rw [hi_fd]
          dsimp only [arcDerefSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
          simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
          dsimp only [LLBCSharp.Ty.hasBorrows]
          rw [arcSpec_hasBorrows_eq, hnb]
          rfl
        unfold funSpecPost
        simp only [hno_mut, hno_proj, Bool.false_eq_true, ↓reduceIte]
        rw [hi_fd, hv_in_llbc, hx_shr]
        dsimp only [arcDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
        iexists (.borrowShr ℓ_out), hv_in, [], [(0, ℓ_out, F_out, u_shr)]
        isplitl []
        · ipureintro
          refine ⟨rfl, rfl, rfl, rfl, .shr hnb, rfl, ?_⟩
          refine List.Forall₂.cons ⟨rfl, rfl, ?_⟩ .nil
          dsimp only
          simp only [hnb, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hshr_sym, hshr_sym.sizeof_eq⟩
        isplitl []
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplitl []
          · iexists ⟨bi, 1⟩
            iframe Haddr_out; ipureintro; rfl
          · ipureintro; trivial
        isplitl [Hshr_loan_out]
        · dsimp only [List.map, rawShrTokBag, rawShrTok]
          isplitl [Hshr_loan_out]
          · iexists ⟨bi, 1⟩
            iframe Hshr_loan_out Haddr_out
          · ipureintro; trivial
        isplitl [HΨ]
        · imodintro
          have hwrap := wrapReturnData_eq_of_noMut (E := SpecE)
            (arcDerefSigOf τ name).toSymbolicStub (arcDerefSig_noMut τ hnb name)
            (dataToEraseTy (toSymbolicTy τ) z_out)
          dsimp only [arcDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
          rw [LLBCSharp.toDataVal_ref_eq, toDataVal_dataToEraseTy, hz_out] at hwrap
          irevert HΨ; erw [hwrap]; iintro $
        dsimp only [List.zip, List.map, List.zipWith_cons_cons, List.zipWith_nil_left]
        iapply BigSepL.bigSepL_singleton.mpr
        dsimp only [Prod.fst, Prod.snd]
        rw [show LLBC.toModelVal (arcSpec τ).model x = .prod (.nat arcid) (.nat cid) from hm_eq]
        simp only [toSymbolicTy, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          llbcLoansAt, shrTokAt, List.filter, beq_self_eq_true, List.map, Bool.not_false]
        iapply (arc_deref_absInterp γt E ℓ_out F_out u_shr ℓ_pl F_in
          (.adtShr (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_r)) $$ Hreclaim
      · -- `P_arc_sync` is `Freed`: refute directly via `arcCloneTok γ_cl cid q_r` + `γ_cl ↪●MAP ∅`!
        icases H_freed with ⟨_, Hcl_emp, _⟩
        irevert Htok_cid; unfold arcCloneTok; iintro Htok_cid
        icases _root_.Iris.ghost_map_lookup $$ Hcl_emp Htok_cid with %hbad
        exfalso
        change _root_.Iris.Std.PartialMap.get? (M := NatMapF) (∅ : NatMapF Unit) cid = some () at hbad
        rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
        cases hbad

/-! #### 4. `arc_drop` Soundness (Atomic `atomicLoad` + `cas` Spin Loop, `unshare` + `free` at `1 → 0`) -/

open PL.Iris in
private theorem wp_arc_drop_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ArcGpreS GF]
    {τ : LLBC.Ty} {γt_orig : LLBC.ThreadId} {bi : PL.BlockId}
    {arcid cid : Nat} {γ_cl γ_dr γ_dead : _root_.Iris.GName}
    {u_shr : LLBC.Val} {b_a b_cnt b_ncnt b_cas : PL.BlockId}
    (hsub : (↑(LLBC.Iris.libSyncN .@ arcid) : CoPset) ⊆ E) :
    let loopBody : PL.Iris.Expr :=
      .seq
        (.store (.val (.val [.ptr ⟨b_cnt, 0⟩]))
          (.atomicLoad (.load (.val (.val [.ptr ⟨b_a, 0⟩])) 1)))
        (.seq
          (.store (.val (.val [.ptr ⟨b_ncnt, 0⟩]))
            (.binop .sub (.load (.val (.val [.ptr ⟨b_cnt, 0⟩])) 1) (.val (.val [.lit (.int 1)]))))
          (.seq
            (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
              (.cas (.load (.val (.val [.ptr ⟨b_a, 0⟩])) 1)
                (.load (.val (.val [.ptr ⟨b_cnt, 0⟩])) 1)
                (.load (.val (.val [.ptr ⟨b_ncnt, 0⟩])) 1)))
            (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
              (.val (.eff (.brk 0))) (.val (.eff (.cont 0))))));
    ⊢@{IProp GF}
      _root_.Iris.inv (LLBC.Iris.libSyncN .@ arcid)
        (P_arc_sync τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt_orig bi γ_cl γ_dr γ_dead u_shr) -∗
      (⟨b_a, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
      (∃ c_cnt : PL.Cell, ⟨b_cnt, 0⟩ ↦cell c_cnt) -∗
      (∃ c_ncnt : PL.Cell, ⟨b_ncnt, 0⟩ ↦cell c_ncnt) -∗
      (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) -∗
      arcCloneTok γ_cl cid 1 -∗
      WP (PL.Iris.Expr.loop loopBody loopBody) @ st; E {{ w,
        ∃ (c_read : Int),
          ⌜w = .val [.lit .unit]⌝ ∗
          (⟨b_a, 0⟩ ↦cell .ptr ⟨bi, 0⟩) ∗
          (⟨b_cnt, 0⟩ ↦cell .lit (.int c_read)) ∗
          (∃ c_ncnt : PL.Cell, ⟨b_ncnt, 0⟩ ↦cell c_ncnt) ∗
          (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) ∗
          (if decide (c_read = 1) then
            (bi ↦sz (1 + τ.sizeof)) ∗
            (⟨bi, 0⟩ ↦cell .lit (.int 0)) ∗
            (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt_orig 1 ⟨bi, 1⟩ u_shr
          else iprop(True)) }} := by
  intro loopBody
  iintro #Hsync_inv Hba Hbcnt Hbncnt Hbcas Htok
  iloeb as IH
  icases Hbcnt with ⟨%c_cnt, Hbcnt⟩
  icases Hbncnt with ⟨%c_ncnt, Hbncnt⟩
  icases Hbcas with ⟨%c_cas, Hbcas⟩
  rw [show PL.Iris.Expr.loop loopBody loopBody =
      (PL.Iris.EctxItem.loop loopBody).fillItem loopBody from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.loop loopBody))
  dsimp only [loopBody]
  iapply PL.Iris.wp_seq
  rw [show PL.Iris.Expr.store (.val (.val [.ptr ⟨b_cnt, 0⟩]))
      (.atomicLoad (.load (.val (.val [.ptr ⟨b_a, 0⟩])) 1)) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_cnt, 0⟩]))).fillItem
        (.atomicLoad (.load (.val (.val [.ptr ⟨b_a, 0⟩])) 1)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_cnt, 0⟩]))))
  rw [show PL.Iris.Expr.atomicLoad (.load (.val (.val [.ptr ⟨b_a, 0⟩])) 1) =
      PL.Iris.EctxItem.atomicLoadCtx.fillItem (.load (.val (.val [.ptr ⟨b_a, 0⟩])) 1) from rfl]
  iapply (PL.Iris.wp_bind_fillItem .atomicLoadCtx)
  pl_steps
  -- Step 1: atomic_load(a)
  ihave Hld :
      WP (PL.Iris.Expr.atomicLoad (.val (.val [.ptr ⟨bi, 0⟩]))) @ st; E {{ w_ld,
        (∃ c_read : Int, ⌜w_ld = .val [.lit (.int c_read)]⌝) ∗ arcCloneTok γ_cl cid 1 }} $$ [Htok]
  · iapply (_root_.Iris.wp_atomic (E1 := E) (E2 := E \ ↑(LLBC.Iris.libSyncN .@ arcid)))
    imod (_root_.Iris.inv_acc hsub) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
    irevert HP_sync; unfold P_arc_sync
    iintro (H_alive | H_freed)
    · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
      icases H_alive with ⟨%clones, %derefs, %q_rem, >⟨%hne_cl, %hnd_cl, %hnd_dr, %hsum_dr⟩,
        >Hbi0, >Hbi_sz, >Halive, >Hcl_auth, >Hdr_auth, >Hderef_toks, HI_shr⟩
      imodintro
      iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
        (addr := ⟨bi, 0⟩) (c := .lit (.int clones.length))) $$ Hbi0
      iintro !> Hbi0'
      imod Hclose_sync $$ [Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr] with -
      · inext; ileft
        iexists clones, derefs, q_rem
        isplitl []; · ipureintro; exact ⟨hne_cl, hnd_cl, hnd_dr, hsum_dr⟩
        iframe Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr
      imodintro
      isplitl []
      · iexists (clones.length : Int); ipureintro; rfl
      · iexact Htok
    · icases H_freed with ⟨_, >Hcl_emp, _⟩
      irevert Htok; unfold arcCloneTok; iintro Htok
      icases _root_.Iris.ghost_map_lookup $$ Hcl_emp Htok with %hbad
      exfalso
      change _root_.Iris.Std.PartialMap.get? (M := NatMapF) (∅ : NatMapF Unit) cid = some () at hbad
      rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
      cases hbad
  iapply _root_.Iris.wp_wand $$ Hld
  iintro %w_ld ⟨⟨%c_read, %hw_ld⟩, Htok⟩
  subst hw_ld
  pl_steps
  dsimp only [PL.PLVal.int]
  pl_steps
  -- Step 2: cas(a, cnt, cnt - 1)
  ihave Hcas :
      WP (PL.Iris.Expr.cas (.val (.val [.ptr ⟨bi, 0⟩]))
          (.val (.val [.lit (.int c_read)])) (.val (.val [.lit (.int (c_read - 1))]))) @ st; E {{ w_cas,
        (⌜w_cas = .val [PL.Cell.true]⌝ ∗ ⌜c_read = 1⌝ ∗
          (bi ↦sz (1 + τ.sizeof)) ∗
          (⟨bi, 0⟩ ↦cell .lit (.int 0)) ∗
          (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt_orig 1 ⟨bi, 1⟩ u_shr) ∨
        ((⌜w_cas = .val [PL.Cell.true]⌝ ∗ ⌜c_read ≠ 1⌝) ∨
         (⌜w_cas = .val [PL.Cell.false]⌝ ∗ arcCloneTok γ_cl cid 1)) }} $$ [Htok]
  · iapply (_root_.Iris.wp_atomic (E1 := E) (E2 := E \ ↑(LLBC.Iris.libSyncN .@ arcid)))
    imod (_root_.Iris.inv_acc hsub) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
    irevert HP_sync; unfold P_arc_sync
    iintro (H_alive | H_freed)
    · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
      icases H_alive with ⟨%clones2, %derefs2, %q_rem2, >⟨%hne_cl2, %hnd_cl2, %hnd_dr2, %hsum_dr2⟩,
        >Hbi0, >Hbi_sz, >Halive, >Hcl_auth, >Hdr_auth, >Hderef_toks, HI_shr⟩
      irevert Htok; unfold arcCloneTok; iintro Htok
      icases _root_.Iris.ghost_map_lookup $$ Hcl_auth Htok with %hlook_cid
      have hmem_cid : cid ∈ clones2 := (clonesToMap_get?_iff clones2 cid).mp hlook_cid
      by_cases hcas : (clones2.length : Int) = c_read
      · by_cases hc1 : c_read = 1
        · -- Winning `1 → 0` CAS! Transition `Alive` → `Dead`, extract `Hbi_sz`, `Hbi0`, `▷ I_T.shr` (stripped by `iintro !>`)!
          have hlen1 : clones2.length = 1 := by omega
          have hclones_eq : clones2 = [cid] := by
            cases clones2 with
            | nil => cases hlen1
            | cons c cs =>
              cases cs with
              | nil =>
                simp only [List.mem_singleton] at hmem_cid
                subst hmem_cid; rfl
              | cons _ _ => simp at hlen1
          subst hclones_eq
          let m_cid : NatMapF Unit := clonesToMap [cid]
          have hderefs_nil : ⊢@{IProp GF}
              ([∗list] p ∈ derefs2, γ_cl ↪◯MAP[p.2.2.1]{_root_.Iris.DFrac.own p.2.2.2} ()) -∗
              (γ_cl ↪●MAP m_cid) -∗
              (γ_cl ↪◯MAP[cid] ()) -∗
              ⌜derefs2 = []⌝ := by
            cases derefs2 with
            | nil => iintro _ _ _; ipureintro; rfl
            | cons d rest =>
              iintro ⟨Htok_d, _⟩ Hcl_a Htok_c
              icases _root_.Iris.ghost_map_lookup $$ Hcl_a Htok_d with %hlook_d
              have hmem_d : d.2.2.1 ∈ [cid] := (clonesToMap_get?_iff [cid] d.2.2.1).mp hlook_d
              simp only [List.mem_singleton] at hmem_d
              irevert Htok_d; rw [hmem_d]; iintro Htok_d
              iexfalso
              icombine Htok_c Htok_d gives ⟨%hv, -⟩
              exact absurd (_root_.Iris.DFrac.valid_own_op hv)
                (by have := d.2.2.2.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)
          icases hderefs_nil $$ Hderef_toks Hcl_auth Htok with %hderefs_eq
          subst hderefs_eq
          simp only [qSumDerefs] at hsum_dr2
          subst hsum_dr2
          imod (_root_.Iris.ghost_map_delete cid ()) $$ Hcl_auth Htok with Hcl_auth'
          have hcl_emp : _root_.Iris.Std.PartialMap.delete (M := NatMapF) (clonesToMap [cid]) cid =
              (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) := by
            rw [clonesToMap_delete_eq]
            simp [List.filter, bne_self_eq_false, clonesToMap]
          irevert Hcl_auth'; rw [hcl_emp]; iintro Hcl_auth'
          imod arcAlive_persist $$ Halive with #Hdead
          have hc_read1 : c_read = 1 := hc1
          subst hc_read1
          imodintro
          iapply (PL.Iris.wp_cas_eq (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
            (addr := ⟨bi, 0⟩) (c := .lit (.int ([cid].length : Nat)))
            (c_exp := .lit (.int 1)) (c_des := .lit (.int (1 - 1))) rfl) $$ Hbi0
          iintro !> Hbi0'
          imod Hclose_sync $$ [Hcl_auth' Hdr_auth] with -
          · inext; iright
            iframe Hdead Hcl_auth'
            irevert Hdr_auth
            rw [show derefsToMap [] = (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)) from rfl]
            iintro Hdr_auth; iexact Hdr_auth
          imodintro
          ileft
          irevert Hbi0'; rw [show (1 - 1 : Int) = 0 from rfl]; iintro Hbi0'
          isplitl []; · ipureintro; rfl
          isplitl []; · ipureintro; rfl
          iframe Hbi_sz Hbi0' HI_shr
        · -- Winning `c_read → c_read - 1` CAS with `c_read > 1`!
          have hclones_gt1 : 1 < clones2.length := by
            cases clones2 with
            | nil => cases hmem_cid
            | cons c cs =>
              cases cs with
              | nil => simp at hcas; exact absurd hcas.symm hc1
              | cons _ _ => simp
          imod (_root_.Iris.ghost_map_delete cid ()) $$ Hcl_auth Htok with Hcl_auth'
          irevert Hcl_auth'; rw [clonesToMap_delete_eq]; iintro Hcl_auth'
          have hflt_len := length_filter_erase_nat clones2 hnd_cl2 hmem_cid
          have hflt_ne : clones2.filter (· != cid) ≠ [] := by
            intro h; rw [h, List.length_nil] at hflt_len; omega
          have hcnt_sub : (c_read - 1) = ((clones2.filter (· != cid)).length : Int) := by
            omega
          imodintro
          iapply (PL.Iris.wp_cas_eq (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
            (addr := ⟨bi, 0⟩) (c := .lit (.int clones2.length))
            (c_exp := .lit (.int c_read)) (c_des := .lit (.int (c_read - 1))) (by rw [hcas])) $$ Hbi0
          iintro !> Hbi0'
          irevert Hbi0'; rw [hcnt_sub]; iintro Hbi0'
          imod Hclose_sync $$ [Hbi0' Hbi_sz Halive Hcl_auth' Hdr_auth Hderef_toks HI_shr] with -
          · inext; ileft
            iexists (clones2.filter (· != cid)), derefs2, q_rem2
            isplitl []
            · ipureintro; exact ⟨hflt_ne, nodup_filter_nat clones2 cid hnd_cl2, hnd_dr2, hsum_dr2⟩
            iframe Hbi0' Hbi_sz Halive Hcl_auth' Hdr_auth Hderef_toks HI_shr
          imodintro
          iright; ileft
          ipureintro; exact ⟨rfl, hc1⟩
      · have hne_cell : PL.Cell.lit (.int clones2.length) ≠ PL.Cell.lit (.int c_read) := by
          intro h; injection h with hl; exact hcas (by injection hl)
        imodintro
        iapply (PL.Iris.wp_cas_ne (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
          (addr := ⟨bi, 0⟩) (c := .lit (.int clones2.length))
          (c_exp := .lit (.int c_read)) (c_des := .lit (.int (c_read - 1))) hne_cell) $$ Hbi0
        iintro !> Hbi0'
        imod Hclose_sync $$ [Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr] with -
        · inext; ileft
          iexists clones2, derefs2, q_rem2
          isplitl []; · ipureintro; exact ⟨hne_cl2, hnd_cl2, hnd_dr2, hsum_dr2⟩
          iframe Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr
        imodintro
        iright; iright
        isplitl []; · ipureintro; rfl
        iexact Htok
    · icases H_freed with ⟨_, >Hcl_emp, _⟩
      irevert Htok; unfold arcCloneTok; iintro Htok
      icases _root_.Iris.ghost_map_lookup $$ Hcl_emp Htok with %hbad
      exfalso
      change _root_.Iris.Std.PartialMap.get? (M := NatMapF) (∅ : NatMapF Unit) cid = some () at hbad
      rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
      cases hbad
  iapply _root_.Iris.wp_wand $$ Hcas
  iintro %w_cas (⟨%hw_cas, %hc1, Hbi_sz, Hbi0, HI_shr⟩ | (⟨%hw_cas, %hc_ne1⟩ | ⟨%hw_cas, Htok⟩))
  · subst hw_cas hc1
    pl_steps
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists 1
    isplitl []; · ipureintro; rfl
    iframe Hba Hbcnt
    isplitl [Hbncnt]; · iexists (.lit (.int (1 - 1))); iexact Hbncnt
    isplitl [Hbcas]; · iexists PL.Cell.true; iexact Hbcas
    simp only [_root_.decide_true, ↓reduceIte]
    iframe Hbi_sz Hbi0 HI_shr
  · subst hw_cas
    pl_steps
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists c_read
    isplitl []; · ipureintro; rfl
    iframe Hba Hbcnt
    isplitl [Hbncnt]; · iexists (.lit (.int (c_read - 1))); iexact Hbncnt
    isplitl [Hbcas]; · iexists PL.Cell.true; iexact Hbcas
    simp only [decide_eq_false hc_ne1, Bool.false_eq_true, ↓reduceIte]
    ipureintro; trivial
  · subst hw_cas
    pl_steps
    iapply PL.Iris.wp_loop_cont_zero
    iintro !>
    iapply IH $$ Hba [Hbcnt] [Hbncnt] [Hbcas] Htok
    · iexists (.lit (.int c_read)); iexact Hbcnt
    · iexists (.lit (.int (c_read - 1))); iexact Hbncnt
    · iexists PL.Cell.false; iexact Hbcas

theorem arcDrop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty)
    {name : String} (hfind_sem : lp.fnEnv name = some (arcDropExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasArcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasArcMagicSpecs MSpecs →
    ∀ (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false := by rfl),
      ExternFnBodySound st MSpecs lp (arcDropExternOf τ name) := by
  intro _ harc_adt hm _hnb
  refine externFnBodySound_unary_plain' (ef := arcDropExternOf τ name)
    (fLean := arcDropFnOf τ name) hfind_sem rfl rfl
    (by simpa [LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      arcSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows,
      toSymbolicTy_hasBorrows] using _hnb)
    rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_a localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasArcMagicSpecs MSpecs := hasArcMagicSpecs_of_gs_eq rfl hm
  obtain ⟨b_cnt, b_ncnt, b_cas, b_cond, rfl⟩ : ∃ b0 b1 b2 b3, localBlocks' = [b0, b1, b2, b3] := by
    rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
      simp_all [arcDropExternOf, ExternFun.ofFnLean, arcDropPLDeclOf]
  unpack_callee_frame
  let arcid : Nat := x.1
  let cid : Nat := x.2
  dsimp only [toSymbolicTy] at hplain_in
  cases hplain_in with
  | @adt s_a mv_a aux_a vs_a hmv_a hlen_a =>
    have hm_eq : LLBC.toModelVal (arcSpec τ).model x = .prod (.nat arcid) (.nat cid) := rfl
    iintro #Hprog #Hall Hown_a Hwp Hret_sz Hret_sl Hba_sz Hba_sl Hloc
    irevert Hloc
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbc_sz, Hbc_sl, Hbn_sz, Hbn_sl, Hbcas_sz, Hbcas_sl, Hbd_sz, Hbd_sl, _⟩
    iclear Hprog Hall
    irevert Hown_a; rw [hm_eq]; iintro Hown_a
    have hunpack_a :
        LLBC.Iris.ownVal (GF := GF) γt
          (.adt (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_a vs_a) vs_in ⊢
          ⌜vs_in = vs_a⌝ ∗ arcAdtOwn τ γt (.prod (.nat arcid) (.nat cid)) aux_a vs_a := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%h1, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact h1
      irevert Hadt
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
      dsimp only [arcSemAdtEntry]
      iintro Hadt; iexact Hadt
    icases hunpack_a $$ Hown_a with ⟨%hvs_eq, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold arcAdtOwn
    iintro ⟨%arcid', %cid', %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv_eq, %haux_eq, %hvs_a, %hguard⟩, #Hreg, Htok_cid⟩
    injection hmv_eq with harcid_eq hcid_eq
    injection harcid_eq with harcid_eq; injection hcid_eq with hcid_eq
    subst harcid_eq hcid_eq hvs_a
    icases (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)).mp $$ Hba_sl with Hba_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cnt, 0⟩ (.own 1) .bot).mp $$ Hbc_sl with Hbc_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_ncnt, 0⟩ (.own 1) .bot).mp $$ Hbn_sl with Hbn_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbd_sl with Hbd_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    irevert Hwp
    erw [cast_eq]
    dsimp only [arcDropFnOf]
    have hret_eq : Unit = EraseReturn (E := SpecE) (arcDropSigOf τ name).toSymbolicStub := by
      simp [EraseReturn, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [arcDropCore, SpecE.call]
    iintro Hwp
    unfold LLBC.Iris.LWP
    iintro Hth
    iapply _root_.Iris.fupd_wp
    imod (wpWith_arc_unpack hm'
        { domain := "arc", op := "drop", args := [.adt "Arc" (.prod (.nat arcid) (.nat cid))],
          extra := some (1, .bot τ), ret := .data .unit } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
            ArcCtx τ arcid hv),
          Post := fun _ _ => iprop(True) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨_, #Hctx⟩, Hpost⟩
    irevert Hctx
    unfold ArcCtx
    iintro ⟨%γt_orig', %bi', %γ_cl', %γ_dr', %γ_dead', %u_shr, %hshr_plain, #Hreg', #Hsync_inv⟩
    icases arcReg_agree $$ Hreg Hreg' with %hinfo_eq
    rcases hinfo_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    imod Hpost $$ %() [] with HΨ
    · ipureintro; trivial
    imodintro
    have hsub_sync : (↑(LLBC.Iris.libSyncN .@ arcid) : CoPset) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_arcid_sub_syncN arcid) hsub
    have hfill_cw : ∀ e',
        PL.Iris.Expr.callWrap [b_a, b_cnt, b_ncnt, b_cas, b_cond] retBlock 1 e' =
        (PL.Iris.EctxItem.callWrap [b_a, b_cnt, b_ncnt, b_cas, b_cond] retBlock 1).fillItem e' :=
      fun _ => rfl
    rw [hfill_cw]
    iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_a, b_cnt, b_ncnt, b_cas, b_cond] retBlock 1))
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_a, h_cnt, h_ncnt, h_cas_ok, h_cond, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    ihave Hloop := wp_arc_drop_loop (τ := τ) (st := st) (E := E) hsub_sync
      $$ Hsync_inv Hba_c [Hbc_c] [Hbn_c] [Hbcas_c] Htok_cid
    · iexists PL.Cell.bot; iexact Hbc_c
    · iexists PL.Cell.bot; iexact Hbn_c
    · iexists PL.Cell.bot; iexact Hbcas_c
    iapply _root_.Iris.wp_wand $$ Hloop
    iintro %w_loop ⟨%c_read, %hw_loop, Hba_c, Hbc_c, ⟨%c_ncnt, Hbn_c⟩, ⟨%c_cas, Hbcas_c⟩, Hlast⟩
    subst hw_loop
    dsimp only
    pl_steps
    by_cases hc1 : c_read = 1
    · subst hc1
      simp only [decide_true, ↓reduceIte]
      icases Hlast with ⟨Hbi_sz, Hbi0, HI_shr⟩
      dsimp only [PL.PLVal.int]
      pl_steps
      iapply _root_.Iris.fupd_wp
      -- Transport `I_T.shr γt_orig 1 → I_T.shr γt 1` and unshare!
      ihave HI_shr_t : (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt
          1 ⟨bi, 1⟩ u_shr $$ [HI_shr]
      · erw [show lp.adtEnv = LLBC.Iris.LLBCGS.adtEnv from rfl]
        iapply (arc_shr_transport (hlc := hlc) (GF := GF)
          (hguard := by rcases hguard with h | h; exact .inl h; exact .inr (.inr h))
          hshr_plain)
        iexact HI_shr
      imod ((LLBC.Iris.evalTySem lp.adtEnv τ).unshare hsub) $$ [HI_shr_t] with
        ⟨%v_own, %vs_T, ⟨%hrel, _, _, _⟩, Hbi1_sl, HI_own_T⟩
      · erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; iexact HI_shr_t
      icases (_root_.Iris.BI.persistent_entails_left
          ((LLBC.Iris.evalTySem lp.adtEnv τ).own_wf γt v_own vs_T)) $$ HI_own_T with
        ⟨HI_own_T, ⟨%hlen_T, _⟩⟩
      imodintro
      ihave Hbi_full_sl : (⟨bi, 0⟩ ↦slice (.lit (.int 0) :: vs_T)) $$ [Hbi0 Hbi1_sl]
      · rw [PL.Iris.pointsToSlice_cons,
          show ({ blockId := bi, offset := 0 } : PL.Addr).shift 1 = ⟨bi, 1⟩ from rfl]
        iframe Hbi0 Hbi1_sl
      have hplain_own_llbc : LLBC.OwnPlainValTyLLBC τ v_own hv_in :=
        (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel).mpr hshr_plain
      have hplain_own : OwnPlainValTy (toSymbolicTy τ) v_own hv_in :=
        OwnPlainValTy.to_llbc.mpr (by rwa [toLLBCTy_toSymbolicTy])
      have hlen_full : (PL.Cell.lit (.int 0) :: vs_T).length = 1 + τ.sizeof := by
        have hvsz : v_own.sizeof = τ.sizeof := by
          have hlen_p := hplain_own.sizeof_eq
          rwa [toSymbolicTy_sizeof_eq] at hlen_p
        simp only [List.length_cons]
        omega
      iapply _root_.Iris.twp.to_wp
      iapply (PL.Iris.twp_free hlen_full) $$ Hbi_sz Hbi_full_sl
      dsimp only
      pl_steps
      iframe Hth
      have hno_mut : i.fd.hasMutSignature = Bool.false := by
        rw [hi_fd]
        dsimp only [arcDropSigOf, LLBC.FunSig.toSymbolicStub]
        simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
          LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
        exact arcSpec_hasMutBorrows τ _hnb
      have hno_proj : i.fd.hasProjSig = Bool.false := by
        rw [hi_fd]
        dsimp only [arcDropSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
        simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
        rw [arcSpec_hasBorrows_eq, _hnb]
        rfl
      have hlen_vs' : ([PL.Cell.lit .unit] : PL.PLVal).length = i.fd.retTy.sizeof := by
        rw [hi_fd]; rfl
      have hv_sz' : (LLBC.Val.lit .unit).sizeof = i.fd.retTy.sizeof := by
        rw [hi_fd]; rfl
      have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
        rw [hi_fd]; exact .plain rfl .unit
      dsimp only [arcDropSigOf] at hi_fd
      iapply (UnsafeAutomation.extern_post_plain (.lit .unit) (.lit .unit)
          hno_mut hlen_vs' rfl rfl hv_sz' htm_ret (by rw [hi_fd]; rfl)) $$ [] [HΨ]
      · rw [show PL.Lit.unit = PL.compileLit .unit from rfl]
        iapply (ownVal_lit_intro γt .unit)
      · imodintro
        have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (arcDropSigOf τ name).toSymbolicStub rfl ()
        dsimp only [arcDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
        irevert HΨ; erw [hwrap]; iintro $
      · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
        simp_abs_interp
        iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    · simp only [decide_eq_false hc1, Bool.false_eq_true, ↓reduceIte]
      rw [show (if c_read = 1 then (1 : Int) else 0) = 0 from by simp [hc1]]
      dsimp only [PL.PLVal.int]
      pl_steps
      iframe Hth
      have hno_mut : i.fd.hasMutSignature = Bool.false := by
        rw [hi_fd]
        dsimp only [arcDropSigOf, LLBC.FunSig.toSymbolicStub]
        simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
          LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
        exact arcSpec_hasMutBorrows τ _hnb
      have hno_proj : i.fd.hasProjSig = Bool.false := by
        rw [hi_fd]
        dsimp only [arcDropSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
        simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
        rw [arcSpec_hasBorrows_eq, _hnb]
        rfl
      have hlen_vs' : ([PL.Cell.lit .unit] : PL.PLVal).length = i.fd.retTy.sizeof := by
        rw [hi_fd]; rfl
      have hv_sz' : (LLBC.Val.lit .unit).sizeof = i.fd.retTy.sizeof := by
        rw [hi_fd]; rfl
      have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
        rw [hi_fd]; exact .plain rfl .unit
      dsimp only [arcDropSigOf] at hi_fd
      iapply (UnsafeAutomation.extern_post_plain (.lit .unit) (.lit .unit)
          hno_mut hlen_vs' rfl rfl hv_sz' htm_ret (by rw [hi_fd]; rfl)) $$ [] [HΨ]
      · rw [show PL.Lit.unit = PL.compileLit .unit from rfl]
        iapply (ownVal_lit_intro γt .unit)
      · imodintro
        have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (arcDropSigOf τ name).toSymbolicStub rfl ()
        dsimp only [arcDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
        irevert HΨ; erw [hwrap]; iintro $
      · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
        simp_abs_interp
        iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 5. `arc_try_unwrap` Soundness (Single `cas(ptr, 1, 0)`) -/

private theorem eraseTyData_toSymbolicTy_eq (τ : LLBC.Ty) :
    eraseTyData (toSymbolicTy τ) = LLBC.eraseTyDataLLBC τ := by
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair _ _ ih0 ih1 => simp [toSymbolicTy, LLBC.eraseTyDataLLBC, ih0, ih1]
  | sum _ _ ih0 ih1 => simp [toSymbolicTy, LLBC.eraseTyDataLLBC, ih0, ih1]
  | ref _ _ ih | refMut _ _ ih => exact ih

private theorem ownPlainValTyLLBC_exists_raw {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (h : LLBC.OwnPlainValTyLLBC τ v hv) :
    ∃ z : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ),
      LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) z = hv := by
  have hsym : OwnPlainValTy (toSymbolicTy τ) v hv :=
    OwnPlainValTy.to_llbc.mpr (by rwa [toLLBCTy_toSymbolicTy])
  obtain ⟨z, hz⟩ := exists_of_dataValHasTy hsym.valHasType
  rw [← eraseTyData_toSymbolicTy_eq τ]
  exact ⟨z, hz⟩

theorem arcTryUnwrap_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [ArcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (arcTryUnwrapExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasArcAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasArcMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (arcTryUnwrapExternOf τ name) := by
  intro _ harc_adt hm
  refine externFnBodySound_unary_plain' (ef := arcTryUnwrapExternOf τ name)
    (fLean := arcTryUnwrapFnOf τ name) hfind_sem rfl rfl
    (by simpa [LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      arcSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows,
      toSymbolicTy_hasBorrows] using hnb)
    rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_a localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasArcMagicSpecs MSpecs := hasArcMagicSpecs_of_gs_eq rfl hm
  obtain ⟨b_cas, rfl⟩ : ∃ b0, localBlocks' = [b0] := by
    rcases hx : localBlocks' with _ | ⟨b0, _ | _⟩ <;>
      simp_all [arcTryUnwrapExternOf, ExternFun.ofFnLean, arcTryUnwrapPLDeclOf]
  unpack_callee_frame
  let arcid : Nat := x.1
  let cid : Nat := x.2
  dsimp only [toSymbolicTy] at hplain_in
  cases hplain_in with
  | @adt s_a mv_a aux_a vs_a hmv_a hlen_a =>
    have hm_eq : LLBC.toModelVal (arcSpec τ).model x = .prod (.nat arcid) (.nat cid) := rfl
    iintro #Hprog #Hall Hown_a Hwp Hret_sz Hret_sl Hba_sz Hba_sl Hloc
    irevert Hloc
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbcas_sz, Hbcas_sl, _⟩
    iclear Hprog Hall
    irevert Hown_a; rw [hm_eq]; iintro Hown_a
    have hunpack_a :
        LLBC.Iris.ownVal (GF := GF) γt
          (.adt (arcSpec τ) (.prod (.nat arcid) (.nat cid)) aux_a vs_a) vs_in ⊢
          ⌜vs_in = vs_a⌝ ∗ arcAdtOwn τ γt (.prod (.nat arcid) (.nat cid)) aux_a vs_a := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%h1, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact h1
      irevert Hadt
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
      dsimp only [arcSemAdtEntry]
      iintro Hadt; iexact Hadt
    icases hunpack_a $$ Hown_a with ⟨%hvs_eq, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold arcAdtOwn
    iintro ⟨%arcid', %cid', %γt_orig, %bi, %γ_cl, %γ_dr, %γ_dead, %hv_in,
      ⟨%hmv_eq, %haux_eq, %hvs_a, %hguard⟩, #Hreg, Htok_cid⟩
    injection hmv_eq with harcid_eq hcid_eq
    injection harcid_eq with harcid_eq; injection hcid_eq with hcid_eq
    subst harcid_eq hcid_eq hvs_a
    icases (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)).mp $$ Hba_sl with Hba_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
    irevert Hwp
    erw [cast_eq]
    dsimp only [arcTryUnwrapFnOf]
    have hret_eq : (eraseTy (toSymbolicTy τ) ⊕ (Nat × Nat)) =
        EraseReturn (E := SpecE) (arcTryUnwrapSigOf τ name).toSymbolicStub := by
      simp [EraseReturn, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
        hasMutBorrows_eq_false_of_hasBorrows_false hnb, arcSpec, eraseTy,
        LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [arcTryUnwrapCore, SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp
    unfold LLBC.Iris.LWP
    iintro Hth
    iapply _root_.Iris.fupd_wp
    imod (wpWith_arc_unpack hm'
        { domain := "arc", op := "try_unwrap",
          args := [.adt "Arc" (.prod (.nat arcid) (.nat cid))],
          extra := some (1, .bot τ),
          ret := .data (.sum (eraseTyData (toSymbolicTy τ)) (.adt "Arc" (.prod .nat .nat))) }
        rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ ArcCtx τ arcid hv),
          Post := fun hv res =>
            Sum.elim
              (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝))
              (fun (res_p : Nat × Nat) => iprop(⌜res_p.1 = arcid⌝ ∗ ArcCtx τ arcid hv))
              res }
        rfl) $$ Hwp with
      ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, #Hctx⟩, Hpost⟩
    ihave #Hctx_cp := Hctx
    irevert Hctx
    unfold ArcCtx
    iintro ⟨%γt_orig', %bi', %γ_cl', %γ_dr', %γ_dead', %u_shr, %hshr_plain, #Hreg', #Hsync_inv⟩
    icases arcReg_agree $$ Hreg Hreg' with %hinfo_eq
    rcases hinfo_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    imodintro
    have hsub_sync : (↑(LLBC.Iris.libSyncN .@ arcid) : CoPset) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_arcid_sub_syncN arcid) hsub
    have hfill_cw : ∀ e',
        PL.Iris.Expr.callWrap [b_a, b_cas] retBlock (1 + max τ.sizeof 1) e' =
        (PL.Iris.EctxItem.callWrap [b_a, b_cas] retBlock (1 + max τ.sizeof 1)).fillItem e' :=
      fun _ => rfl
    rw [hfill_cw]
    iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_a, b_cas] retBlock (1 + max τ.sizeof 1)))
    dsimp only [arcTryUnwrapExternOf, ExternFun.ofFnLean, arcTryUnwrapPLDeclOf,
      PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [h_a, h_cas_ok, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    pl_steps
    -- Execute single `cas(a, 1, 0)` atomically
    ihave Hcas :
        WP (PL.Iris.Expr.cas (.val (.val [.ptr ⟨bi, 0⟩]))
            (.val (.val [.lit (.int 1)])) (.val (.val [.lit (.int 0)]))) @ st; E {{ w_cas,
          (⌜w_cas = .val [PL.Cell.true]⌝ ∗
            (bi ↦sz (1 + τ.sizeof)) ∗
            (⟨bi, 0⟩ ↦cell .lit (.int 0)) ∗
            (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt_orig 1 ⟨bi, 1⟩ u_shr) ∨
          (⌜w_cas = .val [PL.Cell.false]⌝ ∗ arcCloneTok γ_cl cid 1) }} $$ [Htok_cid]
    · iapply (_root_.Iris.wp_atomic (E1 := E) (E2 := E \ ↑(LLBC.Iris.libSyncN .@ arcid)))
      imod (_root_.Iris.inv_acc hsub_sync) $$ Hsync_inv with ⟨HP_sync, Hclose_sync⟩
      irevert HP_sync; unfold P_arc_sync
      iintro (H_alive | H_freed)
      · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
        icases H_alive with ⟨%clones, %derefs, %q_rem, >⟨%hne_cl, %hnd_cl, %hnd_dr, %hsum_dr⟩,
          >Hbi0, >Hbi_sz, >Halive, >Hcl_auth, >Hdr_auth, >Hderef_toks, HI_shr⟩
        irevert Htok_cid; unfold arcCloneTok; iintro Htok_cid
        icases _root_.Iris.ghost_map_lookup $$ Hcl_auth Htok_cid with %hlook_cid
        have hmem_cid : cid ∈ clones := (clonesToMap_get?_iff clones cid).mp hlook_cid
        by_cases hlen1 : clones.length = 1
        · -- `cas(a, 1, 0)` SUCCEEDS!
          have hclones_eq : clones = [cid] := by
            cases clones with
            | nil => cases hlen1
            | cons c cs =>
              cases cs with
              | nil =>
                simp only [List.mem_singleton] at hmem_cid
                subst hmem_cid; rfl
              | cons _ _ => simp at hlen1
          subst hclones_eq
          let m_cid : NatMapF Unit := clonesToMap [cid]
          have hderefs_nil : ⊢@{IProp GF}
              ([∗list] p ∈ derefs, γ_cl ↪◯MAP[p.2.2.1]{_root_.Iris.DFrac.own p.2.2.2} ()) -∗
              (γ_cl ↪●MAP m_cid) -∗
              (γ_cl ↪◯MAP[cid] ()) -∗
              ⌜derefs = []⌝ := by
            cases derefs with
            | nil => iintro _ _ _; ipureintro; rfl
            | cons d rest =>
              iintro ⟨Htok_d, _⟩ Hcl_a Htok_c
              icases _root_.Iris.ghost_map_lookup $$ Hcl_a Htok_d with %hlook_d
              have hmem_d : d.2.2.1 ∈ [cid] := (clonesToMap_get?_iff [cid] d.2.2.1).mp hlook_d
              simp only [List.mem_singleton] at hmem_d
              irevert Htok_d; rw [hmem_d]; iintro Htok_d
              iexfalso
              icombine Htok_c Htok_d gives ⟨%hv, -⟩
              exact absurd (_root_.Iris.DFrac.valid_own_op hv)
                (by have := d.2.2.2.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)
          icases hderefs_nil $$ Hderef_toks Hcl_auth Htok_cid with %hderefs_eq
          subst hderefs_eq
          simp only [qSumDerefs] at hsum_dr
          subst hsum_dr
          imod (_root_.Iris.ghost_map_delete cid ()) $$ Hcl_auth Htok_cid with Hcl_auth'
          have hcl_emp : _root_.Iris.Std.PartialMap.delete (M := NatMapF) (clonesToMap [cid]) cid =
              (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) := by
            rw [clonesToMap_delete_eq]
            simp [List.filter, bne_self_eq_false, clonesToMap]
          irevert Hcl_auth'; rw [hcl_emp]; iintro Hcl_auth'
          imod arcAlive_persist $$ Halive with #Hdead
          imodintro
          iapply (PL.Iris.wp_cas_eq (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
            (addr := ⟨bi, 0⟩) (c := .lit (.int ([cid].length : Nat)))
            (c_exp := .lit (.int 1)) (c_des := .lit (.int 0)) rfl) $$ Hbi0
          iintro !> Hbi0'
          imod Hclose_sync $$ [Hcl_auth' Hdr_auth] with -
          · inext; iright
            iframe Hdead Hcl_auth'
            irevert Hdr_auth
            rw [show derefsToMap [] = (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × Nat × _root_.Iris.Qp)) from rfl]
            iintro Hdr_auth; iexact Hdr_auth
          imodintro
          ileft
          iframe Hbi_sz Hbi0' HI_shr
          ipureintro; rfl
        · -- `cas(a, 1, 0)` FAILS!
          have hne_cell : PL.Cell.lit (.int clones.length) ≠ PL.Cell.lit (.int 1) := by
            intro h; injection h with hl; exact hlen1 (by injection hl with hl'; exact Int.ofNat.inj hl')
          imodintro
          iapply (PL.Iris.wp_cas_ne (s := st) (E := E \ ↑(LLBC.Iris.libSyncN .@ arcid))
            (addr := ⟨bi, 0⟩) (c := .lit (.int clones.length))
            (c_exp := .lit (.int 1)) (c_des := .lit (.int 0)) hne_cell) $$ Hbi0
          iintro !> Hbi0'
          imod Hclose_sync $$ [Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr] with -
          · inext; ileft
            iexists clones, derefs, q_rem
            isplitl []; · ipureintro; exact ⟨hne_cl, hnd_cl, hnd_dr, hsum_dr⟩
            iframe Hbi0' Hbi_sz Halive Hcl_auth Hdr_auth Hderef_toks HI_shr
          imodintro
          iright
          isplitl []; · ipureintro; rfl
          iexact Htok_cid
      · icases H_freed with ⟨_, >Hcl_emp, _⟩
        irevert Htok_cid; unfold arcCloneTok; iintro Htok_cid
        icases _root_.Iris.ghost_map_lookup $$ Hcl_emp Htok_cid with %hbad
        exfalso
        change _root_.Iris.Std.PartialMap.get? (M := NatMapF) (∅ : NatMapF Unit) cid = some () at hbad
        rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at hbad
        cases hbad
    iapply _root_.Iris.wp_wand $$ Hcas
    iintro %w_cas (⟨%hw_cas, Hbi_sz, Hbi0, HI_shr⟩ | ⟨%hw_cas, Htok_cid⟩)
    · -- Branch `cas_ok = 1`: unshare, load payload, store `.inl`, free block!
      subst hw_cas
      pl_steps
      iapply _root_.Iris.fupd_wp
      ihave HI_shr_t : (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).shr γt
          1 ⟨bi, 1⟩ u_shr $$ [HI_shr]
      · erw [show lp.adtEnv = LLBC.Iris.LLBCGS.adtEnv from rfl]
        iapply (arc_shr_transport (hlc := hlc) (GF := GF)
          (hguard := by rcases hguard with h | h; exact .inl h; exact .inr (.inr h))
          hshr_plain)
        iexact HI_shr
      imod ((LLBC.Iris.evalTySem lp.adtEnv τ).unshare hsub) $$ [HI_shr_t] with
        ⟨%v_own, %vs_T, ⟨%hrel, _, _, _⟩, Hbi1_sl, HI_own_T⟩
      · erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; iexact HI_shr_t
      icases (_root_.Iris.BI.persistent_entails_left
          ((LLBC.Iris.evalTySem lp.adtEnv τ).own_wf γt v_own vs_T)) $$ HI_own_T with
        ⟨HI_own_T, ⟨%hlen_T, %hllbc_T, %hloan_T, %_⟩⟩
      have hplain_own_llbc : LLBC.OwnPlainValTyLLBC τ v_own hv_in :=
        (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel).mpr hshr_plain
      have hplain_own : OwnPlainValTy (toSymbolicTy τ) v_own hv_in :=
        OwnPlainValTy.to_llbc.mpr (by rwa [toLLBCTy_toSymbolicTy])
      have hvsz : v_own.sizeof = τ.sizeof := by
        have hlen_p := hplain_own.sizeof_eq
        rwa [toSymbolicTy_sizeof_eq] at hlen_p
      have hlen_vs_T : vs_T.length = τ.sizeof := hlen_T.trans hvsz
      have hne_vs_T : vs_T ≠ [] := by
        intro h; rw [h, List.length_nil] at hlen_vs_T; have := τ.sizeof_pos; omega
      obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_own.valHasType
      ispecialize Hpost $$ %(.inl z_out)
      irevert Hpost; dsimp only [Sum.elim]; iintro Hpost
      ispecialize Hpost $$ [//]
      imod Hpost with Hcont
      irevert Hcont
      rw [wpWith_ret]
      iintro Hfupd_Ψ
      imod Hfupd_Ψ with HΨ
      imodintro
      have hsz_pos : 1 ≤ τ.sizeof := τ.sizeof_pos
      have hmax_l : max τ.sizeof 1 = τ.sizeof := Nat.max_eq_left hsz_pos
      have hne_ret_bot : List.replicate (1 + max τ.sizeof 1) PL.Cell.bot ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      have hsum_pad_nil :
          (PL.Operand.copy (.proj (.deref (.var "a")) 1) τ.sizeof).sumPad 1 = [] := by
        simp [PL.Operand.sumPad, PL.Operand.sizeof, hmax_l]
      have hlen_ret_left : (PL.Cell.false :: vs_T).length =
          (List.replicate (1 + max τ.sizeof 1) PL.Cell.bot).length := by
        simp [hlen_vs_T, hmax_l, Nat.add_comm]
      iapply _root_.Iris.twp.to_wp
      rw [hsum_pad_nil]
      pl_steps
      try (irevert Hret_sl; simp only [List.append_nil]; iintro Hret_sl)
      ihave Hbi_full_sl : (⟨bi, 0⟩ ↦slice (.lit (.int 0) :: vs_T)) $$ [Hbi0 Hbi1_sl]
      · rw [PL.Iris.pointsToSlice_cons,
          show ({ blockId := bi, offset := 0 } : PL.Addr).shift 1 = ⟨bi, 1⟩ from rfl]
        iframe Hbi0 Hbi1_sl
      have hlen_full : (PL.Cell.lit (.int 0) :: vs_T).length = 1 + τ.sizeof := by
        simp [hlen_vs_T, Nat.add_comm]
      iapply _root_.Iris.twp.to_wp
      iapply (PL.Iris.twp_free hlen_full) $$ Hbi_sz Hbi_full_sl
      dsimp only
      iintro !>
      iapply PL.Iris.wp_val
      ihave Hba_sl' : (⟨b_a, 0⟩ ↦slice [.ptr ⟨bi, 0⟩]) $$ [Hba_c]
      · iapply (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)).mpr $$ Hba_c
      ihave Hbcas_sl' : (⟨b_cas, 0⟩ ↦slice [PL.Cell.true]) $$ [Hbcas_c]
      · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) PL.Cell.true).mpr $$ Hbcas_c
      iapply (PL.Iris.wp_callWrap_ret
        [(b_a, [.ptr ⟨bi, 0⟩]), (b_cas, [PL.Cell.true])]
        (localBlocks := [b_a, b_cas]) (retSz := 1 + max τ.sizeof 1)
        (v_ret := PL.Cell.false :: vs_T) rfl
        (by simp [hlen_vs_T, hmax_l, Nat.add_comm])) $$
        [Hba_sz Hba_sl' Hbcas_sz Hbcas_sl'] Hret_sz Hret_sl
      · dsimp only [PL.Iris.ownBlocks]; iframe Hba_sz Hba_sl' Hbcas_sz Hbcas_sl'
      iintro !>
      iframe Hth
      have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
      have hplain_ret : OwnPlainValTy (.sum (toSymbolicTy τ) (.adt (arcSpec τ)))
          (.left v_own (.adt (arcSpec τ))) (.inl hv_in) :=
        OwnPlainValTy.left hplain_own rfl
      have htm_ret : TyMatchesLLBC i.fd.retTy
          (.left v_own (.adt (arcSpec τ))) (.inl hv_in) := by
        rw [hi_fd]
        exact .plain (by simpa [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.hasBorrows, arcSpec, LLBC.AdtSpec.regionArgs,
          LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, toSymbolicTy_hasBorrows] using hnb)
          hplain_ret
      have hshr_nil : llbcShrLeaves (toSymbolicTy (.sum τ (.adt (arcSpec τ))))
          (.left v_own (.adt (arcSpec τ))) (.inl hv_in) = [] := by
        exact llbcShrLeaves_eq_nil_of_hasBorrows_false
          (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, arcSpec, LLBC.AdtSpec.regionArgs,
            LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, toSymbolicTy_hasBorrows] using hnb)
          _ _
      have hllbc_ret : (v_own.left (.adt (arcSpec τ))).isLLBC = true := by
        simpa [LLBC.Val.isLLBC] using hllbc_T
      have hloan_ret : (v_own.left (.adt (arcSpec τ))).hasOuterLoan = false := by
        simpa [LLBC.Val.hasOuterLoan] using hloan_T
      have hsz_ret : (v_own.left (.adt (arcSpec τ))).sizeof =
          ((toSymbolicTy τ).sum (.adt (arcSpec τ))).sizeof := by
        simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, hvsz, LLBC.AdtSpec.sizeof]
      have hno_mut : i.fd.hasMutSignature = Bool.false := by
        rw [hi_fd]
        dsimp only [arcTryUnwrapSigOf, LLBC.FunSig.toSymbolicStub]
        simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
          LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
        have h1 : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false :=
          arcSpec_hasMutBorrows τ hnb
        have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
          hasMutBorrows_eq_false_of_hasBorrows_false hnb
        rw [h1, h2]; rfl
      have hno_proj : i.fd.hasProjSig = Bool.false := by
        rw [hi_fd]
        dsimp only [arcTryUnwrapSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
        simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
        dsimp only [LLBCSharp.Ty.hasBorrows]
        rw [arcSpec_hasBorrows_eq, hnb]
        rfl
      have hlen_vs' : (PL.Cell.false :: vs_T).length = i.fd.retTy.sizeof := by
        rw [hi_fd]
        simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof, hlen_vs_T, hmax_l, Nat.add_comm]
      have hv_sz' : (LLBC.Val.left v_own (.adt (arcSpec τ))).sizeof = i.fd.retTy.sizeof := by
        rw [hi_fd]
        simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof, LLBC.Val.sizeof, hvsz, hmax_l, LLBC.AdtSpec.sizeof]
        have := τ.sizeof_pos
        have hsz_arc : (LLBC.Ty.adt (arcSpec τ)).sizeof = 1 := rfl
        rw [hsz_arc]; omega
      have hshr_nil : llbcShrLeaves i.fd.retTy (.left v_own (.adt (arcSpec τ))) (.inl hv_in) = [] := by
        rw [hi_fd]
        exact llbcShrLeaves_eq_nil_of_hasBorrows_false
          (by dsimp only [LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows]
              rw [arcSpec_hasBorrows_eq, hnb])
          _ _
      ihave Hown_T : LLBC.Iris.ownVal γt v_own vs_T $$ [HI_own_T]
      · erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]
        iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_own_llbc).mp
        iexact HI_own_T
      irevert Hown_T; unfold LLBC.Iris.ownVal
      iintro ⟨Hconc_T, Hcells_T⟩
      iapply (UnsafeAutomation.extern_post_plain
          (.left v_own (.adt (arcSpec τ))) (.inl hv_in)
          hno_mut hlen_vs' (by simp [LLBC.Val.isLLBC, hplain_own_llbc.to_ownPlainValLLBC.isLLBC])
          (by simp [LLBC.Val.hasOuterLoan, hplain_own_llbc.to_ownPlainValLLBC.hasOuterLoan_false])
          hv_sz' htm_ret hshr_nil) $$
        [Hconc_T Hcells_T] [HΨ]
      · unfold LLBC.Iris.ownVal
        dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
        isplitl [Hconc_T]
        · iexists vs_T, []
          isplitl []
          · ipureintro
            refine ⟨by simp, ?_⟩
            have hsz_arc : (LLBC.Ty.adt (arcSpec τ)).sizeof = 1 := rfl
            have := τ.sizeof_pos
            simp [hsz_arc, hvsz]
            omega
          · iexact Hconc_T
        · iexact Hcells_T
      · imodintro
        have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE)
          (arcTryUnwrapSigOf τ name).toSymbolicStub rfl (.inl (dataToEraseTy (toSymbolicTy τ) z_out))
        dsimp only [arcTryUnwrapSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
        rw [toDataVal_dataToEraseTy, hz_out] at hwrap
        irevert HΨ; erw [hwrap]; iintro $
      · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
        simp_abs_interp
        iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    · -- Branch `cas_ok = 0`: return `.inr a` with untouched `arcCloneTok γ_cl cid 1`!
      subst hw_cas
      have hsz_pos : 1 ≤ τ.sizeof := τ.sizeof_pos
      have hmax_r : max 1 τ.sizeof = τ.sizeof := Nat.max_eq_right hsz_pos
      have hmax_l : max τ.sizeof 1 = τ.sizeof := Nat.max_eq_left hsz_pos
      let pad_r : PL.PLVal := List.replicate (τ.sizeof - 1) PL.Cell.bot
      have hsum_pad_r :
          (PL.Operand.copy (.var "a") 1).sumPad τ.sizeof = pad_r := by
        simp [PL.Operand.sumPad, PL.Operand.sizeof, hmax_r, pad_r]
      have hpad_len : pad_r.length = τ.sizeof - 1 := List.length_replicate
      have hne_ret_bot : List.replicate (1 + max τ.sizeof 1) PL.Cell.bot ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      rw [hsum_pad_r]
      pl_steps
      iframe Hth
      have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
      let v_arc : LLBC.Val := .adt (arcSpec τ) (.prod (.nat arcid) (.nat cid)) (.nat bi) [.ptr ⟨bi, 0⟩]
      have hplain_arc : OwnPlainValTy (.adt (arcSpec τ)) v_arc (.adt "Arc" (.prod (.nat arcid) (.nat cid))) :=
        OwnPlainValTy.adt (s := arcSpec τ) (mv := .prod (.nat arcid) (.nat cid))
          (ownAux := .nat bi) (vs := [.ptr ⟨bi, 0⟩]) (by constructor <;> constructor) rfl
      have hplain_ret : OwnPlainValTy (.sum (toSymbolicTy τ) (.adt (arcSpec τ)))
          (.right v_arc τ) (.inr (.adt "Arc" (.prod (.nat arcid) (.nat cid)))) :=
        OwnPlainValTy.right hplain_arc (by simp)
      have htm_ret : TyMatchesLLBC i.fd.retTy
          (.right v_arc τ) (.inr (.adt "Arc" (.prod (.nat arcid) (.nat cid)))) := by
        rw [hi_fd]
        exact .plain (by simpa [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.hasBorrows, arcSpec, LLBC.AdtSpec.regionArgs,
          LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, toSymbolicTy_hasBorrows] using hnb)
          hplain_ret
      have hshr_nil : llbcShrLeaves (toSymbolicTy (.sum τ (.adt (arcSpec τ))))
          (.right v_arc τ) (.inr (.adt "Arc" (.prod (.nat arcid) (.nat cid)))) = [] := by
        exact llbcShrLeaves_eq_nil_of_hasBorrows_false
          (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, arcSpec, LLBC.AdtSpec.regionArgs,
            LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, toSymbolicTy_hasBorrows] using hnb)
          _ _
      have hmax_v_arc : max τ.sizeof v_arc.sizeof = τ.sizeof := by
        simp [v_arc, LLBC.Val.sizeof, Nat.max_eq_left hsz_pos]
      have hno_mut : i.fd.hasMutSignature = Bool.false := by
        rw [hi_fd]
        dsimp only [arcTryUnwrapSigOf, LLBC.FunSig.toSymbolicStub]
        simp only [FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
          LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
        have h1 : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false :=
          arcSpec_hasMutBorrows τ hnb
        have h2 : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
          hasMutBorrows_eq_false_of_hasBorrows_false hnb
        rw [h1, h2]; rfl
      have hno_proj : i.fd.hasProjSig = Bool.false := by
        rw [hi_fd]
        dsimp only [arcTryUnwrapSigOf, LLBC.FunSig.toSymbolicStub, FunDecl.hasProjSig]
        simp only [List.map, List.any, toSymbolicTy, LLBCSharp.Ty.hasProjTy, Bool.or_false]
        dsimp only [LLBCSharp.Ty.hasBorrows]
        rw [arcSpec_hasBorrows_eq, hnb]
        rfl
      have hlen_vs' : (PL.Cell.true :: PL.Cell.ptr { blockId := bi } :: pad_r).length = i.fd.retTy.sizeof := by
        rw [hi_fd]
        simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof, hpad_len, hmax_l]
        omega
      have hv_sz' : (v_arc.right τ).sizeof = i.fd.retTy.sizeof := by
        rw [hi_fd]
        simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof, LLBC.Val.sizeof, v_arc, LLBC.AdtSpec.sizeof, hmax_l]
      have hshr_nil' : llbcShrLeaves i.fd.retTy (v_arc.right τ) (.inr (.adt "Arc" (.prod (.nat arcid) (.nat cid)))) = [] := by
        rw [hi_fd]; exact hshr_nil
      iapply (UnsafeAutomation.extern_post_plain (.right v_arc τ) (.inr (.adt "Arc" (.prod (.nat arcid) (.nat cid))))
          hno_mut hlen_vs' rfl rfl hv_sz' htm_ret hshr_nil')
        $$ [Htok_cid] [Hpost]
      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []
        · iexists [.ptr ⟨bi, 0⟩], pad_r
          isplitl []
          · ipureintro
            refine ⟨rfl, ?_⟩
            simp [pad_r, v_arc, LLBC.Val.sizeof, LLBC.AdtSpec.sizeof]
          · dsimp only [v_arc]; unfold LLBC.Iris.HasValConcretizes
            ipureintro; exact ⟨rfl, rfl⟩
        · dsimp only [v_arc]; unfold LLBC.Iris.ownValCellsNoAddr
          isplitl []; · ipureintro; rfl
          erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, harc_adt τ]
          dsimp only [arcSemAdtEntry]
          unfold arcAdtOwn arcCloneTok
          iexists arcid, cid, γt_orig, bi, γ_cl, γ_dr, γ_dead, hv_in
          isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, hguard⟩
          iframe Hreg Htok_cid
      · ispecialize Hpost $$ %(.inr (arcid, cid))
        irevert Hpost; dsimp only [Sum.elim]; iintro Hpost
        ispecialize Hpost $$ []
        · isplitl []; · ipureintro; rfl
          · iexact Hctx_cp
        imod Hpost with Hcont
        irevert Hcont
        try rw [wpWith_ret]
        iintro Hfupd_Ψ
        imod Hfupd_Ψ with HΨ
        imodintro
        have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE)
          (arcTryUnwrapSigOf τ name).toSymbolicStub rfl (.inr (arcid, cid))
        dsimp only [arcTryUnwrapSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
          arcSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, LLBC.toModelVal] at hwrap
        irevert HΨ; erw [hwrap]; iintro $
      · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
        simp_abs_interp
        iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

end ArcSoundness

end LeanDev.LLBC.ArcLib
