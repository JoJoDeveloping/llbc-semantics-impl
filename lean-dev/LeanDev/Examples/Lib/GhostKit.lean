/-
  Reusable Iris Ghost-State RA Kit (`LeanDev/Examples/Lib/GhostKit.lean`).

  Lightweight, fast-compiling ghost-state abstractions (importing only Iris algebra/BI/proofmode
  modules) to eliminate duplicated RA boilerplate across unsafe library proofs:
  1. `FracAgreeGhost` — fractional + discardable agreement (`DFracAgreeR (DiscreteO A)`)
  2. `RegistryGhost` — immutable persistent map registry (`GhostMapG`)
  3. `ParkedFracGhost` — fractional park permission (`Option (Qp × Agree (DiscreteO Qp))`)
  4. `OneShotGhost` — pending vs. immutable shot value (`DFracAgreeR (DiscreteO (Option A))`)
  5. `ExclAuthGhost` — exclusive authoritative ghost variable (`ExclAuthR (DiscreteO A)`)
  6. Singleton `GhostMap` helpers (`NatMapF`, `singletonMap`, lookup/delete lemmas)
-/
import Iris.Instances.IProp
import Iris.Instances.Lib.GhostMap
import Iris.Algebra.Lib.DFracAgree
import Iris.Algebra.Lib.ExclAuth
import Iris.Algebra.Frac
import Iris.BI.Lib.Fractional
import Iris.ProofMode

namespace LeanDev.Examples.Lib.GhostKit

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode

/-! ## 1. `FracAgreeGhost`: Fractional + Discardable Agreement -/

section FracAgree

/-- Constant `OFunctorPre` for `DFracAgreeR (DiscreteO A)`. -/
abbrev FracAgreeF (A : Type) : COFE.OFunctorPre :=
  constOF (DFracAgree.DFracAgreeR (DiscreteO A))

/-- Typeclass witness providing a `FracAgreeF A` ghost slot in `GF`. -/
class FracAgreeG (GF : BundledGFunctors) (A : Type) where
  elem : ElemG GF (FracAgreeF A)

attribute [reducible, instance] FracAgreeG.elem

namespace FracAgreeGhost

variable {GF : BundledGFunctors} {A : Type} [FracAgreeG GF A]

/-- Ownership of a discardable fractional agreement token at `γ` with value `a : A`. -/
def own (γ : GName) (dq : DFrac) (a : A) : IProp GF :=
  iOwn (E := FracAgreeG.elem) γ (DFracAgree.mk dq (DiscreteO.mk a))

instance instTimelessOwn (γ : GName) (dq : DFrac) (a : A) :
    Timeless (PROP := IProp GF) (own γ dq a) := by
  unfold own; infer_instance

instance instPersistentOwnDiscard (γ : GName) (a : A) :
    Persistent (PROP := IProp GF) (own γ .discard a) := by
  unfold own; infer_instance

instance instFractionalOwn (γ : GName) (a : A) :
    Fractional (PROP := IProp GF) (fun q : Qp => own γ (.own q) a) where
  fractional p q := by
    unfold own
    refine .trans ?_ iOwn_op
    exact BIBase.BiEntails.of_eq (congrArg (iOwn γ) (DFracAgree.mk_op (d₁ := .own p) (d₂ := .own q)))

instance instAsFractionalOwn (γ : GName) (q : Qp) (a : A) :
    AsFractional (PROP := IProp GF) (own γ (.own q) a) ioΦ (fun q' => own γ (.own q') a) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := instFractionalOwn γ a

/-- Allocate a fresh full `own γ (.own 1) a` token. -/
theorem alloc (a : A) :
    ⊢@{IProp GF} |==> ∃ γ : GName, own (A := A) γ (.own 1) a := by
  have hv : ✓ DFracAgree.mk (.own (1 : Qp)) (DiscreteO.mk a) :=
    DFracAgree.mk_valid.mpr DFrac.valid_own_one
  imod (iOwn_alloc (E := FracAgreeG.elem) (DFracAgree.mk (.own 1) (DiscreteO.mk a)) hv) with ⟨%γ, H⟩
  imodintro
  iexists γ
  unfold own
  iexact H

/-- Allocate a fresh `FracAgreeGhost` token already split into two `.own (1/2)` halves. -/
theorem alloc_half (a : A) :
    ⊢@{IProp GF} |==> ∃ γ : GName,
      own (A := A) γ (.own (1 : Qp).half) a ∗ own (A := A) γ (.own (1 : Qp).half) a := by
  imod (alloc (GF := GF) a) with ⟨%γ, H⟩
  imodintro
  iexists γ
  have h1 : own (GF := GF) γ (.own 1) a =
      own γ (.own ((1 : Qp).half + (1 : Qp).half)) a := by
    rw [Qp.half_add_half]
  irevert H; rw [h1]; iintro H
  iapply ((instFractionalOwn (GF := GF) γ a).fractional (1 : Qp).half (1 : Qp).half).mp $$ H

theorem valid {γ : GName} {dq : DFrac} {a : A} :
    ⊢@{IProp GF} own (A := A) γ dq a -∗ ⌜✓ dq⌝ := by
  unfold own
  iintro H
  ihave %hv := (iOwn_cmraValid (E := FracAgreeG.elem) (γ := γ)) $$ H
  ipureintro
  exact DFracAgree.mk_valid.mp hv

theorem valid_2 {γ : GName} {dq₁ dq₂ : DFrac} {a₁ a₂ : A} :
    ⊢@{IProp GF} own γ dq₁ a₁ -∗ own γ dq₂ a₂ -∗ ⌜✓ (dq₁ • dq₂) ∧ a₁ = a₂⌝ := by
  unfold own
  iintro H1 H2
  ihave %hv := (iOwn_cmraValid_op (E := FracAgreeG.elem) (γ := γ)) $$ [$H1 $H2]
  ipureintro
  exact ⟨(DFracAgree.op_valid.mp hv).1, DiscreteO.eqv_inj (DFracAgree.op_valid.mp hv).2⟩

theorem agree {γ : GName} {dq₁ dq₂ : DFrac} {a₁ a₂ : A} :
    ⊢@{IProp GF} own γ dq₁ a₁ -∗ own γ dq₂ a₂ -∗ ⌜a₁ = a₂⌝ := by
  iintro H1 H2
  icases valid_2 (GF := GF) $$ H1 H2 with ⟨_, $⟩

/-- Agreement preserving both input tokens (requires only `✓ (dq₁ • dq₂)`). -/
theorem agree_keep {γ : GName} {dq₁ dq₂ : DFrac} {a₁ a₂ : A} :
    ⊢@{IProp GF} own γ dq₁ a₁ -∗ own γ dq₂ a₂ -∗ ⌜a₁ = a₂⌝ ∗ own γ dq₁ a₁ ∗ own γ dq₂ a₂ := by
  unfold own
  iintro H1 H2
  icombine H1 H2 as H12
  ihave %hv := (iOwn_cmraValid (E := FracAgreeG.elem) (γ := γ)) $$ H12
  have heq : a₁ = a₂ := DiscreteO.eqv_inj (DFracAgree.op_valid.mp hv).2
  subst heq
  icases (iOwn_op (E := FracAgreeG.elem) (γ := γ)).mp $$ H12 with ⟨H1, H2⟩
  isplitl []; · ipureintro; rfl
  · iframe H1 H2

theorem combine {γ : GName} {q₁ q₂ : Qp} {a : A} :
    own (GF := GF) γ (.own q₁) a ∗ own γ (.own q₂) a ⊢ own γ (.own (q₁ + q₂)) a :=
  ((instFractionalOwn γ a).fractional q₁ q₂).mpr

theorem split {γ : GName} {q₁ q₂ : Qp} {a : A} :
    own (GF := GF) γ (.own (q₁ + q₂)) a ⊢ own γ (.own q₁) a ∗ own γ (.own q₂) a :=
  ((instFractionalOwn γ a).fractional q₁ q₂).mp

theorem update {γ : GName} {a a' : A} :
    ⊢@{IProp GF} own (A := A) γ (.own 1) a ==∗ own γ (.own 1) a' := by
  unfold own
  iintro H
  have hupd : DFracAgree.mk (.own (1 : Qp)) (DiscreteO.mk a) ~~>
      DFracAgree.mk (.own (1 : Qp)) (DiscreteO.mk a') :=
    @Update.exclusive _ _ _ _ DFracAgree.mk_exclusive
      (DFracAgree.mk_valid.mpr DFrac.valid_own_one)
  iapply (iOwn_update (E := FracAgreeG.elem) hupd) $$ H

theorem update₂ {γ : GName} {q₁ q₂ : Qp} {a₁ a₂ a' : A} (hq : q₁ + q₂ = 1) :
    ⊢@{IProp GF} own γ (.own q₁) a₁ -∗ own γ (.own q₂) a₂ ==∗
      own γ (.own q₁) a' ∗ own γ (.own q₂) a' := by
  unfold own
  iintro H1 H2
  have hupd :
      DFracAgree.mk (.own q₁) (DiscreteO.mk a₁) • DFracAgree.mk (.own q₂) (DiscreteO.mk a₂) ~~>
      DFracAgree.mk (.own q₁) (DiscreteO.mk a') • DFracAgree.mk (.own q₂) (DiscreteO.mk a') :=
    DFracAgree.Frac.update₂ hq
  imod (iOwn_update_op (E := FracAgreeG.elem) hupd) $$ [$H1 $H2] with H12
  imodintro
  iapply (iOwn_op (E := FracAgreeG.elem)).mp $$ H12

theorem update_half {γ : GName} {a₁ a₂ a' : A} :
    ⊢@{IProp GF} own γ (.own (1 : Qp).half) a₁ -∗ own γ (.own (1 : Qp).half) a₂ ==∗
      own γ (.own (1 : Qp).half) a' ∗ own γ (.own (1 : Qp).half) a' :=
  update₂ (Qp.half_add_half 1)

theorem persist {γ : GName} {dq : DFrac} {a : A} :
    ⊢@{IProp GF} own (A := A) γ dq a ==∗ own γ .discard a := by
  unfold own
  iapply (iOwn_update (E := FracAgreeG.elem) DFracAgree.persist)

end FracAgreeGhost

end FracAgree

/-! ## 2. `RegistryGhost`: Persistent Immutable Map Registry -/

section Registry

namespace RegistryGhost

variable {GF : BundledGFunctors} {K V : Type} {H : Type → Type}
variable [LawfulFiniteMap H K] [GhostMapG GF K V H]

/-- Authoritative registry map at `γ`. -/
def auth (γ : GName) (m : H V) : IProp GF :=
  γ ↪●MAP m

/-- Persistent immutable entry `(k ↦ v)` in registry `γ`. -/
def entry (γ : GName) (k : K) (v : V) : IProp GF :=
  γ ↪◯MAP[k]{.discard} v

instance instTimelessAuth (γ : GName) (m : H V) :
    Timeless (PROP := IProp GF) (auth γ m) := by
  unfold auth ghost_map_auth; infer_instance

instance instTimelessEntry (γ : GName) (k : K) (v : V) :
    Timeless (PROP := IProp GF) (entry γ k v) := by
  unfold entry; infer_instance

instance instPersistentEntry (γ : GName) (k : K) (v : V) :
    Persistent (PROP := IProp GF) (entry γ k v) := by
  unfold entry; infer_instance

theorem alloc [DecidableEq K] :
    ⊢@{IProp GF} |==> ∃ γ : GName, auth (H := H) (K := K) (V := V) γ ∅ := by
  unfold auth
  exact ghost_map_alloc_empty

theorem insert_persist {γ : GName} {m : H V} (k : K) (v : V)
    (hnone : PartialMap.get? m k = none) :
    ⊢@{IProp GF} auth γ m ==∗ auth γ (PartialMap.insert m k v) ∗ entry γ k v :=
  ghost_map_insert_persist k v hnone

theorem lookup {γ : GName} {m : H V} {k : K} {v : V} :
    ⊢@{IProp GF} auth γ m -∗ entry γ k v -∗ ⌜PartialMap.get? m k = some v⌝ :=
  ghost_map_lookup

theorem agree {γ : GName} {k : K} {v₁ v₂ : V} :
    ⊢@{IProp GF} entry (H := H) γ k v₁ -∗ entry γ k v₂ -∗ ⌜v₁ = v₂⌝ := by
  unfold entry
  iintro H1 H2
  iapply (ghost_map_elem_agree (H := H) γ k .discard .discard v₁ v₂) $$ [$H1 $H2]

end RegistryGhost

end Registry

/-! ## 3. `ParkedFracGhost`: Fractional Park Permission (`q_f`, `q_p`) -/

section ParkedFrac

/-- Constant `OFunctorPre` for fractional park permissions `(q_f, toAgree q_p)`. -/
abbrev ParkedFracF : COFE.OFunctorPre :=
  constOF (Option (Prod Qp (Agree (DiscreteO Qp))))

/-- Typeclass witness providing a `ParkedFracF` ghost slot in `GF`. -/
class ParkedFracG (GF : BundledGFunctors) where
  elem : ElemG GF ParkedFracF

attribute [reducible, instance] ParkedFracG.elem

namespace ParkedFracGhost

variable {GF : BundledGFunctors} [ParkedFracG GF]

/-- Fractional park token carrying fractional weight `q_f` and parked fraction `q_p`. -/
def park (γ : GName) (q_f q_p : Qp) : IProp GF :=
  iOwn (E := ParkedFracG.elem) γ
    (some (q_f, toAgree (DiscreteO.mk q_p)) : ParkedFracF.ap (IProp GF))

instance instTimelessPark (γ : GName) (q_f q_p : Qp) :
    Timeless (PROP := IProp GF) (park γ q_f q_p) := by
  unfold park; infer_instance

instance instFractionalPark (γ : GName) (q_p : Qp) :
    Fractional (PROP := IProp GF) (fun q_f : Qp => park γ q_f q_p) where
  fractional p q := by
    unfold park
    refine .trans ?_ iOwn_op
    exact BIBase.BiEntails.of_eq (congrArg (iOwn γ) (congrArg some (Prod.ext rfl Agree.idemp.symm)))

instance instAsFractionalPark (γ : GName) (q_f q_p : Qp) :
    AsFractional (PROP := IProp GF) (park γ q_f q_p) ioΦ (fun q' => park γ q' q_p) ioq q_f where
  as_fractional := .rfl
  as_fractional_fractional := instFractionalPark γ q_p

theorem alloc :
    ⊢@{IProp GF} |==> ∃ γ : GName, park (GF := GF) γ 1 1 := by
  let a : ParkedFracF.ap (IProp GF) :=
    some ((1 : Qp), toAgree (DiscreteO.mk (1 : Qp)))
  have hv : ✓ a := ⟨show (1 : Qp).val ≤ 1 from by decide, Agree.toAgree_valid⟩
  imod (iOwn_alloc (E := ParkedFracG.elem) a hv) with ⟨%γ, Hown⟩
  imodintro
  iexists γ
  unfold park
  iexact Hown

theorem valid_2 {γ : GName} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} park γ q_f1 q_p1 -∗ park γ q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ := by
  unfold park
  iintro H1 H2
  ihave %hv := (iOwn_cmraValid_op (E := ParkedFracG.elem) (γ := γ)) $$ [$H1 $H2]
  ipureintro
  exact ⟨hv.1, DiscreteO.eqv_inj (Agree.toAgree_inj (Agree.op_inv hv.2))⟩

theorem agree {γ : GName} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} park γ q_f1 q_p1 -∗ park γ q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ ∗ park γ q_f1 q_p1 ∗ park γ q_f2 q_p2 := by
  unfold park
  iintro H1 H2
  icombine H1 H2 as H12
  ihave %hv := (iOwn_cmraValid (E := ParkedFracG.elem) (γ := γ)) $$ H12
  have hle : (q_f1 + q_f2).val ≤ 1 := hv.1
  have hqp : q_p1 = q_p2 := DiscreteO.eqv_inj (Agree.toAgree_inj (Agree.op_inv hv.2))
  subst hqp
  have hsome_op :
      (some ((q_f1, toAgree (DiscreteO.mk q_p1)) •
             (q_f2, toAgree (DiscreteO.mk q_p1))) : ParkedFracF.ap (IProp GF)) =
      some (q_f1, toAgree (DiscreteO.mk q_p1)) •
      some (q_f2, toAgree (DiscreteO.mk q_p1)) := rfl
  irevert H12; rw [hsome_op]; iintro H12
  icases (iOwn_op (E := ParkedFracG.elem) (γ := γ)).mp $$ H12 with ⟨H1, H2⟩
  isplitl []; · ipureintro; exact ⟨hle, rfl⟩
  · iframe H1 H2

theorem combine {γ : GName} {q_f1 q_f2 q_p : Qp} :
    park (GF := GF) γ q_f1 q_p ∗ park γ q_f2 q_p ⊢ park γ (q_f1 + q_f2) q_p :=
  ((instFractionalPark γ q_p).fractional q_f1 q_f2).mpr

theorem split {γ : GName} {q_f1 q_f2 q_p : Qp} :
    park (GF := GF) γ (q_f1 + q_f2) q_p ⊢ park γ q_f1 q_p ∗ park γ q_f2 q_p :=
  ((instFractionalPark γ q_p).fractional q_f1 q_f2).mp

theorem gt_one_false {γ : GName} {q_f1 q_f2 q_p1 q_p2 : Qp}
    (hgt : 1 < (q_f1 + q_f2).val) :
    ⊢@{IProp GF} park γ q_f1 q_p1 -∗ park γ q_f2 q_p2 -∗ False := by
  iintro H1 H2
  icases valid_2 (GF := GF) $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by grind)

theorem one_l_false {γ : GName} {q_f q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} park γ 1 q_p1 -∗ park γ q_f q_p2 -∗ False :=
  gt_one_false (by have := q_f.2; have : (1 : Qp).val = 1 := rfl; change 1 < (1 : Qp).val + q_f.val; grind)

private theorem update_inner {q_old q_new : Qp} :
    ((1 : Qp), toAgree (DiscreteO.mk q_old)) ~~> ((1 : Qp), toAgree (DiscreteO.mk q_new)) := by
  refine Update.discrete.mpr fun mz hv => ?_
  match mz with
  | none => exact ⟨show (1 : Qp).val ≤ 1 from by decide, Agree.toAgree_valid⟩
  | some z =>
    have hv1 : ((1 : Qp) + z.1).val ≤ 1 := hv.1
    exact absurd hv1 (by have := z.1.2; have : (1 : Qp).val = 1 := rfl; change ¬ ((1 : Qp).val + z.1.val ≤ 1); grind)

theorem update_full {γ : GName} {q_old q_new : Qp} :
    ⊢@{IProp GF} park (GF := GF) γ 1 q_old ==∗ park γ 1 q_new := by
  unfold park
  iapply (iOwn_update (E := ParkedFracG.elem) (Update.option _ _ update_inner))

theorem update_split {γ : GName} {q_old q_new : Qp} :
    ⊢@{IProp GF} park (GF := GF) γ 1 q_old ==∗
      park γ (1 : Qp).half q_new ∗ park γ (1 : Qp).half q_new := by
  iintro Hpark
  imod update_full $$ Hpark with H1
  imodintro
  have h1 : park (GF := GF) γ 1 q_new =
      park γ ((1 : Qp).half + (1 : Qp).half) q_new := by
    rw [Qp.half_add_half]
  irevert H1; rw [h1]; iintro H1
  iapply split $$ H1

end ParkedFracGhost

end ParkedFrac

/-! ## 4. `OneShotGhost`: Pending vs. Immutable Shot Value -/

section OneShot

/-- Constant `OFunctorPre` for one-shot tokens via `DFracAgreeR (DiscreteO (Option A))`. -/
abbrev OneShotF (A : Type) : COFE.OFunctorPre :=
  constOF (DFracAgree.DFracAgreeR (DiscreteO (Option A)))

/-- Typeclass witness providing a `OneShotF A` ghost slot in `GF`. -/
class OneShotG (GF : BundledGFunctors) (A : Type) where
  elem : ElemG GF (OneShotF A)

attribute [reducible, instance] OneShotG.elem

namespace OneShotGhost

variable {GF : BundledGFunctors} {A : Type} [OneShotG GF A]

/-- Exclusive pending token at `γ` (can be fired once via `shoot`). -/
def pending (γ : GName) : IProp GF :=
  iOwn (E := OneShotG.elem) γ (DFracAgree.mk (.own 1) (DiscreteO.mk (none : Option A)))

/-- Persistent shot token witnessing the immutable chosen value `a : A` at `γ`. -/
def shot (γ : GName) (a : A) : IProp GF :=
  iOwn (E := OneShotG.elem) γ (DFracAgree.mk .discard (DiscreteO.mk (some a : Option A)))

instance instTimelessPending (γ : GName) :
    Timeless (PROP := IProp GF) (pending (A := A) γ) := by
  unfold pending; infer_instance

instance instTimelessShot (γ : GName) (a : A) :
    Timeless (PROP := IProp GF) (shot γ a) := by
  unfold shot; infer_instance

instance instPersistentShot (γ : GName) (a : A) :
    Persistent (PROP := IProp GF) (shot γ a) := by
  unfold shot; infer_instance

theorem alloc :
    ⊢@{IProp GF} |==> ∃ γ : GName, pending (GF := GF) (A := A) γ := by
  have hv : ✓ DFracAgree.mk (.own (1 : Qp)) (DiscreteO.mk (none : Option A)) :=
    DFracAgree.mk_valid.mpr DFrac.valid_own_one
  imod (iOwn_alloc (E := OneShotG.elem)
      (DFracAgree.mk (.own 1) (DiscreteO.mk (none : Option A))) hv) with ⟨%γ, H⟩
  imodintro
  iexists γ
  unfold pending
  iexact H

theorem shoot {γ : GName} (a : A) :
    ⊢@{IProp GF} pending (GF := GF) (A := A) γ ==∗ shot γ a := by
  unfold pending shot
  have hupd :
      DFracAgree.mk (.own (1 : Qp)) (DiscreteO.mk (none : Option A)) ~~>
      DFracAgree.mk .discard (DiscreteO.mk (some a : Option A)) :=
    @Update.exclusive _ _ _ _ DFracAgree.mk_exclusive
      (DFracAgree.mk_valid.mpr DFrac.valid_discard)
  iapply (iOwn_update (E := OneShotG.elem) hupd)

theorem agree {γ : GName} {a b : A} :
    ⊢@{IProp GF} shot γ a -∗ shot γ b -∗ ⌜a = b⌝ := by
  unfold shot
  iintro H1 H2
  ihave %hv := (iOwn_cmraValid_op (E := OneShotG.elem) (γ := γ)) $$ [$H1 $H2]
  ipureintro
  have hopt := DiscreteO.eqv_inj (DFracAgree.op_valid.mp hv).2
  exact Option.some.inj hopt

theorem pending_shot_false {γ : GName} {a : A} :
    ⊢@{IProp GF} pending (GF := GF) (A := A) γ -∗ shot γ a -∗ False := by
  unfold pending shot
  iintro H1 H2
  ihave %hv := (iOwn_cmraValid_op (E := OneShotG.elem) (γ := γ)) $$ [$H1 $H2]
  have hopt := DiscreteO.eqv_inj (DFracAgree.op_valid.mp hv).2
  cases hopt

theorem pending_pending_false {γ : GName} :
    ⊢@{IProp GF} pending (GF := GF) (A := A) γ -∗ pending (GF := GF) (A := A) γ -∗ False := by
  unfold pending
  iintro H1 H2
  ihave %hv := (iOwn_cmraValid_op (E := OneShotG.elem) (γ := γ)) $$ [$H1 $H2]
  have hval := (DFracAgree.op_valid.mp hv).1
  have hle : ((1 : Qp) + (1 : Qp)).val ≤ 1 := hval
  have : (1 : Qp).val = 1 := rfl
  exfalso
  change ((1 : Qp).val + (1 : Qp).val ≤ 1) at hle
  grind

end OneShotGhost

end OneShot

/-! ## 5. `ExclAuthGhost`: Exclusive Authoritative Ghost Variable -/

section ExclAuth

/-- Constant `OFunctorPre` for `ExclAuthR (DiscreteO A)`. -/
abbrev ExclAuthF (A : Type) : COFE.OFunctorPre :=
  constOF (ExclAuth.ExclAuthR (A := DiscreteO A))

/-- Typeclass witness providing an `ExclAuthF A` ghost slot in `GF`. -/
class ExclAuthG (GF : BundledGFunctors) (A : Type) where
  elem : ElemG GF (ExclAuthF A)

attribute [reducible, instance] ExclAuthG.elem

namespace ExclAuthGhost

variable {GF : BundledGFunctors} {A : Type} [ExclAuthG GF A]

/-- Exclusive authoritative half `●E a` at `γ`. -/
def auth (γ : GName) (a : A) : IProp GF :=
  iOwn (E := ExclAuthG.elem) γ (ExclAuth.auth (DiscreteO.mk a))

/-- Exclusive fragment half `◯E a` at `γ`. -/
def frag (γ : GName) (a : A) : IProp GF :=
  iOwn (E := ExclAuthG.elem) γ (ExclAuth.frag (DiscreteO.mk a))

instance instTimelessAuth (γ : GName) (a : A) :
    Timeless (PROP := IProp GF) (auth γ a) := by
  unfold auth; infer_instance

instance instTimelessFrag (γ : GName) (a : A) :
    Timeless (PROP := IProp GF) (frag γ a) := by
  unfold frag; infer_instance

theorem alloc (a : A) :
    ⊢@{IProp GF} |==> ∃ γ : GName, auth (GF := GF) γ a ∗ frag γ a := by
  have hv : ✓ (ExclAuth.auth (DiscreteO.mk a) • ExclAuth.frag (DiscreteO.mk a)) := ExclAuth.valid
  imod (iOwn_alloc (E := ExclAuthG.elem)
      (ExclAuth.auth (DiscreteO.mk a) • ExclAuth.frag (DiscreteO.mk a)) hv) with ⟨%γ, H⟩
  imodintro
  iexists γ
  unfold auth frag
  iapply (iOwn_op (E := ExclAuthG.elem)).mp $$ H

theorem agree {γ : GName} {a b : A} :
    ⊢@{IProp GF} auth γ a -∗ frag γ b -∗ ⌜a = b⌝ := by
  unfold auth frag
  iintro Ha Hf
  ihave %hv := (iOwn_cmraValid_op (E := ExclAuthG.elem) (γ := γ)) $$ [$Ha $Hf]
  ipureintro
  exact DiscreteO.eqv_inj (ExclAuth.agree hv)

theorem update {γ : GName} {a b : A} (a' : A) :
    ⊢@{IProp GF} auth γ a -∗ frag γ b ==∗ auth γ a' ∗ frag γ a' := by
  unfold auth frag
  iintro Ha Hf
  imod (iOwn_update_op (E := ExclAuthG.elem) (ExclAuth.update (a' := DiscreteO.mk a')))
    $$ [$Ha $Hf] with H
  imodintro
  iapply (iOwn_op (E := ExclAuthG.elem)).mp $$ H

theorem auth_auth_false {γ : GName} {a b : A} :
    ⊢@{IProp GF} auth γ a -∗ auth γ b -∗ False := by
  unfold auth
  iintro H1 H2
  ihave %hv := (iOwn_cmraValid_op (E := ExclAuthG.elem) (γ := γ)) $$ [$H1 $H2]
  exfalso
  exact ExclAuth.auth_op_valid.mp hv

theorem frag_frag_false {γ : GName} {a b : A} :
    ⊢@{IProp GF} frag γ a -∗ frag γ b -∗ False := by
  unfold frag
  iintro H1 H2
  ihave %hv := (iOwn_cmraValid_op (E := ExclAuthG.elem) (γ := γ)) $$ [$H1 $H2]
  exfalso
  exact ExclAuth.frag_op_valid.mp hv

end ExclAuthGhost

end ExclAuth

/-! ## 6. Singleton `GhostMap` Helpers -/

section SingletonMap

/-- Standard `Nat`-keyed `ExtTreeMap` used as `H` in `GhostMapG GF Nat V NatMapF`. -/
abbrev NatMapF (V : Type) : Type := Std.ExtTreeMap Nat V compare

/-- Singleton map `{k ↦ v}`. -/
def singletonMap {K V : Type} {H : Type → Type} [PartialMap H K] (k : K) (v : V) : H V :=
  PartialMap.insert PartialMap.empty k v

theorem emptyMap_get? {K V : Type} {H : Type → Type} [LawfulPartialMap H K] (k : K) :
    PartialMap.get? (M := H) (PartialMap.empty : H V) k = none := by
  rw [show (PartialMap.empty : H V) = ∅ from rfl, LawfulPartialMap.get?_empty (M := H) k]

theorem singletonMap_get?_eq_some {K V : Type} {H : Type → Type}
    [LawfulPartialMap H K] [DecidableEq K] (k : K) (v : V) :
    PartialMap.get? (M := H) (singletonMap k v) k = some v := by
  dsimp only [singletonMap]
  exact LawfulPartialMap.get?_insert_eq (M := H) rfl

theorem singletonMap_get?_eq_none {K V : Type} {H : Type → Type}
    [LawfulPartialMap H K] [DecidableEq K] {k₁ k₂ : K} (v : V) (hne : k₁ ≠ k₂) :
    PartialMap.get? (M := H) (singletonMap k₁ v) k₂ = none := by
  dsimp only [singletonMap]
  rw [LawfulPartialMap.get?_insert_ne (M := H) hne]
  exact emptyMap_get? k₂

theorem singletonMap_delete_eq_empty {K V : Type} {H : Type → Type}
    [LawfulPartialMap H K] [DecidableEq K] (k : K) (v : V) :
    PartialMap.delete (M := H) (singletonMap k v) k = (PartialMap.empty : H V) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro k'
  by_cases hk : k' = k
  · subst hk
    rw [LawfulPartialMap.get?_delete_eq (M := H) rfl, emptyMap_get?]
  · rw [LawfulPartialMap.get?_delete_ne (M := H) (Ne.symm hk),
      singletonMap_get?_eq_none v (Ne.symm hk), emptyMap_get?]

end SingletonMap

end LeanDev.Examples.Lib.GhostKit
