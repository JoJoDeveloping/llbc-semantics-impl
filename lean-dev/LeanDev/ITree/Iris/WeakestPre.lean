/-
  Coinductive Greatest-Fixpoint Weakest Precondition for Constructive Interaction Trees
  (`LeanDev/ITree/Iris/WeakestPre.lean`).

  Provides:
  - Canonical `InvGF` ghost functor bundle and non-mask-changing `fupd` helper lemmas.
  - `MagicSpecs`, `HoareMagicSpec`, and `HasMagicSpecs` over an effect signature `E : Effect`.
  - Greatest-fixpoint weakest precondition `wpWith` / `wp` / `wpMWith` / `wpM` / `wpPureWith` / `wpPure`.
  - Unfolding equations, `fupd` absorption, Iris ProofMode instances, linear wand & mask
    monotonicity, monadic bind equality, loop invariant rule (`iloeb`), mutual recursion
    unfolding (`ITree.mrec`), and Hoare-spec introduction rules.
-/
import LeanDev.ITree.ITree
import Iris.BI
import Iris.BI.Lib.Fixpoint
import Iris.Std.CoPset
import Iris.Instances.IProp
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.Invariants
import Iris.ProofMode

namespace LeanDev.ITree.Iris

open LeanDev.ITree
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE
open _root_.Iris.OFE _root_.Iris.ProofMode

/-! ## 1. Canonical Ghost Bundle (`InvGF`) & Fancy-Update Helpers -/

section CanonicalInvGF

/-- Minimal canonical `BundledGFunctors` bundle supporting Iris invariants and fancy updates
    (`InvGpreS InvGF`). -/
def InvGF : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | _ => ⟨constOF Unit⟩

instance instInvGpreS_InvGF : InvGpreS InvGF where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3

end CanonicalInvGF

section FUpdHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {M : CoPset}

theorem fupd_idem_eq {P : IProp GF} :
    iprop(|={M}=> |={M}=> P) = iprop(|={M}=> P) :=
  BIBase.BiEntails.to_eq fupd_idem

theorem fupd_intro_wand {P : IProp GF} :
    ⊢ P ={M}=∗ P :=
  entails_wand fupd_intro

theorem fupd_wand_wand {P Q : IProp GF} :
    ⊢ (P -∗ Q) -∗ (|={M}=> P) ={M}=∗ Q :=
  entails_wand (wand_intro fupd_wand_left)

theorem fupd_wand_fupd_wand {P Q : IProp GF} :
    ⊢ (P ={M}=∗ Q) -∗ (|={M}=> P) ={M}=∗ Q :=
  entails_wand (wand_intro (fupd_wand_left.trans fupd_trans))

theorem fupd_false_wand {P : IProp GF} :
    P ⊢ (|={M}=> False) ={M}=∗ False :=
  wand_intro sep_elim_right

end FUpdHelpers

/-! ## 2. Effect-Indexed Magic Specifications (`MagicSpecs`, `HoareMagicSpec`, `HasMagicSpecs`) -/

section MagicSpecsDef

/-- Predicate-transformer specifications for external effects `E : Effect.{0}` in `IProp GF`.
    Each effect query `i : E.I` at mask `M : CoPset` transforms a continuation postcondition
    `Ψ : E.O i → IProp GF` into `IProp GF`, satisfying non-expansiveness, fancy-update wand,
    fancy-update absorption, and mask monotonicity. -/
structure MagicSpecs {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF]
    (E : Effect.{0}) where
  run : (i : E.I) → CoPset → (E.O i → IProp GF) → IProp GF
  ne : ∀ (i : E.I) (M : CoPset) (n : Nat) {Ψ₁ Ψ₂ : E.O i → IProp GF},
    (∀ o, Ψ₁ o ≡{n}≡ Ψ₂ o) → run i M Ψ₁ ≡{n}≡ run i M Ψ₂
  wand_fupd : ∀ (i : E.I) (M : CoPset) (Ψ₁ Ψ₂ : E.O i → IProp GF),
    ⊢ (∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ run i M Ψ₁ ={M}=∗ run i M Ψ₂
  fupd_absorb : ∀ (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF),
    iprop(|={M}=> run i M Ψ) ⊢ run i M Ψ
  mask_mono : ∀ (i : E.I) {M₁ M₂ : CoPset}, M₁ ⊆ M₂ → ∀ (Ψ : E.O i → IProp GF),
    run i M₁ Ψ ⊢ run i M₂ Ψ

namespace MagicSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : Effect.{0}}

theorem wand (MSpecs : MagicSpecs GF E) (i : E.I) (M : CoPset)
    (Ψ₁ Ψ₂ : E.O i → IProp GF) :
    ⊢ (∀ o, Ψ₁ o -∗ Ψ₂ o) -∗ MSpecs.run i M Ψ₁ -∗ MSpecs.run i M Ψ₂ := by
  iintro Hw H
  ihave H' : (|={M}=> MSpecs.run i M Ψ₂) $$ [Hw H]
  · iapply (MSpecs.wand_fupd i M Ψ₁ Ψ₂) $$ [Hw] H
    iintro %o Ho
    iapply fupd_intro_wand
    iapply Hw $$ Ho
  exact MSpecs.fupd_absorb i M Ψ₂

theorem fupd_absorb_eq (MSpecs : MagicSpecs GF E) (i : E.I) (M : CoPset)
    (Ψ : E.O i → IProp GF) :
    iprop(|={M}=> MSpecs.run i M Ψ) = MSpecs.run i M Ψ :=
  BIBase.BiEntails.to_eq ⟨MSpecs.fupd_absorb i M Ψ, fupd_intro⟩

theorem run_fupd (MSpecs : MagicSpecs GF E) (i : E.I) (M : CoPset)
    (Ψ : E.O i → IProp GF) :
    MSpecs.run i M (fun o => iprop(|={M}=> Ψ o)) = MSpecs.run i M Ψ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · refine .trans ?_ (MSpecs.fupd_absorb i M Ψ)
    iintro H
    iapply (MSpecs.wand_fupd i M (fun o => iprop(|={M}=> Ψ o)) Ψ) $$ [] H
    iintro %o Ho
    iexact Ho
  · iintro H
    iapply (MSpecs.wand i M Ψ (fun o => iprop(|={M}=> Ψ o))) $$ [] H
    iintro %o Ho
    imodintro
    iexact Ho

/-- Empty effect specification table: every external query yields `|={M}=> False`. -/
def empty : MagicSpecs GF E where
  run _ M _ := iprop(|={M}=> False)
  ne _ _ _ _ _ _ := .rfl
  wand_fupd _ _ _ _ :=
    wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
  fupd_absorb _ _ _ := by rw [fupd_idem_eq]
  mask_mono _ _ _ hsub _ := fupd_mask_mono hsub

instance : Inhabited (MagicSpecs GF E) := ⟨MagicSpecs.empty⟩

end MagicSpecs

/-- Hoare-pair specification of an effect operation `i : E.I`, quantified over `Idx : Type`. -/
structure HoareMagicSpec (GF : BundledGFunctors) (E : Effect.{0}) (i : E.I) where
  Idx : Type
  Pre : Idx → IProp GF
  Post : Idx → E.O i → IProp GF

namespace HoareMagicSpec

/-- Non-indexed Hoare-pair specification for an effect operation `i : E.I`. -/
def mkSimple {GF : BundledGFunctors} {E : Effect.{0}} {i : E.I}
    (Pre : IProp GF) (Post : E.O i → IProp GF) : HoareMagicSpec GF E i where
  Idx := Unit
  Pre _ := Pre
  Post _ := Post

/-- Pure non-indexed Hoare-pair specification for an effect operation `i : E.I`. -/
def mkPure {GF : BundledGFunctors} {E : Effect.{0}} {i : E.I}
    (pre : Prop) (post : E.O i → Prop) : HoareMagicSpec GF E i :=
  mkSimple iprop(⌜pre⌝) (fun o => iprop(⌜post o⌝))

end HoareMagicSpec

namespace MagicSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : Effect.{0}}

/-- Build a `MagicSpecs` table from a partial map of `HoareMagicSpec`s
    (unmapped operations yield `|={M}=> False`). -/
def ofHoare (tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)) : MagicSpecs GF E where
  run i M Ψ :=
    match tbl i with
    | some s => iprop(|={M}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Ψ o))
    | none => iprop(|={M}=> False)
  ne i M n Ψ₁ Ψ₂ hΨ := by
    cases tbl i with
    | none => exact .rfl
    | some s =>
      refine BIFUpdate.ne.ne (exists_ne fun idx => sep_ne.ne .rfl ?_)
      exact forall_ne fun o => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ o))
  wand_fupd i M Ψ₁ Ψ₂ := by
    cases tbl i with
    | none =>
      exact wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
    | some s =>
      iintro Hw H
      imod H
      icases H with ⟨%idx, HPre, HPost⟩
      imodintro
      imodintro
      iexists idx
      isplitl [HPre]
      · iexact HPre
      · iintro %o HPo
        ihave Ho := HPost $$ %o HPo
        imod Ho
        iapply Hw $$ Ho
  fupd_absorb i M Ψ := by
    cases tbl i <;> simp only [fupd_idem_eq] <;> exact .rfl
  mask_mono i {M₁ M₂} hsub Ψ := by
    cases tbl i with
    | none => exact fupd_mask_mono hsub
    | some s =>
      refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun idx => sep_mono_right ?_))
      exact forall_mono fun o => wand_mono_right (fupd_mask_mono hsub)

/-- Build a `MagicSpecs` table from a total family of `HoareMagicSpec`s. -/
def ofHoareAll (tbl : ∀ i : E.I, HoareMagicSpec GF E i) : MagicSpecs GF E :=
  ofHoare (fun i => some (tbl i))

end MagicSpecs

/-- Carrier typeclass for ambient `MagicSpecs` over `E : Effect.{0}` (intentionally has NO global
    instance). `pureShr` records whether ambient region abstractions additionally support
    shared-token release. -/
class HasMagicSpecs {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF] (E : Effect.{0}) where
  mspecs : MagicSpecs GF E
  pureShr : Bool := Bool.true

/-- Read `pureShr` from the ambient `[HasMagicSpecs GF E]` instance. -/
abbrev pureShrM {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF]
    (E : Effect.{0}) [s : HasMagicSpecs GF E] : Bool :=
  s.pureShr

end MagicSpecsDef

/-! ## 3. Greatest-Fixpoint Weakest Precondition (`wpWithAbort`, `wpWithFail`, `wpWith`, `wp`) -/

section FixpointDef

instance instOFEITree {E : Effect.{0}} {R : Type} : OFE (ITree E R) := OFE.ofDiscrete _

/-- Bundled failure postconditions for `BaseE` (`unwind` and `abort`; `ub` is always `False`). -/
structure FailPost (GF : BundledGFunctors) where
  onUnwind : IProp GF
  onAbort  : IProp GF

def FailPost.none {GF : BundledGFunctors} : FailPost GF :=
  ⟨iprop(False), iprop(False)⟩

def FailPost.unwindOnly {GF : BundledGFunctors} (Φ_u : IProp GF) : FailPost GF :=
  ⟨Φ_u, iprop(False)⟩

def FailPost.allowAbort {GF : BundledGFunctors} (Φ_u : IProp GF) : FailPost GF :=
  ⟨Φ_u, iprop(True)⟩

def FailPost.allowAll {GF : BundledGFunctors} : FailPost GF :=
  ⟨iprop(True), iprop(True)⟩

@[simp] theorem FailPost.none_onUnwind {GF : BundledGFunctors} :
    (FailPost.none (GF := GF)).onUnwind = iprop(False) := rfl

@[simp] theorem FailPost.none_onAbort {GF : BundledGFunctors} :
    (FailPost.none (GF := GF)).onAbort = iprop(False) := rfl

@[simp] theorem FailPost.unwindOnly_onUnwind {GF : BundledGFunctors} (Φ_u : IProp GF) :
    (FailPost.unwindOnly Φ_u).onUnwind = Φ_u := rfl

@[simp] theorem FailPost.unwindOnly_onAbort {GF : BundledGFunctors} (Φ_u : IProp GF) :
    (FailPost.unwindOnly Φ_u).onAbort = iprop(False) := rfl

@[simp] theorem FailPost.allowAbort_onUnwind {GF : BundledGFunctors} (Φ_u : IProp GF) :
    (FailPost.allowAbort Φ_u).onUnwind = Φ_u := rfl

@[simp] theorem FailPost.allowAbort_onAbort {GF : BundledGFunctors} (Φ_u : IProp GF) :
    (FailPost.allowAbort Φ_u).onAbort = iprop(True) := rfl

@[simp] theorem FailPost.allowAll_onUnwind {GF : BundledGFunctors} :
    (FailPost.allowAll (GF := GF)).onUnwind = iprop(True) := rfl

@[simp] theorem FailPost.allowAll_onAbort {GF : BundledGFunctors} :
    (FailPost.allowAll (GF := GF)).onAbort = iprop(True) := rfl

/-- One-step pre-fixpoint functional for `ITree (BaseE ⊕ₑ E) R` weakest precondition in `IProp GF`.
    Mask `M`, unwind postcondition `Φ_unwind`, abort postcondition `Φ_abort`, and return
    postcondition `Φ` stay fixed across recursive steps. -/
def wpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_unwind Φ_abort : IProp GF) (Φ : R → IProp GF)
    (X : ITree (BaseE ⊕ₑ E) R → IProp GF) (t : ITree (BaseE ⊕ₑ E) R) : IProp GF :=
  match t.unfold with
  | .ret r => iprop(|={M}=> Φ r)
  | .later t' => iprop(|={M}=> ▷ X t')
  | .vis i k =>
    match i, k with
    | .inl .unwind, _ => iprop(|={M}=> Φ_unwind)
    | .inl .abort, _  => iprop(|={M}=> Φ_abort)
    | .inl .ub, _     => iprop(|={M}=> False)
    | .inr e, k       => iprop(|={M}=> MSpecs.run e M (fun o => X (k o)))

instance instNonExpansiveWpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_unwind Φ_abort : IProp GF) (Φ : R → IProp GF) :
    OFE.NonExpansive (wpPre (GF := GF) MSpecs M Φ_unwind Φ_abort Φ) where
  ne {_ _ _} hX t := by
    dsimp only [wpPre]
    cases t.unfold with
    | ret r => exact .rfl
    | later t' => exact BIFUpdate.ne.ne (later_ne.ne (hX t'))
    | vis i k =>
      cases i with
      | inl b => cases b <;> exact .rfl
      | inr e => exact BIFUpdate.ne.ne (MSpecs.ne e M _ (fun o => hX (k o)))

instance instBIMonoPredWpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_unwind Φ_abort : IProp GF) (Φ : R → IProp GF) :
    BIMonoPred (wpPre (GF := GF) MSpecs M Φ_unwind Φ_abort Φ) where
  mono_pred {X Y _ _} := by
    iintro #HXY %t Ht
    dsimp only [wpPre]
    cases t.unfold with
    | ret r => iexact Ht
    | later t' =>
      imod Ht
      imodintro
      inext
      iapply HXY $$ Ht
    | vis i k =>
      cases i with
      | inl b => cases b <;> iexact Ht
      | inr e =>
        imod Ht
        imodintro
        iapply (MSpecs.wand e M) $$ [] Ht
        iintro %o Ho
        iapply HXY $$ Ho
  mono_pred_ne {X _} :=
    { ne := fun {_} t₁ t₂ ht => by
        obtain rfl : t₁ = t₂ := ht
        exact .rfl }

/-- Parameterized greatest-fixpoint weakest precondition for `ITree (BaseE ⊕ₑ E) R` in `IProp GF`
    with explicit `Φ_unwind` and `Φ_abort` postconditions. -/
def wpWithAbort {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_unwind Φ_abort : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  bi_greatest_fixpoint (wpPre MSpecs M Φ_unwind Φ_abort Φ) t

instance instNonExpansiveWpWithAbort {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_unwind Φ_abort : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) :
    OFE.NonExpansive (wpWithAbort (GF := GF) MSpecs M Φ_unwind Φ_abort t) where
  ne {_ Φ₁ Φ₂} hΦ := by
    refine exists_ne fun _ => sep_ne.ne (intuitionistically_ne.ne (forall_ne fun t' => ?_)) .rfl
    refine wand_ne.ne .rfl ?_
    dsimp only [wpPre]
    cases t'.unfold with
    | ret r => exact BIFUpdate.ne.ne (hΦ r)
    | later _ => exact .rfl
    | vis i _ => cases i with | inl b => cases b <;> exact .rfl | inr _ => exact .rfl

/-- Weakest precondition parameterized by a bundled `FailPost GF` failure postcondition. -/
abbrev wpWithFail {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort MSpecs M Φ_fail.onUnwind Φ_fail.onAbort t Φ

instance instNonExpansiveWpWithFail {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (t : ITree (BaseE ⊕ₑ E) R) :
    OFE.NonExpansive (wpWithFail (GF := GF) MSpecs M Φ_fail t) :=
  instNonExpansiveWpWithAbort MSpecs M Φ_fail.onUnwind Φ_fail.onAbort t

/-- Ambient `[HasMagicSpecs GF E]` weakest precondition with explicit `Φ_unwind` and `Φ_abort`. -/
abbrev wpMWithAbort {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} [HasMagicSpecs GF E] {R : Type}
    (M : CoPset) (Φ_unwind Φ_abort : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort HasMagicSpecs.mspecs M Φ_unwind Φ_abort t Φ

/-- Ambient `[HasMagicSpecs GF E]` weakest precondition with bundled `FailPost GF`. -/
abbrev wpMWithFail {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} [HasMagicSpecs GF E] {R : Type}
    (M : CoPset) (Φ_fail : FailPost GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithFail HasMagicSpecs.mspecs M Φ_fail t Φ

/-- Pure (`EmptyE`) weakest precondition with explicit `Φ_unwind` and `Φ_abort`. -/
abbrev wpPureWithAbort {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset) (Φ_unwind Φ_abort : IProp GF)
    (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort MagicSpecs.empty M Φ_unwind Φ_abort t Φ

/-- Pure (`EmptyE`) weakest precondition with bundled `FailPost GF`. -/
abbrev wpPureWithFail {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset) (Φ_fail : FailPost GF)
    (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithFail MagicSpecs.empty M Φ_fail t Φ

/-- Backwards-compatible alias disallowing non-unwinding abort (`Φ_abort := False`). -/
abbrev wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort MSpecs M Φ_panic iprop(False) t Φ

instance instNonExpansiveWpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) :
    OFE.NonExpansive (wpWith (GF := GF) MSpecs M Φ_panic t) :=
  instNonExpansiveWpWithAbort MSpecs M Φ_panic iprop(False) t

/-- Strict functional-correctness WP disallowing unwind, abort, and UB. -/
abbrev wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort MSpecs M iprop(False) iprop(False) t Φ

/-- Ambient `[HasMagicSpecs GF E]` weakest precondition with explicit unwind/panic postcondition
    (`Φ_abort := False`). -/
abbrev wpMWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} [HasMagicSpecs GF E] {R : Type}
    (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith HasMagicSpecs.mspecs M Φ_panic t Φ

/-- Ambient `[HasMagicSpecs GF E]` weakest precondition disallowing unwind and abort. -/
abbrev wpM {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} [HasMagicSpecs GF E] {R : Type}
    (M : CoPset) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wp HasMagicSpecs.mspecs M t Φ

/-- Pure (`EmptyE`) weakest precondition with explicit unwind/panic postcondition (`Φ_abort := False`). -/
abbrev wpPureWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith MagicSpecs.empty M Φ_panic t Φ

/-- Pure (`EmptyE`) weakest precondition disallowing unwind and abort. -/
abbrev wpPure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset)
    (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wp MagicSpecs.empty M t Φ

end FixpointDef

/-! ## 4. Unfolding Equations, `fupd` Absorption, and Coinduction -/

section Unfolding

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset}
  {Φ_unwind Φ_abort Φ_panic : IProp GF} {Φ_fail : FailPost GF} {R : Type}

/-- Exact greatest-fixpoint unfolding of `wpWithAbort`. -/
theorem wpWithAbort_unfold_eq (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ =
      wpPre MSpecs M Φ_unwind Φ_abort Φ (fun t' => wpWithAbort MSpecs M Φ_unwind Φ_abort t' Φ) t :=
  greatest_fixpoint_unfold (F := wpPre MSpecs M Φ_unwind Φ_abort Φ) (x := t)

theorem wpWithFail_unfold_eq (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail t Φ =
      wpPre MSpecs M Φ_fail.onUnwind Φ_fail.onAbort Φ
        (fun t' => wpWithFail MSpecs M Φ_fail t' Φ) t :=
  wpWithAbort_unfold_eq t Φ

/-- Exact greatest-fixpoint unfolding of `wpWith`. -/
theorem wpWith_unfold_eq (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic t Φ =
      wpPre MSpecs M Φ_panic iprop(False) Φ (fun t' => wpWith MSpecs M Φ_panic t' Φ) t :=
  wpWithAbort_unfold_eq t Φ

@[simp] theorem wpWithAbort_ret (r : R) (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (.ret r) Φ = iprop(|={M}=> Φ r) := by
  rw [wpWithAbort_unfold_eq]; simp [wpPre]

@[simp] theorem wpWithFail_ret (r : R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (.ret r) Φ = iprop(|={M}=> Φ r) :=
  wpWithAbort_ret r Φ

@[simp] theorem wpWith_ret (r : R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.ret r) Φ = iprop(|={M}=> Φ r) :=
  wpWithAbort_ret r Φ

@[simp] theorem wp_ret (r : R) (Φ : R → IProp GF) :
    wp MSpecs M (.ret r) Φ = iprop(|={M}=> Φ r) :=
  wpWithAbort_ret r Φ

@[simp] theorem wpWithAbort_later (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (.later t') Φ =
      iprop(|={M}=> ▷ wpWithAbort MSpecs M Φ_unwind Φ_abort t' Φ) := by
  rw [wpWithAbort_unfold_eq]; simp [wpPre]

@[simp] theorem wpWithFail_later (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (.later t') Φ =
      iprop(|={M}=> ▷ wpWithFail MSpecs M Φ_fail t' Φ) :=
  wpWithAbort_later t' Φ

@[simp] theorem wpWith_later (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.later t') Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic t' Φ) :=
  wpWithAbort_later t' Φ

@[simp] theorem wp_later (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp MSpecs M (.later t') Φ = iprop(|={M}=> ▷ wp MSpecs M t' Φ) :=
  wpWithAbort_later t' Φ

@[simp] theorem wpWithAbort_vis_unwind (k : (BaseE ⊕ₑ E).O (.inl .unwind) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (.vis (.inl .unwind) k) Φ = iprop(|={M}=> Φ_unwind) := by
  rw [wpWithAbort_unfold_eq]; dsimp only [wpPre]; erw [unfold_vis]

@[simp] theorem wpWithFail_vis_unwind (k : (BaseE ⊕ₑ E).O (.inl .unwind) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (.vis (.inl .unwind) k) Φ = iprop(|={M}=> Φ_fail.onUnwind) :=
  wpWithAbort_vis_unwind k Φ

@[simp] theorem wpWith_vis_unwind (k : (BaseE ⊕ₑ E).O (.inl .unwind) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inl .unwind) k) Φ = iprop(|={M}=> Φ_panic) :=
  wpWithAbort_vis_unwind k Φ

@[simp] theorem wp_vis_unwind (k : (BaseE ⊕ₑ E).O (.inl .unwind) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inl .unwind) k) Φ = iprop(|={M}=> False) :=
  wpWithAbort_vis_unwind k Φ

@[simp] theorem wpWith_vis_panic (k : (BaseE ⊕ₑ E).O (.inl .panic) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inl .panic) k) Φ = iprop(|={M}=> Φ_panic) :=
  wpWithAbort_vis_unwind k Φ

@[simp] theorem wp_vis_panic (k : (BaseE ⊕ₑ E).O (.inl .panic) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inl .panic) k) Φ = iprop(|={M}=> False) :=
  wpWithAbort_vis_unwind k Φ

@[simp] theorem wpWithAbort_unwind (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_unwind) := by
  rw [unwind_sumE]; exact wpWithAbort_vis_unwind PEmpty.elim Φ

@[simp] theorem wpWithFail_unwind (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_fail.onUnwind) :=
  wpWithAbort_unwind Φ

@[simp] theorem wpWith_unwind (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> Φ_panic) :=
  wpWithAbort_unwind Φ

@[simp] theorem wp_unwind (Φ : R → IProp GF) :
    wp MSpecs M (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_unwind Φ

@[simp] theorem wpWith_panic (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> Φ_panic) :=
  wpWithAbort_unwind Φ

@[simp] theorem wp_panic (Φ : R → IProp GF) :
    wp MSpecs M (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_unwind Φ

@[simp] theorem wpWithAbort_vis_abort (k : (BaseE ⊕ₑ E).O (.inl .abort) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (.vis (.inl .abort) k) Φ = iprop(|={M}=> Φ_abort) := by
  rw [wpWithAbort_unfold_eq]; dsimp only [wpPre]; erw [unfold_vis]

@[simp] theorem wpWithFail_vis_abort (k : (BaseE ⊕ₑ E).O (.inl .abort) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (.vis (.inl .abort) k) Φ = iprop(|={M}=> Φ_fail.onAbort) :=
  wpWithAbort_vis_abort k Φ

@[simp] theorem wpWith_vis_abort (k : (BaseE ⊕ₑ E).O (.inl .abort) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inl .abort) k) Φ = iprop(|={M}=> False) :=
  wpWithAbort_vis_abort k Φ

@[simp] theorem wp_vis_abort (k : (BaseE ⊕ₑ E).O (.inl .abort) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inl .abort) k) Φ = iprop(|={M}=> False) :=
  wpWithAbort_vis_abort k Φ

@[simp] theorem wpWithAbort_abort (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_abort) := by
  rw [abort_sumE]; exact wpWithAbort_vis_abort PEmpty.elim Φ

@[simp] theorem wpWithFail_abort (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_fail.onAbort) :=
  wpWithAbort_abort Φ

@[simp] theorem wpWith_abort (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_abort Φ

@[simp] theorem wp_abort (Φ : R → IProp GF) :
    wp MSpecs M (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_abort Φ

@[simp] theorem wpWithAbort_vis_ub (k : (BaseE ⊕ₑ E).O (.inl .ub) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (.vis (.inl .ub) k) Φ = iprop(|={M}=> False) := by
  rw [wpWithAbort_unfold_eq]; dsimp only [wpPre]; erw [unfold_vis]

@[simp] theorem wpWithFail_vis_ub (k : (BaseE ⊕ₑ E).O (.inl .ub) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (.vis (.inl .ub) k) Φ = iprop(|={M}=> False) :=
  wpWithAbort_vis_ub k Φ

@[simp] theorem wpWith_vis_ub (k : (BaseE ⊕ₑ E).O (.inl .ub) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inl .ub) k) Φ = iprop(|={M}=> False) :=
  wpWithAbort_vis_ub k Φ

@[simp] theorem wp_vis_ub (k : (BaseE ⊕ₑ E).O (.inl .ub) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inl .ub) k) Φ = iprop(|={M}=> False) :=
  wpWithAbort_vis_ub k Φ

@[simp] theorem wpWithAbort_ub (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> False) := by
  rw [ub_sumE]; exact wpWithAbort_vis_ub PEmpty.elim Φ

@[simp] theorem wpWithFail_ub (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

@[simp] theorem wpWith_ub (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

@[simp] theorem wp_ub (Φ : R → IProp GF) :
    wp MSpecs M (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

@[simp] theorem wpWithAbort_vis_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (.vis (.inr e) k) Φ =
      MSpecs.run e M (fun o => wpWithAbort MSpecs M Φ_unwind Φ_abort (k o) Φ) := by
  rw [wpWithAbort_unfold_eq]; dsimp only [wpPre]
  erw [unfold_vis]
  exact MSpecs.fupd_absorb_eq e M _

@[simp] theorem wpWithFail_vis_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (.vis (.inr e) k) Φ =
      MSpecs.run e M (fun o => wpWithFail MSpecs M Φ_fail (k o) Φ) :=
  wpWithAbort_vis_inr e k Φ

@[simp] theorem wpWith_vis_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inr e) k) Φ =
      MSpecs.run e M (fun o => wpWith MSpecs M Φ_panic (k o) Φ) :=
  wpWithAbort_vis_inr e k Φ

@[simp] theorem wp_vis_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inr e) k) Φ =
      MSpecs.run e M (fun o => wp MSpecs M (k o) Φ) :=
  wpWithAbort_vis_inr e k Φ

@[simp] theorem wpWithAbort_trigger_inr (e : E.I) (Φ : E.O e → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ =
      MSpecs.run e M Φ := by
  have ht : (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e : ITree (BaseE ⊕ₑ E) (E.O e)) =
      ITree.vis (Sum.inr e) (fun o : E.O e => ITree.ret o) := rfl
  rw [ht, wpWithAbort_vis_inr]
  simp only [wpWithAbort_ret, MSpecs.run_fupd]

@[simp] theorem wpWithFail_trigger_inr (e : E.I) (Φ : E.O e → IProp GF) :
    wpWithFail MSpecs M Φ_fail (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ =
      MSpecs.run e M Φ :=
  wpWithAbort_trigger_inr e Φ

@[simp] theorem wpWith_trigger_inr (e : E.I) (Φ : E.O e → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ =
      MSpecs.run e M Φ :=
  wpWithAbort_trigger_inr e Φ

@[simp] theorem wp_trigger_inr (e : E.I) (Φ : E.O e → IProp GF) :
    wp MSpecs M (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ = MSpecs.run e M Φ :=
  wpWithAbort_trigger_inr e Φ

/-- Fancy-update absorption before `wpWithAbort`. -/
@[simp] theorem fupd_wpWithAbort (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ) =
      wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := by
  apply BIBase.BiEntails.to_eq
  refine ⟨?_, fupd_intro⟩
  rw [wpWithAbort_unfold_eq]
  dsimp only [wpPre]
  cases t.unfold with
  | ret r => rw [fupd_idem_eq]
  | later t' => rw [fupd_idem_eq]
  | vis i k =>
    cases i with
    | inl b => cases b <;> rw [fupd_idem_eq]
    | inr e => rw [fupd_idem_eq]

@[simp] theorem fupd_wpWithFail (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpWithFail MSpecs M Φ_fail t Φ) = wpWithFail MSpecs M Φ_fail t Φ :=
  fupd_wpWithAbort t Φ

@[simp] theorem fupd_wpMWithFail [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    iprop(|={M}=> wpMWithFail M Φ_fail t Φ) = wpMWithFail M Φ_fail t Φ :=
  fupd_wpWithAbort t Φ

@[simp] theorem fupd_wpWith (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpWith MSpecs M Φ_panic t Φ) = wpWith MSpecs M Φ_panic t Φ :=
  fupd_wpWithAbort t Φ

@[simp] theorem fupd_wp (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wp MSpecs M t Φ) = wp MSpecs M t Φ :=
  fupd_wpWithAbort t Φ

end Unfolding

/-! ## 5. Coinduction, Linear Wand, Fancy-Update Postcondition, and Mask Monotonicity -/

section StructuralRules

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {R : Type}

/-- Coinduction principle for `wpWithAbort` (no `NonExpansive` requirement on `Inv`). -/
theorem wpWithAbort_coind {Φ_unwind Φ_abort : IProp GF} {Φ : R → IProp GF}
    (Inv : ITree (BaseE ⊕ₑ E) R → IProp GF) :
    ⊢ □ (∀ t, Inv t -∗ wpPre MSpecs M Φ_unwind Φ_abort Φ
        (fun t' => iprop(Inv t' ∨ wpWithAbort MSpecs M Φ_unwind Φ_abort t' Φ)) t) -∗
      ∀ t, Inv t -∗ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := by
  letI : NonExpansive Inv := ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
  exact greatest_fixpoint_coind (wpPre MSpecs M Φ_unwind Φ_abort Φ) Inv

theorem wpWithFail_coind {Φ_fail : FailPost GF} {Φ : R → IProp GF}
    (Inv : ITree (BaseE ⊕ₑ E) R → IProp GF) :
    ⊢ □ (∀ t, Inv t -∗ wpPre MSpecs M Φ_fail.onUnwind Φ_fail.onAbort Φ
        (fun t' => iprop(Inv t' ∨ wpWithFail MSpecs M Φ_fail t' Φ)) t) -∗
      ∀ t, Inv t -∗ wpWithFail MSpecs M Φ_fail t Φ :=
  wpWithAbort_coind Inv

/-- Coinduction principle for `wpWith` (no `NonExpansive` requirement on `Inv`). -/
theorem wpWith_coind {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (Inv : ITree (BaseE ⊕ₑ E) R → IProp GF) :
    ⊢ □ (∀ t, Inv t -∗ wpPre MSpecs M Φ_panic iprop(False) Φ
        (fun t' => iprop(Inv t' ∨ wpWith MSpecs M Φ_panic t' Φ)) t) -∗
      ∀ t, Inv t -∗ wpWith MSpecs M Φ_panic t Φ :=
  wpWithAbort_coind Inv

/-- **`WP-wand-fupd`**: unwind, abort, and return postcondition weakening with fancy updates. -/
theorem wpWithAbort_wand_fupd {Φ_unwind₁ Φ_unwind₂ Φ_abort₁ Φ_abort₂ : IProp GF}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_unwind₁ ={M}=∗ Φ_unwind₂) -∗
      (Φ_abort₁ ={M}=∗ Φ_abort₂) -∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗
      wpWithAbort MSpecs M Φ_unwind₁ Φ_abort₁ t Φ₁ -∗
      wpWithAbort MSpecs M Φ_unwind₂ Φ_abort₂ t Φ₂ := by
  let Inv : ITree (BaseE ⊕ₑ E) R → IProp GF := fun t' =>
    iprop((Φ_unwind₁ ={M}=∗ Φ_unwind₂) ∗ (Φ_abort₁ ={M}=∗ Φ_abort₂) ∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) ∗ wpWithAbort MSpecs M Φ_unwind₁ Φ_abort₁ t' Φ₁)
  iintro Hunw Habt Hpost Hwp
  iapply (wpWithAbort_coind (MSpecs := MSpecs) (M := M)
    (Φ_unwind := Φ_unwind₂) (Φ_abort := Φ_abort₂) (Φ := Φ₂) Inv)
    $$ [] %t [Hunw Habt Hpost Hwp]
  · iintro !> %u ⟨Hunw, Habt, Hpost, Hwp⟩
    irevert Hwp
    rw [wpWithAbort_unfold_eq]
    dsimp only [wpPre]
    cases u.unfold with
    | ret r =>
      iintro Hwp
      imod Hwp
      iapply Hpost $$ Hwp
    | later u' =>
      iintro Hwp
      imod Hwp
      imodintro
      inext
      ileft
      dsimp only [Inv]
      iframe Hunw Habt Hpost Hwp
    | vis i k =>
      cases i with
      | inl b =>
        cases b with
        | unwind =>
          iintro Hwp
          imod Hwp
          iapply Hunw $$ Hwp
        | abort =>
          iintro Hwp
          imod Hwp
          iapply Habt $$ Hwp
        | ub =>
          iintro Hwp
          iexact Hwp
      | inr e =>
        iintro Hwp
        imod Hwp
        imodintro
        iapply (MSpecs.wand e M) $$ [Hunw Habt Hpost] Hwp
        iintro %o Ho
        ileft
        dsimp only [Inv]
        iframe Hunw Habt Hpost Ho
  · dsimp only [Inv]
    iframe Hunw Habt Hpost Hwp

theorem wpWithFail_wand_fupd {Φ_fail₁ Φ_fail₂ : FailPost GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_fail₁.onUnwind ={M}=∗ Φ_fail₂.onUnwind) -∗
      (Φ_fail₁.onAbort ={M}=∗ Φ_fail₂.onAbort) -∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗
      wpWithFail MSpecs M Φ_fail₁ t Φ₁ -∗
      wpWithFail MSpecs M Φ_fail₂ t Φ₂ :=
  wpWithAbort_wand_fupd

theorem wpMWithFail_wand_fupd [HasMagicSpecs GF E] {Φ_fail₁ Φ_fail₂ : FailPost GF}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_fail₁.onUnwind ={M}=∗ Φ_fail₂.onUnwind) -∗
      (Φ_fail₁.onAbort ={M}=∗ Φ_fail₂.onAbort) -∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗
      wpMWithFail M Φ_fail₁ t Φ₁ -∗
      wpMWithFail M Φ_fail₂ t Φ₂ :=
  wpWithAbort_wand_fupd

theorem wpWithAbort_wand₃ {Φ_unwind₁ Φ_unwind₂ Φ_abort₁ Φ_abort₂ : IProp GF}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_unwind₁ -∗ Φ_unwind₂) -∗
      (Φ_abort₁ -∗ Φ_abort₂) -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWithAbort MSpecs M Φ_unwind₁ Φ_abort₁ t Φ₁ -∗
      wpWithAbort MSpecs M Φ_unwind₂ Φ_abort₂ t Φ₂ := by
  iintro Hunw Habt Hpost Hwp
  iapply (wpWithAbort_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [Hunw] [Habt] [Hpost] Hwp
  · iintro Hu; imodintro; iapply Hunw $$ Hu
  · iintro Ha; imodintro; iapply Habt $$ Ha
  · iintro %r Hr; imodintro; iapply Hpost $$ Hr

theorem wpWithFail_wand₂ {Φ_fail₁ Φ_fail₂ : FailPost GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_fail₁.onUnwind -∗ Φ_fail₂.onUnwind) -∗
      (Φ_fail₁.onAbort -∗ Φ_fail₂.onAbort) -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWithFail MSpecs M Φ_fail₁ t Φ₁ -∗
      wpWithFail MSpecs M Φ_fail₂ t Φ₂ :=
  wpWithAbort_wand₃

theorem wpMWithFail_wand₂ [HasMagicSpecs GF E] {Φ_fail₁ Φ_fail₂ : FailPost GF}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_fail₁.onUnwind -∗ Φ_fail₂.onUnwind) -∗
      (Φ_fail₁.onAbort -∗ Φ_fail₂.onAbort) -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpMWithFail M Φ_fail₁ t Φ₁ -∗
      wpMWithFail M Φ_fail₂ t Φ₂ :=
  wpWithAbort_wand₃

/-- **`WP-wand`**: linear return postcondition weakening for `wpWithAbort`. -/
theorem wpWithAbort_wand {Φ_unwind Φ_abort : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₁ -∗
      wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₂ := by
  iintro Hpost Hwp
  iapply (wpWithAbort_wand₃ (MSpecs := MSpecs) (M := M)) $$ [] [] Hpost Hwp
  · iintro Hu; iexact Hu
  · iintro Ha; iexact Ha

theorem wpWithFail_wand {Φ_fail : FailPost GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWithFail MSpecs M Φ_fail t Φ₁ -∗
      wpWithFail MSpecs M Φ_fail t Φ₂ :=
  wpWithAbort_wand

theorem wpMWithFail_wand [HasMagicSpecs GF E] {Φ_fail : FailPost GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpMWithFail M Φ_fail t Φ₁ -∗
      wpMWithFail M Φ_fail t Φ₂ :=
  wpWithAbort_wand

/-- **`WP-wand-fupd`** for `wpWith`. -/
theorem wpWith_wand_fupd {Φ_panic₁ Φ_panic₂ : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_panic₁ ={M}=∗ Φ_panic₂) -∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗
      wpWith MSpecs M Φ_panic₁ t Φ₁ -∗
      wpWith MSpecs M Φ_panic₂ t Φ₂ := by
  iintro Hpanic Hpost Hwp
  iapply (wpWithAbort_wand_fupd (MSpecs := MSpecs) (M := M)) $$ Hpanic [] Hpost Hwp
  iintro %Hfalse; exact False.elim Hfalse

theorem wpWith_wand₂ {Φ_panic₁ Φ_panic₂ : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_panic₁ -∗ Φ_panic₂) -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWith MSpecs M Φ_panic₁ t Φ₁ -∗
      wpWith MSpecs M Φ_panic₂ t Φ₂ := by
  iintro Hpanic Hpost Hwp
  iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [Hpanic] [Hpost] Hwp
  · iintro Hp; imodintro; iapply Hpanic $$ Hp
  · iintro %r Hr; imodintro; iapply Hpost $$ Hr

/-- **`WP-wand`**: linear postcondition weakening for `wpWith`. -/
theorem wpWith_wand {Φ_panic : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWith MSpecs M Φ_panic t Φ₁ -∗
      wpWith MSpecs M Φ_panic t Φ₂ :=
  wpWithAbort_wand

theorem wp_wand_fupd {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗ wp MSpecs M t Φ₁ -∗ wp MSpecs M t Φ₂ := by
  iintro Hpost Hwp
  iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [] Hpost Hwp
  iintro %Hfalse; exact False.elim Hfalse

theorem wp_wand {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp MSpecs M t Φ₁ -∗ wp MSpecs M t Φ₂ :=
  wpWithAbort_wand

theorem wpWithAbort_mono {Φ_unwind Φ_abort : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₁ ⊢ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₂ := by
  iintro Hwp
  iapply wpWithAbort_wand $$ [] Hwp
  iintro %r Hr
  exact h r

theorem wpWithFail_mono {Φ_fail : FailPost GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpWithFail MSpecs M Φ_fail t Φ₁ ⊢ wpWithFail MSpecs M Φ_fail t Φ₂ :=
  wpWithAbort_mono h

theorem wpMWithFail_mono [HasMagicSpecs GF E] {Φ_fail : FailPost GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpMWithFail M Φ_fail t Φ₁ ⊢ wpMWithFail M Φ_fail t Φ₂ :=
  wpWithAbort_mono h

theorem wpWith_mono {Φ_panic : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpWith MSpecs M Φ_panic t Φ₁ ⊢ wpWith MSpecs M Φ_panic t Φ₂ :=
  wpWithAbort_mono h

theorem wp_mono {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wp MSpecs M t Φ₁ ⊢ wp MSpecs M t Φ₂ :=
  wpWithAbort_mono h

/-- Fancy-update absorption in the postcondition of `wpWithAbort`. -/
@[simp] theorem wpWithAbort_fupd {Φ_unwind Φ_abort : IProp GF}
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort t (fun r => iprop(|={M}=> Φ r)) =
      wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · iintro Hwp
    iapply (wpWithAbort_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [] [] [] Hwp
    · iapply fupd_intro_wand
    · iapply fupd_intro_wand
    · iintro %r Hr; iexact Hr
  · exact wpWithAbort_mono fun _ => fupd_intro

@[simp] theorem wpWithFail_fupd {Φ_fail : FailPost GF}
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail t (fun r => iprop(|={M}=> Φ r)) =
      wpWithFail MSpecs M Φ_fail t Φ :=
  wpWithAbort_fupd t Φ

@[simp] theorem wpMWithFail_fupd [HasMagicSpecs GF E] {Φ_fail : FailPost GF}
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpMWithFail M Φ_fail t (fun r => iprop(|={M}=> Φ r)) = wpMWithFail M Φ_fail t Φ :=
  wpWithAbort_fupd t Φ

@[simp] theorem wpWith_fupd {Φ_panic : IProp GF} (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic t (fun r => iprop(|={M}=> Φ r)) = wpWith MSpecs M Φ_panic t Φ :=
  wpWithAbort_fupd t Φ

@[simp] theorem wp_fupd (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp MSpecs M t (fun r => iprop(|={M}=> Φ r)) = wp MSpecs M t Φ :=
  wpWithAbort_fupd t Φ

theorem wpWithAbort_frame_l {Φ_unwind Φ_abort P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    P ∗ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ ⊢
      wpWithAbort MSpecs M Φ_unwind Φ_abort t (fun r => iprop(P ∗ Φ r)) := by
  iintro ⟨HP, Hwp⟩
  iapply wpWithAbort_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HP HΦ

theorem wpWithAbort_frame_r {Φ_unwind Φ_abort P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ ∗ P ⊢
      wpWithAbort MSpecs M Φ_unwind Φ_abort t (fun r => iprop(Φ r ∗ P)) := by
  iintro ⟨Hwp, HP⟩
  iapply wpWithAbort_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HΦ HP

theorem wpWithFail_frame_l {Φ_fail : FailPost GF} {P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    P ∗ wpWithFail MSpecs M Φ_fail t Φ ⊢
      wpWithFail MSpecs M Φ_fail t (fun r => iprop(P ∗ Φ r)) :=
  wpWithAbort_frame_l

theorem wpWithFail_frame_r {Φ_fail : FailPost GF} {P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWithFail MSpecs M Φ_fail t Φ ∗ P ⊢
      wpWithFail MSpecs M Φ_fail t (fun r => iprop(Φ r ∗ P)) :=
  wpWithAbort_frame_r

theorem wpMWithFail_frame_l [HasMagicSpecs GF E] {Φ_fail : FailPost GF} {P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    P ∗ wpMWithFail M Φ_fail t Φ ⊢ wpMWithFail M Φ_fail t (fun r => iprop(P ∗ Φ r)) :=
  wpWithAbort_frame_l

theorem wpMWithFail_frame_r [HasMagicSpecs GF E] {Φ_fail : FailPost GF} {P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpMWithFail M Φ_fail t Φ ∗ P ⊢ wpMWithFail M Φ_fail t (fun r => iprop(Φ r ∗ P)) :=
  wpWithAbort_frame_r

theorem wpWith_frame_l {Φ_panic P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    P ∗ wpWith MSpecs M Φ_panic t Φ ⊢ wpWith MSpecs M Φ_panic t (fun r => iprop(P ∗ Φ r)) :=
  wpWithAbort_frame_l

theorem wpWith_frame_r {Φ_panic P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWith MSpecs M Φ_panic t Φ ∗ P ⊢ wpWith MSpecs M Φ_panic t (fun r => iprop(Φ r ∗ P)) :=
  wpWithAbort_frame_r

theorem wp_frame_l {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    P ∗ wp MSpecs M t Φ ⊢ wp MSpecs M t (fun r => iprop(P ∗ Φ r)) :=
  wpWithAbort_frame_l

theorem wp_frame_r {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MSpecs M t Φ ∗ P ⊢ wp MSpecs M t (fun r => iprop(Φ r ∗ P)) :=
  wpWithAbort_frame_r

/-- Mask monotonicity for `wpWithAbort`: if `M₁ ⊆ M₂`, then `wpWithAbort` at `M₁` entails `wpWithAbort` at `M₂`. -/
theorem wpWithAbort_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWithAbort MSpecs M₁ Φ_unwind Φ_abort t Φ ⊢ wpWithAbort MSpecs M₂ Φ_unwind Φ_abort t Φ := by
  dsimp only [wpWithAbort]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono
    (wpPre MSpecs M₁ Φ_unwind Φ_abort Φ) (wpPre MSpecs M₂ Φ_unwind Φ_abort Φ))
    $$ [] %t Hwp
  iintro !> %X %u Hu
  dsimp only [wpPre]
  cases u.unfold with
  | ret r => exact fupd_mask_mono hM
  | later u' => exact fupd_mask_mono hM
  | vis i k =>
    cases i with
    | inl b => cases b <;> exact fupd_mask_mono hM
    | inr e => exact (fupd_mask_mono hM).trans (fupd_mono (MSpecs.mask_mono e hM _))

theorem wpWithFail_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWithFail MSpecs M₁ Φ_fail t Φ ⊢ wpWithFail MSpecs M₂ Φ_fail t Φ :=
  wpWithAbort_mask_mono hM

theorem wpMWithFail_mask_mono [HasMagicSpecs GF E] {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpMWithFail M₁ Φ_fail t Φ ⊢ wpMWithFail M₂ Φ_fail t Φ :=
  wpWithAbort_mask_mono hM

theorem wpWith_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWith MSpecs M₁ Φ_panic t Φ ⊢ wpWith MSpecs M₂ Φ_panic t Φ :=
  wpWithAbort_mask_mono hM

theorem wp_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MSpecs M₁ t Φ ⊢ wp MSpecs M₂ t Φ :=
  wpWithAbort_mask_mono hM

/-- Lift a magic-free specification (`wp MagicSpecs.empty`) to any `MSpecs`, `Φ_unwind`, and `Φ_abort`. -/
theorem wp_to_wpWithAbort {Φ_unwind Φ_abort : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MagicSpecs.empty M t Φ ⊢ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := by
  dsimp only [wp, wpWithAbort]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono
    (wpPre MagicSpecs.empty M iprop(False) iprop(False) Φ)
    (wpPre MSpecs M Φ_unwind Φ_abort Φ)) $$ [] %t Hwp
  iintro !> %X %u Hu
  dsimp only [wpPre]
  cases u.unfold with
  | ret r => exact .rfl
  | later u' => exact .rfl
  | vis i k =>
    cases i with
    | inl b =>
      cases b with
      | unwind => exact fupd_mono (pure_elim False .rfl nofun)
      | abort => exact fupd_mono (pure_elim False .rfl nofun)
      | ub => exact .rfl
    | inr e =>
      dsimp only [MagicSpecs.empty]
      rw [fupd_idem_eq]
      exact fupd_mono (pure_elim False .rfl nofun)

theorem wp_to_wpWithFail {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MagicSpecs.empty M t Φ ⊢ wpWithFail MSpecs M Φ_fail t Φ :=
  wp_to_wpWithAbort

theorem wp_to_wpMWithFail [HasMagicSpecs GF E] {Φ_fail : FailPost GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MagicSpecs.empty M t Φ ⊢ wpMWithFail M Φ_fail t Φ :=
  wp_to_wpWithAbort

theorem wp_to_wpWith {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MagicSpecs.empty M t Φ ⊢ wpWith MSpecs M Φ_panic t Φ :=
  wp_to_wpWithAbort

theorem wpWithAbort_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (h : ⊢ wpWithAbort MSpecs M₁ Φ_unwind Φ_abort t Φ) :
    ⊢ wpWithAbort MSpecs M₂ Φ_unwind Φ_abort t Φ :=
  h.trans (wpWithAbort_mask_mono hM)

theorem wpWithFail_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (h : ⊢ wpWithFail MSpecs M₁ Φ_fail t Φ) : ⊢ wpWithFail MSpecs M₂ Φ_fail t Φ :=
  wpWithAbort_spec_mask_mono hM h

theorem wpMWithFail_spec_mask_mono [HasMagicSpecs GF E] {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (h : ⊢ wpMWithFail M₁ Φ_fail t Φ) : ⊢ wpMWithFail M₂ Φ_fail t Φ :=
  wpWithAbort_spec_mask_mono hM h

theorem wpWith_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (h : ⊢ wpWith MSpecs M₁ Φ_panic t Φ) : ⊢ wpWith MSpecs M₂ Φ_panic t Φ :=
  wpWithAbort_spec_mask_mono hM h

theorem wp_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (h : ⊢ wp MSpecs M₁ t Φ) : ⊢ wp MSpecs M₂ t Φ :=
  wpWithAbort_spec_mask_mono hM h

/-! ### ProofMode Instances for `wpWithAbort`, `wpWithFail`, `wpWith`, `wp`, `wpMWithFail`, `wpMWith`, `wpM` -/

instance frameWpWithAbort {p : Bool} {P Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ Ψ : R → IProp GF} [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ)
      (wpWithAbort MSpecs M Φ_unwind Φ_abort t Ψ) where
  frame :=
    wpWithAbort_frame_l.trans
      (wpWithAbort_mono fun r => (H r).frame_instantiatiate_exist_disabled.frame)

instance (priority := default + 10) elimModalFupdWpWithAbort {p : Bool} {io : InOut}
    {P Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ)
      (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ) where
  elim_modal _ := by
    calc
      iprop(□?p (|={M}=> P) ∗ (P -∗ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ))
        ⊢ (|={M}=> P) ∗ (P -∗ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ) :=
          sep_mono_left intuitionisticallyIf_elim
      _ ⊢ |={M}=> wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := fupd_wand_right
      _ ⊢ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := by rw [fupd_wpWithAbort]

instance (priority := default + 10) elimModalBupdWpWithAbort {p : Bool} {io : InOut}
    {P Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ)
      (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ) where
  elim_modal _ :=
    (sep_mono_left (intuitionisticallyIf_mono (BIUpdateFUpdate.fupd_of_bupd (E := M)))).trans
      ((elimModalFupdWpWithAbort (MSpecs := MSpecs) (io := io)).elim_modal trivial)

instance addModalFupdWpWithAbort {P Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ) where
  add_modal := by
    refine fupd_wand_right.trans ?_
    rw [fupd_wpWithAbort]

instance isExcept0WpWithAbort {Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ : R → IProp GF} :
    IsExcept0 (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ) where
  is_except0 := by
    calc
      iprop(◇ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ)
        ⊢ ◇ |={M}=> wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := except0_mono fupd_intro
      _ ⊢ |={M}=> wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := BIFUpdate.except0
      _ ⊢ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ := by rw [fupd_wpWithAbort]

instance elimAccWpWithAbort {X : Type _} (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {Φ_unwind Φ_abort : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ)
      (fun x => wpWithAbort MSpecs M Φ_unwind Φ_abort t
        (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) where
  elim_acc := by
    dsimp only [accessor]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    rw [← wpWithAbort_fupd (MSpecs := MSpecs) (M := M)
      (Φ_unwind := Φ_unwind) (Φ_abort := Φ_abort) t Φ]
    iapply (wpWithAbort_wand (Φ₁ := fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r))))
      $$ [Hclose] [Hinner Hα]
    · iintro %r >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      dsimp only [BIBase.wandM, Option.getD] at *
      cases γ x with
      | none => iexact HΦ
      | some Q => iapply HΦ $$ Hclose
    · iapply Hinner $$ Hα

instance (priority := default + 15) frameWpWithFail {p : Bool} {P : IProp GF}
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ Ψ : R → IProp GF} [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpWithFail MSpecs M Φ_fail t Φ) (wpWithFail MSpecs M Φ_fail t Ψ) :=
  frameWpWithAbort

instance (priority := default + 15) elimModalFupdWpWithFail {p : Bool} {io : InOut}
    {P : IProp GF} {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpWithFail MSpecs M Φ_fail t Φ) (wpWithFail MSpecs M Φ_fail t Φ) :=
  elimModalFupdWpWithAbort

instance (priority := default + 15) elimModalBupdWpWithFail {p : Bool} {io : InOut}
    {P : IProp GF} {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpWithFail MSpecs M Φ_fail t Φ) (wpWithFail MSpecs M Φ_fail t Φ) :=
  elimModalBupdWpWithAbort

instance (priority := default + 15) addModalFupdWpWithFail {P : IProp GF}
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpWithFail MSpecs M Φ_fail t Φ) :=
  addModalFupdWpWithAbort

instance (priority := default + 15) isExcept0WpWithFail {Φ_fail : FailPost GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpWithFail MSpecs M Φ_fail t Φ) :=
  isExcept0WpWithAbort

instance (priority := default + 15) elimAccWpWithFail {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpWithFail MSpecs M Φ_fail t Φ)
      (fun x => wpWithFail MSpecs M Φ_fail t
        (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWithAbort α β γ

instance (priority := default + 20) frameWpWith {p : Bool} {P Φ_panic : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R}
    {Φ Ψ : R → IProp GF} [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpWith MSpecs M Φ_panic t Φ) (wpWith MSpecs M Φ_panic t Ψ) :=
  frameWpWithAbort

instance (priority := default + 20) elimModalFupdWpWith {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpWith MSpecs M Φ_panic t Φ) (wpWith MSpecs M Φ_panic t Φ) :=
  elimModalFupdWpWithAbort

instance (priority := default + 20) elimModalBupdWpWith {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpWith MSpecs M Φ_panic t Φ) (wpWith MSpecs M Φ_panic t Φ) :=
  elimModalBupdWpWithAbort

instance (priority := default + 20) addModalFupdWpWith {P Φ_panic : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpWith MSpecs M Φ_panic t Φ) :=
  addModalFupdWpWithAbort

instance (priority := default + 20) isExcept0WpWith {Φ_panic : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpWith MSpecs M Φ_panic t Φ) :=
  isExcept0WpWithAbort

instance (priority := default + 20) elimAccWpWith {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpWith MSpecs M Φ_panic t Φ)
      (fun x => wpWith MSpecs M Φ_panic t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWithAbort α β γ

instance (priority := default + 25) frameWp {p : Bool} {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ Ψ : R → IProp GF} [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wp MSpecs M t Φ) (wp MSpecs M t Ψ) :=
  frameWpWithAbort

instance (priority := default + 25) elimModalFupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P (wp MSpecs M t Φ) (wp MSpecs M t Φ) :=
  elimModalFupdWpWithAbort

instance (priority := default + 25) elimModalBupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (wp MSpecs M t Φ) (wp MSpecs M t Φ) :=
  elimModalBupdWpWithAbort

instance (priority := default + 25) addModalFupdWp {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wp MSpecs M t Φ) :=
  addModalFupdWpWithAbort

instance (priority := default + 25) isExcept0Wp {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wp MSpecs M t Φ) :=
  isExcept0WpWithAbort

instance (priority := default + 25) elimAccWp {X : Type _} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wp MSpecs M t Φ)
      (fun x => wp MSpecs M t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWithAbort α β γ

instance (priority := default + 25) frameWpMWithFail [HasMagicSpecs GF E] {p : Bool}
    {P : IProp GF} {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpMWithFail M Φ_fail t Φ) (wpMWithFail M Φ_fail t Ψ) :=
  frameWpWithAbort

instance (priority := default + 25) elimModalFupdWpMWithFail [HasMagicSpecs GF E]
    {p : Bool} {io : InOut} {P : IProp GF} {Φ_fail : FailPost GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpMWithFail M Φ_fail t Φ) (wpMWithFail M Φ_fail t Φ) :=
  elimModalFupdWpWithAbort

instance (priority := default + 25) elimModalBupdWpMWithFail [HasMagicSpecs GF E]
    {p : Bool} {io : InOut} {P : IProp GF} {Φ_fail : FailPost GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpMWithFail M Φ_fail t Φ) (wpMWithFail M Φ_fail t Φ) :=
  elimModalBupdWpWithAbort

instance (priority := default + 25) addModalFupdWpMWithFail [HasMagicSpecs GF E]
    {P : IProp GF} {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpMWithFail M Φ_fail t Φ) :=
  addModalFupdWpWithAbort

instance (priority := default + 25) isExcept0WpMWithFail [HasMagicSpecs GF E]
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpMWithFail M Φ_fail t Φ) :=
  isExcept0WpWithAbort

instance (priority := default + 25) elimAccWpMWithFail [HasMagicSpecs GF E] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {Φ_fail : FailPost GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpMWithFail M Φ_fail t Φ)
      (fun x => wpMWithFail M Φ_fail t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWithAbort α β γ

instance (priority := default + 30) frameWpMWith [HasMagicSpecs GF E] {p : Bool}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpMWith M Φ_panic t Φ) (wpMWith M Φ_panic t Ψ) :=
  frameWpWithAbort

instance (priority := default + 30) elimModalFupdWpMWith [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpMWith M Φ_panic t Φ) (wpMWith M Φ_panic t Φ) :=
  elimModalFupdWpWithAbort

instance (priority := default + 30) elimModalBupdWpMWith [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpMWith M Φ_panic t Φ) (wpMWith M Φ_panic t Φ) :=
  elimModalBupdWpWithAbort

instance (priority := default + 30) addModalFupdWpMWith [HasMagicSpecs GF E]
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpMWith M Φ_panic t Φ) :=
  addModalFupdWpWithAbort

instance (priority := default + 30) isExcept0WpMWith [HasMagicSpecs GF E]
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpMWith M Φ_panic t Φ) :=
  isExcept0WpWithAbort

instance (priority := default + 30) elimAccWpMWith [HasMagicSpecs GF E] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpMWith M Φ_panic t Φ)
      (fun x => wpMWith M Φ_panic t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWithAbort α β γ

instance (priority := default + 35) frameWpM [HasMagicSpecs GF E] {p : Bool} {P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpM M t Φ) (wpM M t Ψ) :=
  frameWpWithAbort

instance (priority := default + 35) elimModalFupdWpM [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P (wpM M t Φ) (wpM M t Φ) :=
  elimModalFupdWpWithAbort

instance (priority := default + 35) elimModalBupdWpM [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (wpM M t Φ) (wpM M t Φ) :=
  elimModalBupdWpWithAbort

instance (priority := default + 35) addModalFupdWpM [HasMagicSpecs GF E]
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpM M t Φ) :=
  addModalFupdWpWithAbort

instance (priority := default + 35) isExcept0WpM [HasMagicSpecs GF E]
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpM M t Φ) :=
  isExcept0WpWithAbort

instance (priority := default + 35) elimAccWpM [HasMagicSpecs GF E] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpM M t Φ)
      (fun x => wpM M t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWithAbort α β γ

end StructuralRules

/-! ## 6. Monadic Bind Equation & Coinductive `catchUnwind` Characterization -/

section BindRule

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset}
  {Φ_unwind Φ_abort Φ_panic : IProp GF} {Φ_fail : FailPost GF} {R S : Type}

private theorem wpWithAbort_bind_mpr (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort t
        (fun r => wpWithAbort MSpecs M Φ_unwind Φ_abort (k r) Φ) ⊢
      wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.bind t k) Φ := by
  let Inv : ITree (BaseE ⊕ₑ E) S → IProp GF := fun u =>
    iprop(∃ t' : ITree (BaseE ⊕ₑ E) R, ⌜u = ITree.bind t' k⌝ ∗
      wpWithAbort MSpecs M Φ_unwind Φ_abort t'
        (fun r => wpWithAbort MSpecs M Φ_unwind Φ_abort (k r) Φ))
  iintro Ht
  iapply (wpWithAbort_coind (MSpecs := MSpecs) (M := M)
    (Φ_unwind := Φ_unwind) (Φ_abort := Φ_abort) (Φ := Φ) Inv)
    $$ [] %(ITree.bind t k) [Ht]
  · iintro !> %u ⟨%t', %heq, Ht⟩
    cases hu : t'.unfold with
    | ret r =>
      have ht' : t' = ITree.ret r := by rw [← ITree.fold_unfold t', hu, fold_ret]
      subst ht'; subst heq; rw [bind_ret]
      irevert Ht; rw [wpWithAbort_ret, fupd_wpWithAbort, wpWithAbort_unfold_eq]; iintro Ht
      letI : NonExpansive (fun w => wpWithAbort MSpecs M Φ_unwind Φ_abort w Φ) :=
        ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
      letI : NonExpansive (fun w => iprop(Inv w ∨ wpWithAbort MSpecs M Φ_unwind Φ_abort w Φ)) :=
        ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
      iapply (mono_pred (F := wpPre MSpecs M Φ_unwind Φ_abort Φ)) $$ [] Ht
      iintro !> %w Hw; iright; iexact Hw
    | later t'' =>
      have ht' : t' = ITree.later t'' := by rw [← ITree.fold_unfold t', hu, fold_later]
      subst ht'; subst heq; rw [bind_later]
      dsimp only [wpPre]; rw [unfold_later]
      irevert Ht; rw [wpWithAbort_later]; iintro Ht
      imod Ht; imodintro; inext; ileft; dsimp only [Inv]
      iexists t''; isplitr; (ipureintro; rfl); iexact Ht
    | vis i k' =>
      have ht' : t' = ITree.vis i k' := by rw [← ITree.fold_unfold t', hu, fold_vis]
      subst ht'; subst heq; rw [bind_vis]
      cases i with
      | inl b =>
        cases b with
        | unwind =>
          dsimp only [wpPre]; erw [unfold_vis]
          irevert Ht; erw [wpWithAbort_vis_unwind]; iintro Ht; iexact Ht
        | abort =>
          dsimp only [wpPre]; erw [unfold_vis]
          irevert Ht; erw [wpWithAbort_vis_abort]; iintro Ht; iexact Ht
        | ub =>
          dsimp only [wpPre]; erw [unfold_vis]
          irevert Ht; erw [wpWithAbort_vis_ub]; iintro Ht; iexact Ht
      | inr e =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [wpWithAbort_vis_inr]; iintro Ht
        imodintro
        iapply (MSpecs.wand e M) $$ [] Ht
        iintro %o Ho; ileft; dsimp only [Inv]
        iexists (k' o); isplitr; (ipureintro; rfl); iexact Ho
  · dsimp only [Inv]
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

private theorem wpWithAbort_bind_mp (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.bind t k) Φ ⊢
      wpWithAbort MSpecs M Φ_unwind Φ_abort t
        (fun r => wpWithAbort MSpecs M Φ_unwind Φ_abort (k r) Φ) := by
  let Inv : ITree (BaseE ⊕ₑ E) R → IProp GF := fun t' =>
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.bind t' k) Φ
  iintro Ht
  iapply (wpWithAbort_coind (MSpecs := MSpecs) (M := M)
    (Φ_unwind := Φ_unwind) (Φ_abort := Φ_abort)
    (Φ := fun r => wpWithAbort MSpecs M Φ_unwind Φ_abort (k r) Φ) Inv) $$ [] %t Ht
  iintro !> %t' Ht
  irevert Ht; dsimp only [Inv]; iintro Ht
  cases hu : t'.unfold with
  | ret r =>
    have ht' : t' = ITree.ret r := by rw [← ITree.fold_unfold t', hu, fold_ret]
    subst ht'
    dsimp only [wpPre]; rw [unfold_ret]
    irevert Ht; rw [bind_ret]; iintro Ht
    imodintro; iexact Ht
  | later t'' =>
    have ht' : t' = ITree.later t'' := by rw [← ITree.fold_unfold t', hu, fold_later]
    subst ht'
    dsimp only [wpPre]; rw [unfold_later]
    irevert Ht; rw [bind_later, wpWithAbort_later]; iintro Ht
    imod Ht; imodintro; inext; ileft; iexact Ht
  | vis i k' =>
    have ht' : t' = ITree.vis i k' := by rw [← ITree.fold_unfold t', hu, fold_vis]
    subst ht'
    cases i with
    | inl b =>
      cases b with
      | unwind =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [bind_vis, wpWithAbort_vis_unwind]; iintro Ht; iexact Ht
      | abort =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [bind_vis, wpWithAbort_vis_abort]; iintro Ht; iexact Ht
      | ub =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [bind_vis, wpWithAbort_vis_ub]; iintro Ht; iexact Ht
    | inr e =>
      dsimp only [wpPre]; erw [unfold_vis]
      irevert Ht; erw [bind_vis, wpWithAbort_vis_inr]; iintro Ht
      imodintro
      iapply (MSpecs.wand e M) $$ [] Ht
      iintro %o Ho; ileft; iexact Ho

/-- Exact monadic bind equation for `wpWithAbort`. -/
theorem wpWithAbort_bind_eq (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.bind t k) Φ =
      wpWithAbort MSpecs M Φ_unwind Φ_abort t
        (fun r => wpWithAbort MSpecs M Φ_unwind Φ_abort (k r) Φ) :=
  BIBase.BiEntails.to_eq ⟨wpWithAbort_bind_mp t k Φ, wpWithAbort_bind_mpr t k Φ⟩

/-- **`WP-bind`** (`⊢` direction) for `wpWithAbort`. -/
theorem wpWithAbort_bind (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort t
        (fun r => wpWithAbort MSpecs M Φ_unwind Φ_abort (k r) Φ) ⊢
      wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.bind t k) Φ :=
  wpWithAbort_bind_mpr t k Φ

theorem wpWithFail_bind_eq (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithFail MSpecs M Φ_fail (ITree.bind t k) Φ =
      wpWithFail MSpecs M Φ_fail t (fun r => wpWithFail MSpecs M Φ_fail (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpWithFail_bind (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithFail MSpecs M Φ_fail t (fun r => wpWithFail MSpecs M Φ_fail (k r) Φ) ⊢
      wpWithFail MSpecs M Φ_fail (ITree.bind t k) Φ :=
  wpWithAbort_bind t k Φ

theorem wpMWithFail_bind_eq [HasMagicSpecs GF E]
    (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpMWithFail M Φ_fail (ITree.bind t k) Φ =
      wpMWithFail M Φ_fail t (fun r => wpMWithFail M Φ_fail (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpMWithFail_bind [HasMagicSpecs GF E]
    (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpMWithFail M Φ_fail t (fun r => wpMWithFail M Φ_fail (k r) Φ) ⊢
      wpMWithFail M Φ_fail (ITree.bind t k) Φ :=
  wpWithAbort_bind t k Φ

/-- Exact monadic bind equation for `wpWith`. -/
theorem wpWith_bind_eq (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.bind t k) Φ =
      wpWith MSpecs M Φ_panic t (fun r => wpWith MSpecs M Φ_panic (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

/-- **`WP-bind`** (`⊢` direction) for `wpWith`. -/
theorem wpWith_bind (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic t (fun r => wpWith MSpecs M Φ_panic (k r) Φ) ⊢
      wpWith MSpecs M Φ_panic (ITree.bind t k) Φ :=
  wpWithAbort_bind t k Φ

theorem wp_bind_eq (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (ITree.bind t k) Φ =
      wp MSpecs M t (fun r => wp MSpecs M (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wp_bind (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wp MSpecs M t (fun r => wp MSpecs M (k r) Φ) ⊢
      wp MSpecs M (ITree.bind t k) Φ :=
  wpWithAbort_bind t k Φ

/-- Specialized `bind` unfolding when the left operand is `ITree.trigger` on `E`. -/
theorem wpWithAbort_bind_trigger_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort
        (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
      MSpecs.run e M (fun o => wpWithAbort MSpecs M Φ_unwind Φ_abort (k o) Φ) := by
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr]

theorem wpWithFail_bind_trigger_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
      MSpecs.run e M (fun o => wpWithFail MSpecs M Φ_fail (k o) Φ) :=
  wpWithAbort_bind_trigger_inr e k Φ

theorem wpWith_bind_trigger_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
      MSpecs.run e M (fun o => wpWith MSpecs M Φ_panic (k o) Φ) :=
  wpWithAbort_bind_trigger_inr e k Φ

theorem wp_bind_trigger_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
      MSpecs.run e M (fun o => wp MSpecs M (k o) Φ) :=
  wpWithAbort_bind_trigger_inr e k Φ

end BindRule

section CatchUnwindRule

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset}
  {Φ_u_outer Φ_abort Φ_panic : IProp GF} {Φ_fail : FailPost GF} {R : Type}

private theorem wpWithAbort_catchUnwind_mp
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
    wpWithAbort MSpecs M Φ_u_outer Φ_abort t.catchUnwind Φ ⊢
      wpWithAbort MSpecs M (Φ (.inr ())) Φ_abort t (fun r => Φ (.inl r)) := by
  let Inv : ITree (BaseE ⊕ₑ E) R → IProp GF := fun t' =>
    wpWithAbort MSpecs M Φ_u_outer Φ_abort t'.catchUnwind Φ
  iintro Ht
  iapply (wpWithAbort_coind (MSpecs := MSpecs) (M := M)
    (Φ_unwind := Φ (.inr ())) (Φ_abort := Φ_abort) (Φ := fun r => Φ (.inl r)) Inv) $$ [] %t Ht
  iintro !> %t' Ht
  irevert Ht; dsimp only [Inv]; iintro Ht
  cases hu : t'.unfold with
  | ret r =>
    have ht' : t' = ITree.ret r := by rw [← ITree.fold_unfold t', hu, fold_ret]
    subst ht'
    dsimp only [wpPre]; rw [unfold_ret]
    irevert Ht; rw [catchUnwind_ret, wpWithAbort_ret]; iintro Ht
    iexact Ht
  | later t'' =>
    have ht' : t' = ITree.later t'' := by rw [← ITree.fold_unfold t', hu, fold_later]
    subst ht'
    dsimp only [wpPre]; rw [unfold_later]
    irevert Ht; rw [catchUnwind_later, wpWithAbort_later]; iintro Ht
    imod Ht; imodintro; inext; ileft; iexact Ht
  | vis i k =>
    have ht' : t' = ITree.vis i k := by rw [← ITree.fold_unfold t', hu, fold_vis]
    subst ht'
    cases i with
    | inl b =>
      cases b with
      | unwind =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [catchUnwind_vis_unwind, wpWithAbort_ret]; iintro Ht
        iexact Ht
      | abort =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [catchUnwind_vis_abort, wpWithAbort_abort]; iintro Ht
        iexact Ht
      | ub =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [catchUnwind_vis_ub, wpWithAbort_ub]; iintro Ht
        iexact Ht
    | inr e =>
      dsimp only [wpPre]; erw [unfold_vis]
      irevert Ht; erw [catchUnwind_vis_inr, wpWithAbort_vis_inr]; iintro Ht
      imodintro
      iapply (MSpecs.wand e M) $$ [] Ht
      iintro %o Ho; ileft; iexact Ho

private theorem wpWithAbort_catchUnwind_mpr
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
    wpWithAbort MSpecs M (Φ (.inr ())) Φ_abort t (fun r => Φ (.inl r)) ⊢
      wpWithAbort MSpecs M Φ_u_outer Φ_abort t.catchUnwind Φ := by
  let Inv : ITree (BaseE ⊕ₑ E) (R ⊕ Unit) → IProp GF := fun u =>
    iprop(∃ t' : ITree (BaseE ⊕ₑ E) R, ⌜u = t'.catchUnwind⌝ ∗
      wpWithAbort MSpecs M (Φ (.inr ())) Φ_abort t' (fun r => Φ (.inl r)))
  iintro Ht
  iapply (wpWithAbort_coind (MSpecs := MSpecs) (M := M)
    (Φ_unwind := Φ_u_outer) (Φ_abort := Φ_abort) (Φ := Φ) Inv) $$ [] %t.catchUnwind [Ht]
  · iintro !> %u ⟨%t', %heq, Ht⟩
    cases hu : t'.unfold with
    | ret r =>
      have ht' : t' = ITree.ret r := by rw [← ITree.fold_unfold t', hu, fold_ret]
      subst ht'; subst heq; rw [catchUnwind_ret]
      dsimp only [wpPre]; rw [unfold_ret]
      irevert Ht; rw [wpWithAbort_ret]; iintro Ht
      iexact Ht
    | later t'' =>
      have ht' : t' = ITree.later t'' := by rw [← ITree.fold_unfold t', hu, fold_later]
      subst ht'; subst heq; rw [catchUnwind_later]
      dsimp only [wpPre]; rw [unfold_later]
      irevert Ht; rw [wpWithAbort_later]; iintro Ht
      imod Ht; imodintro; inext; ileft; dsimp only [Inv]
      iexists t''; isplitr; (ipureintro; rfl); iexact Ht
    | vis i k =>
      have ht' : t' = ITree.vis i k := by rw [← ITree.fold_unfold t', hu, fold_vis]
      subst ht'; subst heq
      cases i with
      | inl b =>
        cases b with
        | unwind =>
          erw [catchUnwind_vis_unwind]
          dsimp only [wpPre]; rw [unfold_ret]
          irevert Ht; erw [wpWithAbort_vis_unwind]; iintro Ht
          iexact Ht
        | abort =>
          erw [catchUnwind_vis_abort]
          rw [abort_sumE]; dsimp only [wpPre]; erw [unfold_vis]
          irevert Ht; erw [wpWithAbort_vis_abort]; iintro Ht
          iexact Ht
        | ub =>
          erw [catchUnwind_vis_ub]
          rw [ub_sumE]; dsimp only [wpPre]; erw [unfold_vis]
          irevert Ht; erw [wpWithAbort_vis_ub]; iintro Ht
          iexact Ht
      | inr e =>
        erw [catchUnwind_vis_inr]
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [wpWithAbort_vis_inr]; iintro Ht
        imodintro
        iapply (MSpecs.wand e M) $$ [] Ht
        iintro %o Ho; ileft; dsimp only [Inv]
        iexists (k o); isplitr; (ipureintro; rfl); iexact Ho
  · dsimp only [Inv]
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

/-- Exact coinductive WP characterization of `ITree.catchUnwind`: catching `.unwind` redirects
    the inner unwind postcondition to `Φ (.inr ())` while keeping `Φ_abort` untouched. -/
theorem wpWithAbort_catchUnwind_eq
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
    wpWithAbort MSpecs M Φ_u_outer Φ_abort t.catchUnwind Φ =
      wpWithAbort MSpecs M (Φ (.inr ())) Φ_abort t (fun r => Φ (.inl r)) :=
  BIBase.BiEntails.to_eq ⟨wpWithAbort_catchUnwind_mp t Φ, wpWithAbort_catchUnwind_mpr t Φ⟩

theorem wpWithFail_catchUnwind_eq
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
    wpWithFail MSpecs M Φ_fail t.catchUnwind Φ =
      wpWithFail MSpecs M ⟨Φ (.inr ()), Φ_fail.onAbort⟩ t (fun r => Φ (.inl r)) :=
  wpWithAbort_catchUnwind_eq t Φ

theorem wpMWithFail_catchUnwind_eq [HasMagicSpecs GF E]
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
    wpMWithFail M Φ_fail t.catchUnwind Φ =
      wpMWithFail M ⟨Φ (.inr ()), Φ_fail.onAbort⟩ t (fun r => Φ (.inl r)) :=
  wpWithAbort_catchUnwind_eq t Φ

theorem wpWith_catchUnwind_eq
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
    wpWith MSpecs M Φ_panic t.catchUnwind Φ =
      wpWith MSpecs M (Φ (.inr ())) t (fun r => Φ (.inl r)) :=
  wpWithAbort_catchUnwind_eq t Φ

theorem wp_catchUnwind_eq
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
    wp MSpecs M t.catchUnwind Φ =
      wpWith MSpecs M (Φ (.inr ())) t (fun r => Φ (.inl r)) :=
  wpWithAbort_catchUnwind_eq t Φ

end CatchUnwindRule

/-! ## 7. Loop, Mutual-Recursion (`mrec`), and Hoare Effect Rules -/

section LoopsAndMRec

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset}
  {Φ_unwind Φ_abort Φ_panic : IProp GF} {Φ_fail : FailPost GF}

theorem wpWithAbort_loop_unfold {A B : Type} (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a : A)
    (Φ : B → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.loop body a) Φ =
      wpWithAbort MSpecs M Φ_unwind Φ_abort (body a) (fun
        | .inl a' => iprop(▷ wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.loop body a') Φ)
        | .inr b => Φ b) := by
  rw [ITree.loop_unfold, wpWithAbort_bind_eq]
  refine Eq.trans ?_ (wpWithAbort_fupd (body a) _)
  congr 1; funext x; cases x with
  | inl a' => rw [wpWithAbort_later]
  | inr b => rw [wpWithAbort_ret]

theorem wpWithFail_loop_unfold {A B : Type} (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a : A)
    (Φ : B → IProp GF) :
    wpWithFail MSpecs M Φ_fail (ITree.loop body a) Φ =
      wpWithFail MSpecs M Φ_fail (body a) (fun
        | .inl a' => iprop(▷ wpWithFail MSpecs M Φ_fail (ITree.loop body a') Φ)
        | .inr b => Φ b) :=
  wpWithAbort_loop_unfold body a Φ

theorem wpMWithFail_loop_unfold [HasMagicSpecs GF E] {A B : Type}
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a : A) (Φ : B → IProp GF) :
    wpMWithFail M Φ_fail (ITree.loop body a) Φ =
      wpMWithFail M Φ_fail (body a) (fun
        | .inl a' => iprop(▷ wpMWithFail M Φ_fail (ITree.loop body a') Φ)
        | .inr b => Φ b) :=
  wpWithAbort_loop_unfold body a Φ

theorem wpWith_loop_unfold {A B : Type} (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a : A)
    (Φ : B → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.loop body a) Φ =
      wpWith MSpecs M Φ_panic (body a) (fun
        | .inl a' => iprop(▷ wpWith MSpecs M Φ_panic (ITree.loop body a') Φ)
        | .inr b => Φ b) :=
  wpWithAbort_loop_unfold body a Φ

theorem wp_loop_unfold {A B : Type} (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a : A)
    (Φ : B → IProp GF) :
    wp MSpecs M (ITree.loop body a) Φ =
      wp MSpecs M (body a) (fun
        | .inl a' => iprop(▷ wp MSpecs M (ITree.loop body a') Φ)
        | .inr b => Φ b) :=
  wpWithAbort_loop_unfold body a Φ

/-- Loop invariant rule for `ITree.loop` proved via Löb induction (`iloeb`). -/
theorem wpWithAbort_loop_invariant {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) :
    ⊢ □ (∀ a, I a -∗ wpWithAbort MSpecs M Φ_unwind Φ_abort (body a) (fun
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I a₀ -∗ wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.loop body a₀) Φ := by
  iintro #Hbody Ha₀
  iloeb as IH generalizing %a₀
  rw [wpWithAbort_loop_unfold]
  ihave Hb := Hbody $$ %a₀ Ha₀
  iapply wpWithAbort_wand $$ [] Hb
  iintro %x Hx
  cases x with
  | inl a' =>
    inext
    iapply IH $$ %a' Hx
  | inr b => iexact Hx

theorem wpWithFail_loop_invariant {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) :
    ⊢ □ (∀ a, I a -∗ wpWithFail MSpecs M Φ_fail (body a) (fun
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I a₀ -∗ wpWithFail MSpecs M Φ_fail (ITree.loop body a₀) Φ :=
  wpWithAbort_loop_invariant I body a₀ Φ

theorem wpMWithFail_loop_invariant [HasMagicSpecs GF E] {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) :
    ⊢ □ (∀ a, I a -∗ wpMWithFail M Φ_fail (body a) (fun
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I a₀ -∗ wpMWithFail M Φ_fail (ITree.loop body a₀) Φ :=
  wpWithAbort_loop_invariant I body a₀ Φ

theorem wpWith_loop_invariant {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) :
    ⊢ □ (∀ a, I a -∗ wpWith MSpecs M Φ_panic (body a) (fun
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I a₀ -∗ wpWith MSpecs M Φ_panic (ITree.loop body a₀) Φ :=
  wpWithAbort_loop_invariant I body a₀ Φ

theorem wp_loop_invariant {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) :
    ⊢ □ (∀ a, I a -∗ wp MSpecs M (body a) (fun
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I a₀ -∗ wp MSpecs M (ITree.loop body a₀) Φ :=
  wpWithAbort_loop_invariant I body a₀ Φ

@[simp] theorem wpWithAbort_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpWithAbort MSpecs M Φ_unwind Φ_abort (ITree.mrec D (D fn x)) Φ) := by
  rw [mrec_call, wpWithAbort_later]

@[simp] theorem wpWithFail_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpWithFail MSpecs M Φ_fail (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpWithFail MSpecs M Φ_fail (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

@[simp] theorem wpMWithFail_mrec_call [HasMagicSpecs GF E] {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpMWithFail M Φ_fail (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpMWithFail M Φ_fail (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

@[simp] theorem wpWith_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

@[simp] theorem wp_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wp MSpecs M (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wp MSpecs M (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

end LoopsAndMRec

section HoareRules

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {M : CoPset}
  {Φ_unwind Φ_abort Φ_panic : IProp GF} {Φ_fail : FailPost GF} {R : Type}

theorem wpWithAbort_hoare_vis {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    s.Pre idx ∗
      (∀ o, s.Post idx o ={M}=∗
        wpWithAbort (MagicSpecs.ofHoare tbl) M Φ_unwind Φ_abort (k o) Φ) ⊢
      wpWithAbort (MagicSpecs.ofHoare tbl) M Φ_unwind Φ_abort (.vis (.inr e) k) Φ := by
  rw [wpWithAbort_vis_inr]
  dsimp only [MagicSpecs.ofHoare]
  rw [hfind]
  iintro ⟨Hpre, Hpost⟩
  imodintro
  iexists idx
  iframe Hpre Hpost

theorem wpWithFail_hoare_vis {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    s.Pre idx ∗
      (∀ o, s.Post idx o ={M}=∗ wpWithFail (MagicSpecs.ofHoare tbl) M Φ_fail (k o) Φ) ⊢
      wpWithFail (MagicSpecs.ofHoare tbl) M Φ_fail (.vis (.inr e) k) Φ :=
  wpWithAbort_hoare_vis hfind idx k Φ

theorem wpWith_hoare_vis {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoare tbl) M Φ_panic (k o) Φ) ⊢
      wpWith (MagicSpecs.ofHoare tbl) M Φ_panic (.vis (.inr e) k) Φ :=
  wpWithAbort_hoare_vis hfind idx k Φ

theorem wp_hoare_vis {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ wp (MagicSpecs.ofHoare tbl) M (k o) Φ) ⊢
      wp (MagicSpecs.ofHoare tbl) M (.vis (.inr e) k) Φ :=
  wpWithAbort_hoare_vis hfind idx k Φ

theorem wpWithAbort_hoare_trigger {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (Φ : E.O e → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wpWithAbort (MagicSpecs.ofHoare tbl) M Φ_unwind Φ_abort
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ := by
  rw [wpWithAbort_trigger_inr]
  dsimp only [MagicSpecs.ofHoare]
  rw [hfind]
  iintro ⟨Hpre, Hpost⟩
  imodintro
  iexists idx
  iframe Hpre Hpost

theorem wpWithFail_hoare_trigger {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (Φ : E.O e → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wpWithFail (MagicSpecs.ofHoare tbl) M Φ_fail
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWithAbort_hoare_trigger hfind idx Φ

theorem wpWith_hoare_trigger {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (Φ : E.O e → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wpWith (MagicSpecs.ofHoare tbl) M Φ_panic
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWithAbort_hoare_trigger hfind idx Φ

theorem wp_hoare_trigger {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (Φ : E.O e → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wp (MagicSpecs.ofHoare tbl) M (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWithAbort_hoare_trigger hfind idx Φ

theorem wpWithAbort_hoareAll_vis (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗
        wpWithAbort (MagicSpecs.ofHoareAll tbl) M Φ_unwind Φ_abort (k o) Φ) ⊢
      wpWithAbort (MagicSpecs.ofHoareAll tbl) M Φ_unwind Φ_abort (.vis (.inr e) k) Φ :=
  wpWithAbort_hoare_vis (tbl := fun i => some (tbl i)) rfl idx k Φ

theorem wpWithFail_hoareAll_vis (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWithFail (MagicSpecs.ofHoareAll tbl) M Φ_fail (k o) Φ) ⊢
      wpWithFail (MagicSpecs.ofHoareAll tbl) M Φ_fail (.vis (.inr e) k) Φ :=
  wpWithAbort_hoareAll_vis tbl e idx k Φ

theorem wpWith_hoareAll_vis (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (k o) Φ) ⊢
      wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (.vis (.inr e) k) Φ :=
  wpWithAbort_hoareAll_vis tbl e idx k Φ

theorem wp_hoareAll_vis (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wp (MagicSpecs.ofHoareAll tbl) M (k o) Φ) ⊢
      wp (MagicSpecs.ofHoareAll tbl) M (.vis (.inr e) k) Φ :=
  wpWithAbort_hoareAll_vis tbl e idx k Φ

theorem wpWithAbort_hoareAll_trigger (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (Φ : E.O e → IProp GF) :
    (tbl e).Pre idx ∗ (∀ o, (tbl e).Post idx o ={M}=∗ Φ o) ⊢
      wpWithAbort (MagicSpecs.ofHoareAll tbl) M Φ_unwind Φ_abort
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWithAbort_hoare_trigger (tbl := fun i => some (tbl i)) rfl idx Φ

theorem wpWithFail_hoareAll_trigger (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (Φ : E.O e → IProp GF) :
    (tbl e).Pre idx ∗ (∀ o, (tbl e).Post idx o ={M}=∗ Φ o) ⊢
      wpWithFail (MagicSpecs.ofHoareAll tbl) M Φ_fail
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWithAbort_hoareAll_trigger tbl e idx Φ

theorem wpWith_hoareAll_trigger (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (Φ : E.O e → IProp GF) :
    (tbl e).Pre idx ∗ (∀ o, (tbl e).Post idx o ={M}=∗ Φ o) ⊢
      wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWithAbort_hoareAll_trigger tbl e idx Φ

theorem wp_hoareAll_trigger (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (Φ : E.O e → IProp GF) :
    (tbl e).Pre idx ∗ (∀ o, (tbl e).Post idx o ={M}=∗ Φ o) ⊢
      wp (MagicSpecs.ofHoareAll tbl) M (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWithAbort_hoareAll_trigger tbl e idx Φ

end HoareRules

/-! ## 8. Logically-Atomic Specifications (`AtomicMagicSpec`, `MagicSpecs.ofAtomic`) -/

section AtomicMagicSpecDef

/-- Logically-atomic Hoare specification of an effect operation `i : E.I`, quantified over `Idx : Type`. -/
structure AtomicMagicSpec (GF : BundledGFunctors) (E : Effect.{0}) (i : E.I) where
  Idx : Type
  Pre : Idx → IProp GF
  Post : Idx → E.O i → IProp GF

namespace AtomicMagicSpec

/-- Non-indexed logically-atomic specification for an effect operation `i : E.I`. -/
def mkSimple {GF : BundledGFunctors} {E : Effect.{0}} {i : E.I}
    (Pre : IProp GF) (Post : E.O i → IProp GF) : AtomicMagicSpec GF E i where
  Idx := Unit
  Pre _ := Pre
  Post _ := Post

end AtomicMagicSpec

private theorem fupd_wand_left' {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E1 E2 : CoPset} {P Q : IProp GF} :
    ⊢ (|={E1, E2}=> P) -∗ (P -∗ Q) -∗ |={E1, E2}=> Q :=
  wand_intro (wand_intro ((sep_mono_left sep_elim_right).trans fupd_wand_right))

namespace MagicSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : Effect.{0}}

/-- Build a logically-atomic `MagicSpecs` table from namespace family `N` and `AtomicMagicSpec`s.
    Opens an atomic update around `(M \ ↑(N i), ∅)` so client invariants outside `N i` can be
    accessed inside the atomic step. -/
def ofAtomic (N : E.I → Namespace) (s : ∀ i : E.I, AtomicMagicSpec GF E i) :
    MagicSpecs GF E where
  run i M Ψ :=
    iprop(|={M}=> |={M \ ↑(N i), ∅}=> ∃ idx : (s i).Idx,
      (s i).Pre idx ∗ (∀ o, (s i).Post idx o ={∅, M \ ↑(N i)}=∗ |={M}=> Ψ o))
  ne i M n Ψ₁ Ψ₂ hΨ := by
    refine BIFUpdate.ne.ne (BIFUpdate.ne.ne (exists_ne fun idx => sep_ne.ne .rfl ?_))
    exact forall_ne fun o => wand_ne.ne .rfl (BIFUpdate.ne.ne (BIFUpdate.ne.ne (hΨ o)))
  wand_fupd i M Ψ₁ Ψ₂ := by
    iintro Hw H
    imod H
    imodintro
    imodintro
    iapply fupd_wand_left' $$ H
    iintro ⟨%idx, HPre, HPost⟩
    iexists idx
    isplitl [HPre]
    · iexact HPre
    · iintro %o HPo
      ihave H1 := HPost $$ %o HPo
      iapply fupd_wand_left' $$ H1
      iintro HΨ₁
      imod HΨ₁
      iapply Hw $$ HΨ₁
  fupd_absorb i M Ψ := by
    rw [fupd_idem_eq]
  mask_mono i {M₁ M₂} hsub Ψ := by
    have hsub' : M₁ \ ↑(N i) ⊆ M₂ \ ↑(N i) := fun x hx =>
      LawfulSet.mem_diff.mpr ⟨hsub x (LawfulSet.mem_diff.mp hx).1, (LawfulSet.mem_diff.mp hx).2⟩
    refine (fupd_mask_mono hsub).trans (fupd_mono ?_)
    iintro H
    iapply (fupd_mask_weaken (M₁ \ ↑(N i)) hsub')
    iintro Hback
    iapply fupd_wand_left' $$ H
    iintro ⟨%idx, HPre, HPost⟩
    iexists idx
    isplitl [HPre]
    · iexact HPre
    · iintro %o HPo
      ihave H1 := HPost $$ %o HPo
      iapply (BIFUpdate.trans (E1 := ∅) (E2 := M₁ \ ↑(N i)) (E3 := M₂ \ ↑(N i)))
      iapply fupd_wand_left' $$ H1
      iintro HΨ₁
      iapply fupd_wand_left' $$ Hback
      iintro _
      iapply (fupd_mask_mono hsub) $$ HΨ₁

end MagicSpecs

end AtomicMagicSpecDef

/-! ## 9. `OFE` and `COFE` Instances for `MagicSpecs` and `wpWith` Non-Expansiveness -/

section MagicSpecsCOFE

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : Effect.{0}}

instance instOFEMagicSpecs : OFE (MagicSpecs GF E) where
  Dist n ms₁ ms₂ := ∀ i M Ψ, ms₁.run i M Ψ ≡{n}≡ ms₂.run i M Ψ
  dist_eqv := {
    refl _ _ _ _ := .rfl
    symm h i M Ψ := (h i M Ψ).symm
    trans h₁ h₂ i M Ψ := (h₁ i M Ψ).trans (h₂ i M Ψ)
  }
  eq_dist' {ms₁ ms₂} := by
    constructor
    · rintro rfl _ _ _ _; exact .rfl
    · intro h
      have hrun : ms₁.run = ms₂.run := by
        funext i M Ψ
        exact OFE.eq_dist_2 fun n => h n i M Ψ
      rcases ms₁ with ⟨r₁, _, _, _, _⟩
      rcases ms₂ with ⟨r₂, _, _, _, _⟩
      cases hrun
      rfl
  dist_lt h hlt i M Ψ := (h i M Ψ).lt hlt

instance instNonExpansiveMagicSpecsRun (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF) :
    OFE.NonExpansive (fun ms : MagicSpecs GF E => ms.run i M Ψ) where
  ne _ _ _ h := h i M Ψ

private abbrev MagicSpecsRunFun (GF : BundledGFunctors) (E : Effect.{0}) :=
  (i : E.I) → CoPset → (E.O i → IProp GF) → IProp GF

private def MagicSpecs.complRun (c : Chain (MagicSpecs GF E)) : MagicSpecs GF E :=
  let cRun : Chain (MagicSpecsRunFun GF E) := {
    chain := fun n => (c n).run
    cauchy := fun h i M Ψ => c.cauchy h i M Ψ
  }
  let runCompl : MagicSpecsRunFun GF E := COFE.compl cRun
  {
    run := runCompl
    ne := fun i M n {Ψ₁ Ψ₂} hΨ => by
      refine (COFE.conv_compl (c := cRun) i M Ψ₁).trans ?_
      refine ((c n).ne i M n hΨ).trans ?_
      exact (COFE.conv_compl (c := cRun) i M Ψ₂).symm
    wand_fupd := fun i M Ψ₁ Ψ₂ => by
      let Φ : MagicSpecsRunFun GF E → IProp GF := fun _ => iprop(emp)
      let Ψ : MagicSpecsRunFun GF E → IProp GF := fun x =>
        iprop((∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ x i M Ψ₁ ={M}=∗ x i M Ψ₂)
      letI : OFE.NonExpansive Ψ :=
        ⟨fun _ _ _ h => wand_ne.ne .rfl (wand_ne.ne (h i M Ψ₁) (BIFUpdate.ne.ne (h i M Ψ₂)))⟩
      exact (LimitPreserving.entails Φ Ψ).compl cRun
        (fun n => (c n).wand_fupd i M Ψ₁ Ψ₂)
    fupd_absorb := fun i M Ψ => by
      let Φ : MagicSpecsRunFun GF E → IProp GF := fun x => iprop(|={M}=> x i M Ψ)
      let Ψ' : MagicSpecsRunFun GF E → IProp GF := fun x => x i M Ψ
      letI : OFE.NonExpansive Φ := ⟨fun _ _ _ h => BIFUpdate.ne.ne (h i M Ψ)⟩
      letI : OFE.NonExpansive Ψ' := ⟨fun _ _ _ h => h i M Ψ⟩
      exact (LimitPreserving.entails Φ Ψ').compl cRun (fun n => (c n).fupd_absorb i M Ψ)
    mask_mono := fun i {M₁ M₂} hsub Ψ => by
      let Φ : MagicSpecsRunFun GF E → IProp GF := fun x => x i M₁ Ψ
      let Ψ' : MagicSpecsRunFun GF E → IProp GF := fun x => x i M₂ Ψ
      letI : OFE.NonExpansive Φ := ⟨fun _ _ _ h => h i M₁ Ψ⟩
      letI : OFE.NonExpansive Ψ' := ⟨fun _ _ _ h => h i M₂ Ψ⟩
      exact (LimitPreserving.entails Φ Ψ').compl cRun (fun n => (c n).mask_mono i hsub Ψ)
  }

instance instIsCOFEMagicSpecs : IsCOFE (MagicSpecs GF E) where
  compl := MagicSpecs.complRun
  conv_compl {n c} i M Ψ := by
    let cRun : Chain (MagicSpecsRunFun GF E) := {
      chain := fun k => (c k).run
      cauchy := fun h i' M' Ψ' => c.cauchy h i' M' Ψ'
    }
    exact COFE.conv_compl (c := cRun) i M Ψ

instance instNonExpansiveWpWithAbortMagicSpecs {R : Type} (M : CoPset)
    (Φ_unwind Φ_abort : IProp GF) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.NonExpansive
      (fun MSpecs : MagicSpecs GF E => wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ) where
  ne {_ MSpecs₁ MSpecs₂} hMS := by
    refine exists_ne fun X => sep_ne.ne (intuitionistically_ne.ne (forall_ne fun t' => ?_)) .rfl
    refine wand_ne.ne .rfl ?_
    dsimp only [wpPre]
    cases t'.unfold with
    | ret _ => exact .rfl
    | later _ => exact .rfl
    | vis i k =>
      cases i with
      | inl b => cases b <;> exact .rfl
      | inr e => exact BIFUpdate.ne.ne (hMS e M (fun o => X (k o)))

instance instNonExpansiveWpWithFailMagicSpecs {R : Type} (M : CoPset)
    (Φ_fail : FailPost GF) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.NonExpansive (fun MSpecs : MagicSpecs GF E => wpWithFail MSpecs M Φ_fail t Φ) :=
  instNonExpansiveWpWithAbortMagicSpecs M Φ_fail.onUnwind Φ_fail.onAbort t Φ

instance instNonExpansiveWpWithMagicSpecs {R : Type} (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.NonExpansive (fun MSpecs : MagicSpecs GF E => wpWith MSpecs M Φ_panic t Φ) :=
  instNonExpansiveWpWithAbortMagicSpecs M Φ_panic iprop(False) t Φ

end MagicSpecsCOFE

end LeanDev.ITree.Iris
