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

/-! ## 3. Greatest-Fixpoint Weakest Precondition (`wpWith`, `wp`, `wpM`, `wpPure`) -/

section FixpointDef

instance instOFEITree {E : Effect.{0}} {R : Type} : OFE (ITree E R) := OFE.ofDiscrete _

/-- One-step pre-fixpoint functional for `ITree (BaseE ⊕ₑ E) R` weakest precondition in `IProp GF`.
    Mask `M`, panic postcondition `Φ_panic`, and return postcondition `Φ` stay fixed across
    recursive steps. -/
def wpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF) (Φ : R → IProp GF)
    (X : ITree (BaseE ⊕ₑ E) R → IProp GF) (t : ITree (BaseE ⊕ₑ E) R) : IProp GF :=
  match t.unfold with
  | .ret r => iprop(|={M}=> Φ r)
  | .later t' => iprop(|={M}=> ▷ X t')
  | .vis i k =>
    match i, k with
    | .inl .panic, _ => iprop(|={M}=> Φ_panic)
    | .inl .ub, _    => iprop(|={M}=> False)
    | .inr e, k      => iprop(|={M}=> MSpecs.run e M (fun o => X (k o)))

instance instNonExpansiveWpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF) (Φ : R → IProp GF) :
    OFE.NonExpansive (wpPre (GF := GF) MSpecs M Φ_panic Φ) where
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
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF) (Φ : R → IProp GF) :
    BIMonoPred (wpPre (GF := GF) MSpecs M Φ_panic Φ) where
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

/-- Parameterized greatest-fixpoint weakest precondition for `ITree (BaseE ⊕ₑ E) R` in `IProp GF`. -/
def wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  bi_greatest_fixpoint (wpPre MSpecs M Φ_panic Φ) t

instance instNonExpansiveWpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) :
    OFE.NonExpansive (wpWith (GF := GF) MSpecs M Φ_panic t) where
  ne {_ Φ₁ Φ₂} hΦ := by
    refine exists_ne fun _ => sep_ne.ne (intuitionistically_ne.ne (forall_ne fun t' => ?_)) .rfl
    refine wand_ne.ne .rfl ?_
    dsimp only [wpPre]
    cases t'.unfold with
    | ret r => exact BIFUpdate.ne.ne (hΦ r)
    | later _ => exact .rfl
    | vis i _ => cases i with | inl b => cases b <;> exact .rfl | inr _ => exact .rfl

/-- Greatest-fixpoint weakest precondition disallowing panic (`Φ_panic := False`). -/
abbrev wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith MSpecs M iprop(False) t Φ

/-- Ambient `[HasMagicSpecs GF E]` weakest precondition with explicit panic postcondition. -/
abbrev wpMWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} [HasMagicSpecs GF E] {R : Type}
    (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith HasMagicSpecs.mspecs M Φ_panic t Φ

/-- Ambient `[HasMagicSpecs GF E]` weakest precondition disallowing panic. -/
abbrev wpM {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} [HasMagicSpecs GF E] {R : Type}
    (M : CoPset) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wp HasMagicSpecs.mspecs M t Φ

/-- Pure (`EmptyE`) weakest precondition with explicit panic postcondition. -/
abbrev wpPureWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith MagicSpecs.empty M Φ_panic t Φ

/-- Pure (`EmptyE`) weakest precondition disallowing panic. -/
abbrev wpPure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset)
    (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wp MagicSpecs.empty M t Φ

end FixpointDef

/-! ## 4. Unfolding Equations, `fupd` Absorption, and Coinduction -/

section Unfolding

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF} {R : Type}

/-- Exact greatest-fixpoint unfolding of `wpWith`. -/
theorem wpWith_unfold_eq (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic t Φ =
      wpPre MSpecs M Φ_panic Φ (fun t' => wpWith MSpecs M Φ_panic t' Φ) t :=
  greatest_fixpoint_unfold (F := wpPre MSpecs M Φ_panic Φ) (x := t)

@[simp] theorem wpWith_ret (r : R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.ret r) Φ = iprop(|={M}=> Φ r) := by
  rw [wpWith_unfold_eq]; simp [wpPre]

@[simp] theorem wp_ret (r : R) (Φ : R → IProp GF) :
    wp MSpecs M (.ret r) Φ = iprop(|={M}=> Φ r) :=
  wpWith_ret r Φ

@[simp] theorem wpWith_later (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.later t') Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic t' Φ) := by
  rw [wpWith_unfold_eq]; simp [wpPre]

@[simp] theorem wp_later (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp MSpecs M (.later t') Φ = iprop(|={M}=> ▷ wp MSpecs M t' Φ) :=
  wpWith_later t' Φ

@[simp] theorem wpWith_vis_panic (k : (BaseE ⊕ₑ E).O (.inl .panic) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inl .panic) k) Φ = iprop(|={M}=> Φ_panic) := by
  rw [wpWith_unfold_eq]; dsimp only [wpPre]; erw [unfold_vis]

@[simp] theorem wp_vis_panic (k : (BaseE ⊕ₑ E).O (.inl .panic) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inl .panic) k) Φ = iprop(|={M}=> False) :=
  wpWith_vis_panic k Φ

@[simp] theorem wpWith_panic (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.panic : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> Φ_panic) := by
  rw [panic_sumE]; exact wpWith_vis_panic PEmpty.elim Φ

@[simp] theorem wp_panic (Φ : R → IProp GF) :
    wp MSpecs M (ITree.panic : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWith_panic Φ

@[simp] theorem wpWith_vis_ub (k : (BaseE ⊕ₑ E).O (.inl .ub) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inl .ub) k) Φ = iprop(|={M}=> False) := by
  rw [wpWith_unfold_eq]; dsimp only [wpPre]; erw [unfold_vis]

@[simp] theorem wp_vis_ub (k : (BaseE ⊕ₑ E).O (.inl .ub) → ITree (BaseE ⊕ₑ E) R)
    (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inl .ub) k) Φ = iprop(|={M}=> False) :=
  wpWith_vis_ub k Φ

@[simp] theorem wpWith_ub (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) := by
  rw [ub_sumE]; exact wpWith_vis_ub PEmpty.elim Φ

@[simp] theorem wp_ub (Φ : R → IProp GF) :
    wp MSpecs M (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWith_ub Φ

@[simp] theorem wpWith_vis_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (.vis (.inr e) k) Φ =
      MSpecs.run e M (fun o => wpWith MSpecs M Φ_panic (k o) Φ) := by
  rw [wpWith_unfold_eq]; dsimp only [wpPre]
  erw [unfold_vis]
  exact MSpecs.fupd_absorb_eq e M _

@[simp] theorem wp_vis_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inr e) k) Φ =
      MSpecs.run e M (fun o => wp MSpecs M (k o) Φ) :=
  wpWith_vis_inr e k Φ

@[simp] theorem wpWith_trigger_inr (e : E.I) (Φ : E.O e → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ =
      MSpecs.run e M Φ := by
  have ht : (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e : ITree (BaseE ⊕ₑ E) (E.O e)) =
      ITree.vis (Sum.inr e) (fun o : E.O e => ITree.ret o) := rfl
  rw [ht, wpWith_vis_inr]
  simp only [wpWith_ret, MSpecs.run_fupd]

@[simp] theorem wp_trigger_inr (e : E.I) (Φ : E.O e → IProp GF) :
    wp MSpecs M (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ = MSpecs.run e M Φ :=
  wpWith_trigger_inr e Φ

/-- Fancy-update absorption before `wpWith`: `(|={M}=> wpWith MSpecs M Φ_panic t Φ) = wpWith MSpecs M Φ_panic t Φ`. -/
@[simp] theorem fupd_wpWith (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpWith MSpecs M Φ_panic t Φ) = wpWith MSpecs M Φ_panic t Φ := by
  apply BIBase.BiEntails.to_eq
  refine ⟨?_, fupd_intro⟩
  rw [wpWith_unfold_eq]
  dsimp only [wpPre]
  cases t.unfold with
  | ret r => rw [fupd_idem_eq]
  | later t' => rw [fupd_idem_eq]
  | vis i k =>
    cases i with
    | inl b => cases b <;> rw [fupd_idem_eq]
    | inr e => rw [fupd_idem_eq]

@[simp] theorem fupd_wp (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wp MSpecs M t Φ) = wp MSpecs M t Φ :=
  fupd_wpWith t Φ

end Unfolding

/-! ## 5. Coinduction, Linear Wand, Fancy-Update Postcondition, and Mask Monotonicity -/

section StructuralRules

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {R : Type}

/-- Coinduction principle for `wpWith` (no `NonExpansive` requirement on `Inv`). -/
theorem wpWith_coind {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (Inv : ITree (BaseE ⊕ₑ E) R → IProp GF) :
    ⊢ □ (∀ t, Inv t -∗ wpPre MSpecs M Φ_panic Φ
        (fun t' => iprop(Inv t' ∨ wpWith MSpecs M Φ_panic t' Φ)) t) -∗
      ∀ t, Inv t -∗ wpWith MSpecs M Φ_panic t Φ := by
  letI : NonExpansive Inv := ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
  exact greatest_fixpoint_coind (wpPre MSpecs M Φ_panic Φ) Inv

/-- **`WP-wand-fupd`**: panic and postcondition weakening with fancy updates. -/
theorem wpWith_wand_fupd {Φ_panic₁ Φ_panic₂ : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (Φ_panic₁ ={M}=∗ Φ_panic₂) -∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗
      wpWith MSpecs M Φ_panic₁ t Φ₁ -∗
      wpWith MSpecs M Φ_panic₂ t Φ₂ := by
  let Inv : ITree (BaseE ⊕ₑ E) R → IProp GF := fun t' =>
    iprop((Φ_panic₁ ={M}=∗ Φ_panic₂) ∗ (∀ r, Φ₁ r ={M}=∗ Φ₂ r) ∗ wpWith MSpecs M Φ_panic₁ t' Φ₁)
  iintro Hpanic Hpost Hwp
  iapply (wpWith_coind (MSpecs := MSpecs) (M := M) (Φ_panic := Φ_panic₂) (Φ := Φ₂) Inv)
    $$ [] %t [Hpanic Hpost Hwp]
  · iintro !> %u ⟨Hpanic, Hpost, Hwp⟩
    irevert Hwp
    rw [wpWith_unfold_eq]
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
      iframe Hpanic Hpost Hwp
    | vis i k =>
      cases i with
      | inl b =>
        cases b with
        | panic =>
          iintro Hwp
          imod Hwp
          iapply Hpanic $$ Hwp
        | ub =>
          iintro Hwp
          iexact Hwp
      | inr e =>
        iintro Hwp
        imod Hwp
        imodintro
        iapply (MSpecs.wand e M) $$ [Hpanic Hpost] Hwp
        iintro %o Ho
        ileft
        dsimp only [Inv]
        iframe Hpanic Hpost Ho
  · dsimp only [Inv]
    iframe Hpanic Hpost Hwp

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
      wpWith MSpecs M Φ_panic t Φ₂ := by
  iintro Hpost Hwp
  iapply (wpWith_wand₂ (MSpecs := MSpecs) (M := M)) $$ [] Hpost Hwp
  iintro Hp; iexact Hp

theorem wp_wand_fupd {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗ wp MSpecs M t Φ₁ -∗ wp MSpecs M t Φ₂ := by
  iintro Hpost Hwp
  iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [] Hpost Hwp
  iintro %Hfalse; exact False.elim Hfalse

theorem wp_wand {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp MSpecs M t Φ₁ -∗ wp MSpecs M t Φ₂ :=
  wpWith_wand

theorem wpWith_mono {Φ_panic : IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpWith MSpecs M Φ_panic t Φ₁ ⊢ wpWith MSpecs M Φ_panic t Φ₂ := by
  iintro Hwp
  iapply wpWith_wand $$ [] Hwp
  iintro %r Hr
  exact h r

theorem wp_mono {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wp MSpecs M t Φ₁ ⊢ wp MSpecs M t Φ₂ :=
  wpWith_mono h

/-- Fancy-update absorption in the postcondition of `wpWith`. -/
@[simp] theorem wpWith_fupd {Φ_panic : IProp GF} (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic t (fun r => iprop(|={M}=> Φ r)) = wpWith MSpecs M Φ_panic t Φ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · iintro Hwp
    iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [] [] Hwp
    · iapply fupd_intro_wand
    · iintro %r Hr; iexact Hr
  · exact wpWith_mono fun _ => fupd_intro

@[simp] theorem wp_fupd (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp MSpecs M t (fun r => iprop(|={M}=> Φ r)) = wp MSpecs M t Φ :=
  wpWith_fupd t Φ

theorem wpWith_frame_l {Φ_panic P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    P ∗ wpWith MSpecs M Φ_panic t Φ ⊢ wpWith MSpecs M Φ_panic t (fun r => iprop(P ∗ Φ r)) := by
  iintro ⟨HP, Hwp⟩
  iapply wpWith_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HP HΦ

theorem wpWith_frame_r {Φ_panic P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWith MSpecs M Φ_panic t Φ ∗ P ⊢ wpWith MSpecs M Φ_panic t (fun r => iprop(Φ r ∗ P)) := by
  iintro ⟨Hwp, HP⟩
  iapply wpWith_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HΦ HP

theorem wp_frame_l {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    P ∗ wp MSpecs M t Φ ⊢ wp MSpecs M t (fun r => iprop(P ∗ Φ r)) :=
  wpWith_frame_l

theorem wp_frame_r {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MSpecs M t Φ ∗ P ⊢ wp MSpecs M t (fun r => iprop(Φ r ∗ P)) :=
  wpWith_frame_r

/-- Mask monotonicity for `wpWith`: if `M₁ ⊆ M₂`, then `wpWith` at `M₁` entails `wpWith` at `M₂`. -/
theorem wpWith_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWith MSpecs M₁ Φ_panic t Φ ⊢ wpWith MSpecs M₂ Φ_panic t Φ := by
  dsimp only [wpWith]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono (wpPre MSpecs M₁ Φ_panic Φ) (wpPre MSpecs M₂ Φ_panic Φ))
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

theorem wp_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MSpecs M₁ t Φ ⊢ wp MSpecs M₂ t Φ :=
  wpWith_mask_mono hM

/-- Lift a magic-free specification (`wp MagicSpecs.empty`) to any `MSpecs` and `Φ_panic`. -/
theorem wp_to_wpWith {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wp MagicSpecs.empty M t Φ ⊢ wpWith MSpecs M Φ_panic t Φ := by
  dsimp only [wp, wpWith]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono
    (wpPre MagicSpecs.empty M iprop(False) Φ) (wpPre MSpecs M Φ_panic Φ)) $$ [] %t Hwp
  iintro !> %X %u Hu
  dsimp only [wpPre]
  cases u.unfold with
  | ret r => exact .rfl
  | later u' => exact .rfl
  | vis i k =>
    cases i with
    | inl b =>
      cases b with
      | panic => exact fupd_mono (pure_elim False .rfl nofun)
      | ub => exact .rfl
    | inr e =>
      dsimp only [MagicSpecs.empty]
      rw [fupd_idem_eq]
      exact fupd_mono (pure_elim False .rfl nofun)

theorem wpWith_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (h : ⊢ wpWith MSpecs M₁ Φ_panic t Φ) : ⊢ wpWith MSpecs M₂ Φ_panic t Φ :=
  h.trans (wpWith_mask_mono hM)

theorem wp_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (h : ⊢ wp MSpecs M₁ t Φ) : ⊢ wp MSpecs M₂ t Φ :=
  wpWith_spec_mask_mono hM h

/-! ### ProofMode Instances for `wpWith`, `wp`, `wpMWith`, `wpM` -/

instance frameWpWith {p : Bool} {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ Ψ : R → IProp GF} [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpWith MSpecs M Φ_panic t Φ) (wpWith MSpecs M Φ_panic t Ψ) where
  frame :=
    wpWith_frame_l.trans (wpWith_mono fun r => (H r).frame_instantiatiate_exist_disabled.frame)

instance (priority := default + 10) elimModalFupdWpWith {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpWith MSpecs M Φ_panic t Φ) (wpWith MSpecs M Φ_panic t Φ) where
  elim_modal _ := by
    calc
      iprop(□?p (|={M}=> P) ∗ (P -∗ wpWith MSpecs M Φ_panic t Φ))
        ⊢ (|={M}=> P) ∗ (P -∗ wpWith MSpecs M Φ_panic t Φ) := sep_mono_left intuitionisticallyIf_elim
      _ ⊢ |={M}=> wpWith MSpecs M Φ_panic t Φ := fupd_wand_right
      _ ⊢ wpWith MSpecs M Φ_panic t Φ := by rw [fupd_wpWith]

instance (priority := default + 10) elimModalBupdWpWith {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpWith MSpecs M Φ_panic t Φ) (wpWith MSpecs M Φ_panic t Φ) where
  elim_modal _ :=
    (sep_mono_left (intuitionisticallyIf_mono (BIUpdateFUpdate.fupd_of_bupd (E := M)))).trans
      ((elimModalFupdWpWith (MSpecs := MSpecs) (io := io)).elim_modal trivial)

instance addModalFupdWpWith {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpWith MSpecs M Φ_panic t Φ) where
  add_modal := by
    refine fupd_wand_right.trans ?_
    rw [fupd_wpWith]

instance isExcept0WpWith {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpWith MSpecs M Φ_panic t Φ) where
  is_except0 := by
    calc
      iprop(◇ wpWith MSpecs M Φ_panic t Φ)
        ⊢ ◇ |={M}=> wpWith MSpecs M Φ_panic t Φ := except0_mono fupd_intro
      _ ⊢ |={M}=> wpWith MSpecs M Φ_panic t Φ := BIFUpdate.except0
      _ ⊢ wpWith MSpecs M Φ_panic t Φ := by rw [fupd_wpWith]

instance elimAccWpWith {X : Type _} (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpWith MSpecs M Φ_panic t Φ)
      (fun x => wpWith MSpecs M Φ_panic t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) where
  elim_acc := by
    dsimp only [accessor]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    rw [← wpWith_fupd (MSpecs := MSpecs) (M := M) (Φ_panic := Φ_panic) t Φ]
    iapply (wpWith_wand (Φ₁ := fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) $$ [Hclose] [Hinner Hα]
    · iintro %r >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      dsimp only [BIBase.wandM, Option.getD] at *
      cases γ x with
      | none => iexact HΦ
      | some Q => iapply HΦ $$ Hclose
    · iapply Hinner $$ Hα

instance (priority := default + 20) frameWp {p : Bool} {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ Ψ : R → IProp GF} [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wp MSpecs M t Φ) (wp MSpecs M t Ψ) :=
  frameWpWith

instance (priority := default + 20) elimModalFupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P (wp MSpecs M t Φ) (wp MSpecs M t Φ) :=
  elimModalFupdWpWith

instance (priority := default + 20) elimModalBupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (wp MSpecs M t Φ) (wp MSpecs M t Φ) :=
  elimModalBupdWpWith

instance (priority := default + 20) addModalFupdWp {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wp MSpecs M t Φ) :=
  addModalFupdWpWith

instance (priority := default + 20) isExcept0Wp {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wp MSpecs M t Φ) :=
  isExcept0WpWith

instance (priority := default + 20) elimAccWp {X : Type _} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wp MSpecs M t Φ)
      (fun x => wp MSpecs M t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

instance (priority := default + 20) frameWpMWith [HasMagicSpecs GF E] {p : Bool}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpMWith M Φ_panic t Φ) (wpMWith M Φ_panic t Ψ) :=
  frameWpWith

instance (priority := default + 20) elimModalFupdWpMWith [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpMWith M Φ_panic t Φ) (wpMWith M Φ_panic t Φ) :=
  elimModalFupdWpWith

instance (priority := default + 20) elimModalBupdWpMWith [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpMWith M Φ_panic t Φ) (wpMWith M Φ_panic t Φ) :=
  elimModalBupdWpWith

instance (priority := default + 20) addModalFupdWpMWith [HasMagicSpecs GF E]
    {P Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpMWith M Φ_panic t Φ) :=
  addModalFupdWpWith

instance (priority := default + 20) isExcept0WpMWith [HasMagicSpecs GF E]
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpMWith M Φ_panic t Φ) :=
  isExcept0WpWith

instance (priority := default + 20) elimAccWpMWith [HasMagicSpecs GF E] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {Φ_panic : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpMWith M Φ_panic t Φ)
      (fun x => wpMWith M Φ_panic t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

instance (priority := default + 30) frameWpM [HasMagicSpecs GF E] {p : Bool} {P : IProp GF}
    {t : ITree (BaseE ⊕ₑ E) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpM M t Φ) (wpM M t Ψ) :=
  frameWpWith

instance (priority := default + 30) elimModalFupdWpM [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P (wpM M t Φ) (wpM M t Φ) :=
  elimModalFupdWpWith

instance (priority := default + 30) elimModalBupdWpM [HasMagicSpecs GF E] {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (wpM M t Φ) (wpM M t Φ) :=
  elimModalBupdWpWith

instance (priority := default + 30) addModalFupdWpM [HasMagicSpecs GF E]
    {P : IProp GF} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpM M t Φ) :=
  addModalFupdWpWith

instance (priority := default + 30) isExcept0WpM [HasMagicSpecs GF E]
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    IsExcept0 (wpM M t Φ) :=
  isExcept0WpWith

instance (priority := default + 30) elimAccWpM [HasMagicSpecs GF E] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpM M t Φ)
      (fun x => wpM M t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

end StructuralRules

/-! ## 6. Monadic Bind Equation (`wpWith_bind_eq`, `wpWith_bind`, `wp_bind_eq`, `wp_bind`) -/

section BindRule

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF} {R S : Type}

private theorem wpWith_bind_mpr (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic t (fun r => wpWith MSpecs M Φ_panic (k r) Φ) ⊢
      wpWith MSpecs M Φ_panic (ITree.bind t k) Φ := by
  let Inv : ITree (BaseE ⊕ₑ E) S → IProp GF := fun u =>
    iprop(∃ t' : ITree (BaseE ⊕ₑ E) R, ⌜u = ITree.bind t' k⌝ ∗
      wpWith MSpecs M Φ_panic t' (fun r => wpWith MSpecs M Φ_panic (k r) Φ))
  iintro Ht
  iapply (wpWith_coind (MSpecs := MSpecs) (M := M) (Φ_panic := Φ_panic) (Φ := Φ) Inv)
    $$ [] %(ITree.bind t k) [Ht]
  · iintro !> %u ⟨%t', %heq, Ht⟩
    cases hu : t'.unfold with
    | ret r =>
      have ht' : t' = ITree.ret r := by rw [← ITree.fold_unfold t', hu, fold_ret]
      subst ht'; subst heq; rw [bind_ret]
      irevert Ht; rw [wpWith_ret, fupd_wpWith, wpWith_unfold_eq]; iintro Ht
      letI : NonExpansive (fun w => wpWith MSpecs M Φ_panic w Φ) :=
        ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
      letI : NonExpansive (fun w => iprop(Inv w ∨ wpWith MSpecs M Φ_panic w Φ)) :=
        ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
      iapply (mono_pred (F := wpPre MSpecs M Φ_panic Φ)) $$ [] Ht
      iintro !> %w Hw; iright; iexact Hw
    | later t'' =>
      have ht' : t' = ITree.later t'' := by rw [← ITree.fold_unfold t', hu, fold_later]
      subst ht'; subst heq; rw [bind_later]
      dsimp only [wpPre]; rw [unfold_later]
      irevert Ht; rw [wpWith_later]; iintro Ht
      imod Ht; imodintro; inext; ileft; dsimp only [Inv]
      iexists t''; isplitr; (ipureintro; rfl); iexact Ht
    | vis i k' =>
      have ht' : t' = ITree.vis i k' := by rw [← ITree.fold_unfold t', hu, fold_vis]
      subst ht'; subst heq; rw [bind_vis]
      cases i with
      | inl b =>
        cases b with
        | panic =>
          dsimp only [wpPre]; erw [unfold_vis]
          irevert Ht; erw [wpWith_vis_panic]; iintro Ht; iexact Ht
        | ub =>
          dsimp only [wpPre]; erw [unfold_vis]
          irevert Ht; erw [wpWith_vis_ub]; iintro Ht; iexact Ht
      | inr e =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [wpWith_vis_inr]; iintro Ht
        imodintro
        iapply (MSpecs.wand e M) $$ [] Ht
        iintro %o Ho; ileft; dsimp only [Inv]
        iexists (k' o); isplitr; (ipureintro; rfl); iexact Ho
  · dsimp only [Inv]
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

private theorem wpWith_bind_mp (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.bind t k) Φ ⊢
      wpWith MSpecs M Φ_panic t (fun r => wpWith MSpecs M Φ_panic (k r) Φ) := by
  let Inv : ITree (BaseE ⊕ₑ E) R → IProp GF := fun t' =>
    wpWith MSpecs M Φ_panic (ITree.bind t' k) Φ
  iintro Ht
  iapply (wpWith_coind (MSpecs := MSpecs) (M := M) (Φ_panic := Φ_panic)
    (Φ := fun r => wpWith MSpecs M Φ_panic (k r) Φ) Inv) $$ [] %t Ht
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
    irevert Ht; rw [bind_later, wpWith_later]; iintro Ht
    imod Ht; imodintro; inext; ileft; iexact Ht
  | vis i k' =>
    have ht' : t' = ITree.vis i k' := by rw [← ITree.fold_unfold t', hu, fold_vis]
    subst ht'
    cases i with
    | inl b =>
      cases b with
      | panic =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [bind_vis, wpWith_vis_panic]; iintro Ht; iexact Ht
      | ub =>
        dsimp only [wpPre]; erw [unfold_vis]
        irevert Ht; erw [bind_vis, wpWith_vis_ub]; iintro Ht; iexact Ht
    | inr e =>
      dsimp only [wpPre]; erw [unfold_vis]
      irevert Ht; erw [bind_vis, wpWith_vis_inr]; iintro Ht
      imodintro
      iapply (MSpecs.wand e M) $$ [] Ht
      iintro %o Ho; ileft; iexact Ho

/-- Exact monadic bind equation for `wpWith`. -/
theorem wpWith_bind_eq (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.bind t k) Φ =
      wpWith MSpecs M Φ_panic t (fun r => wpWith MSpecs M Φ_panic (k r) Φ) :=
  BIBase.BiEntails.to_eq ⟨wpWith_bind_mp t k Φ, wpWith_bind_mpr t k Φ⟩

/-- **`WP-bind`** (`⊢` direction) for `wpWith`. -/
theorem wpWith_bind (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic t (fun r => wpWith MSpecs M Φ_panic (k r) Φ) ⊢
      wpWith MSpecs M Φ_panic (ITree.bind t k) Φ :=
  wpWith_bind_mpr t k Φ

theorem wp_bind_eq (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (ITree.bind t k) Φ =
      wp MSpecs M t (fun r => wp MSpecs M (k r) Φ) :=
  wpWith_bind_eq t k Φ

theorem wp_bind (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wp MSpecs M t (fun r => wp MSpecs M (k r) Φ) ⊢
      wp MSpecs M (ITree.bind t k) Φ :=
  wpWith_bind t k Φ

/-- Specialized `bind` unfolding when the left operand is `ITree.trigger` on `E`. -/
theorem wpWith_bind_trigger_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
      MSpecs.run e M (fun o => wpWith MSpecs M Φ_panic (k o) Φ) := by
  rw [wpWith_bind_eq, wpWith_trigger_inr]

theorem wp_bind_trigger_inr (e : E.I) (k : E.O e → ITree (BaseE ⊕ₑ E) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
      MSpecs.run e M (fun o => wp MSpecs M (k o) Φ) :=
  wpWith_bind_trigger_inr e k Φ

end BindRule

/-! ## 7. Loop, Mutual-Recursion (`mrec`), and Hoare Effect Rules -/

section LoopsAndMRec

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}

theorem wpWith_loop_unfold {A B : Type} (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a : A)
    (Φ : B → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.loop body a) Φ =
      wpWith MSpecs M Φ_panic (body a) (fun
        | .inl a' => iprop(▷ wpWith MSpecs M Φ_panic (ITree.loop body a') Φ)
        | .inr b => Φ b) := by
  rw [ITree.loop_unfold, wpWith_bind_eq]
  refine Eq.trans ?_ (wpWith_fupd (body a) _)
  congr 1; funext x; cases x with
  | inl a' => rw [wpWith_later]
  | inr b => rw [wpWith_ret]

theorem wp_loop_unfold {A B : Type} (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a : A)
    (Φ : B → IProp GF) :
    wp MSpecs M (ITree.loop body a) Φ =
      wp MSpecs M (body a) (fun
        | .inl a' => iprop(▷ wp MSpecs M (ITree.loop body a') Φ)
        | .inr b => Φ b) :=
  wpWith_loop_unfold body a Φ

/-- Loop invariant rule for `ITree.loop` proved via Löb induction (`iloeb`). -/
theorem wpWith_loop_invariant {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) :
    ⊢ □ (∀ a, I a -∗ wpWith MSpecs M Φ_panic (body a) (fun
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I a₀ -∗ wpWith MSpecs M Φ_panic (ITree.loop body a₀) Φ := by
  iintro #Hbody Ha₀
  iloeb as IH generalizing %a₀
  rw [wpWith_loop_unfold]
  ihave Hb := Hbody $$ %a₀ Ha₀
  iapply wpWith_wand $$ [] Hb
  iintro %x Hx
  cases x with
  | inl a' =>
    inext
    iapply IH $$ %a' Hx
  | inr b => iexact Hx

theorem wp_loop_invariant {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) :
    ⊢ □ (∀ a, I a -∗ wp MSpecs M (body a) (fun
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I a₀ -∗ wp MSpecs M (ITree.loop body a₀) Φ :=
  wpWith_loop_invariant I body a₀ Φ

@[simp] theorem wpWith_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic (ITree.mrec D (D fn x)) Φ) := by
  rw [mrec_call, wpWith_later]

@[simp] theorem wp_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wp MSpecs M (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wp MSpecs M (ITree.mrec D (D fn x)) Φ) :=
  wpWith_mrec_call D fn x Φ

end LoopsAndMRec

section HoareRules

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {M : CoPset} {Φ_panic : IProp GF} {R : Type}

theorem wpWith_hoare_vis {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoare tbl) M Φ_panic (k o) Φ) ⊢
      wpWith (MagicSpecs.ofHoare tbl) M Φ_panic (.vis (.inr e) k) Φ := by
  rw [wpWith_vis_inr]
  dsimp only [MagicSpecs.ofHoare]
  rw [hfind]
  iintro ⟨Hpre, Hpost⟩
  imodintro
  iexists idx
  iframe Hpre Hpost

theorem wp_hoare_vis {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ wp (MagicSpecs.ofHoare tbl) M (k o) Φ) ⊢
      wp (MagicSpecs.ofHoare tbl) M (.vis (.inr e) k) Φ :=
  wpWith_hoare_vis hfind idx k Φ

theorem wpWith_hoare_trigger {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (Φ : E.O e → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wpWith (MagicSpecs.ofHoare tbl) M Φ_panic
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ := by
  rw [wpWith_trigger_inr]
  dsimp only [MagicSpecs.ofHoare]
  rw [hfind]
  iintro ⟨Hpre, Hpost⟩
  imodintro
  iexists idx
  iframe Hpre Hpost

theorem wp_hoare_trigger {tbl : ∀ i : E.I, Option (HoareMagicSpec GF E i)}
    {e : E.I} {s : HoareMagicSpec GF E e} (hfind : tbl e = some s)
    (idx : s.Idx) (Φ : E.O e → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wp (MagicSpecs.ofHoare tbl) M (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWith_hoare_trigger hfind idx Φ

theorem wpWith_hoareAll_vis (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (k o) Φ) ⊢
      wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (.vis (.inr e) k) Φ :=
  wpWith_hoare_vis (tbl := fun i => some (tbl i)) rfl idx k Φ

theorem wp_hoareAll_vis (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wp (MagicSpecs.ofHoareAll tbl) M (k o) Φ) ⊢
      wp (MagicSpecs.ofHoareAll tbl) M (.vis (.inr e) k) Φ :=
  wpWith_hoareAll_vis tbl e idx k Φ

theorem wpWith_hoareAll_trigger (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (Φ : E.O e → IProp GF) :
    (tbl e).Pre idx ∗ (∀ o, (tbl e).Post idx o ={M}=∗ Φ o) ⊢
      wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic
        (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWith_hoare_trigger (tbl := fun i => some (tbl i)) rfl idx Φ

theorem wp_hoareAll_trigger (tbl : ∀ i : E.I, HoareMagicSpec GF E i)
    (e : E.I) (idx : (tbl e).Idx) (Φ : E.O e → IProp GF) :
    (tbl e).Pre idx ∗ (∀ o, (tbl e).Post idx o ={M}=∗ Φ o) ⊢
      wp (MagicSpecs.ofHoareAll tbl) M (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWith_hoareAll_trigger tbl e idx Φ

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

instance instNonExpansiveWpWithMagicSpecs {R : Type} (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.NonExpansive (fun MSpecs : MagicSpecs GF E => wpWith MSpecs M Φ_panic t Φ) where
  ne {n MSpecs₁ MSpecs₂} hMS := by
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

end MagicSpecsCOFE

end LeanDev.ITree.Iris
