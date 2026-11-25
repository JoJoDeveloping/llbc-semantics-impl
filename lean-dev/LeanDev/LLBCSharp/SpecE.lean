/-
  Open Domain-Indexed External Effect Signature (`SpecE`) for `LLBC#` / `ITree`
  (`LeanDev/LLBCSharp/SpecE.lean`).

  Provides:
  - `SpecRetShape` and `SpecRetShape.TypeOf` for first-order / witness return shapes.
  - `SpecCall`, `SpecE : LeanDev.ITree.Effect.{0}`, and `SpecE.call` dispatching by `domain` and `op`.
  - `MagicSpecs.empty` / `MagicSpecs.ofDomains` / `MagicSpecs.or` helpers and non-expansiveness.
  - `ThreadMagicSpecs GF E := LLBC.ThreadId → MagicSpecs GF E` with `Inhabited`, `OFE`, `IsCOFE`.
  - `MagicSpecs.fixThread` (Banach fixpoint via `Iris.OFE.fixpoint` with exact `fixThread_unfold`),
    `Contractive` helpers for `▷ wpWith` / `▷ wp`, and `MagicSpecs.ofDomainsFix`.
-/
import LeanDev.ITree.Iris.WeakestPre
import LeanDev.LLBCSharp.Basic.DataVal
import Iris.Algebra.Frac

namespace LeanDev.LLBCSharp

/-- Return-type shape descriptor for an open `SpecE` effect call. -/
inductive SpecRetShape : Type 0 where
  | data (τ : DataTy)
  | optData (τ : DataTy)
  | scopeJoin
  | shrAllocWitness
  | shrReadWitness (τ : DataTy)
  deriving DecidableEq, Repr

/-- Native Lean return type associated with a `SpecRetShape`. -/
@[reducible] def SpecRetShape.TypeOf : SpecRetShape → Type 0
  | .data τ => eraseDataTy τ
  | .optData τ => Option (eraseDataTy τ)
  | .scopeJoin => Option (List (DataVal × List DataVal))
  | .shrAllocWitness => PL.Addr × _root_.Iris.Qp × LLBC.Val
  | .shrReadWitness τ => eraseDataTy τ × _root_.Iris.Qp × LLBC.Val

/-- Effect call payload for `SpecE`, tagged by `domain` and `op`. -/
structure SpecCall : Type 0 where
  domain : String
  op : String
  args : List DataVal
  extra : Option (_root_.Iris.Qp × LLBC.Val) := none
  ret : SpecRetShape
  deriving DecidableEq, Repr

/-- Open `ITree` effect signature for domain-indexed external specifications. -/
@[reducible] def SpecE : LeanDev.ITree.Effect.{0} where
  I := SpecCall
  O c := c.ret.TypeOf

@[simp] theorem SpecE_I : SpecE.I = SpecCall := rfl
@[simp] theorem SpecE_O (c : SpecCall) : SpecE.O c = c.ret.TypeOf := rfl

/-- Construct and trigger a `SpecE` effect call into `ITree (BaseE ⊕ₑ SpecE)`. -/
def SpecE.call (domain op : String) (args : List DataVal) (ret : SpecRetShape)
    (extra : Option (_root_.Iris.Qp × LLBC.Val) := none) :
    LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ SpecE) ret.TypeOf :=
  LeanDev.ITree.ITree.trigger (E₁ := SpecE) (E₂ := LeanDev.ITree.BaseE ⊕ₑ SpecE)
    { domain, op, args, extra, ret }

theorem SpecE.call_eq_trigger (domain op : String) (args : List DataVal) (ret : SpecRetShape)
    (extra : Option (_root_.Iris.Qp × LLBC.Val) := none) :
    SpecE.call domain op args ret extra =
      LeanDev.ITree.ITree.trigger (E₁ := SpecE) (E₂ := LeanDev.ITree.BaseE ⊕ₑ SpecE)
        { domain, op, args, extra, ret } := rfl

end LeanDev.LLBCSharp

namespace LeanDev.ITree.Iris

open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.Std _root_.Iris.OFE _root_.Iris.BI _root_.Iris.ProofMode

/-! ## `MagicSpecs` Helpers for `SpecE` (`empty`, `ofDomains`, `or`) -/

namespace MagicSpecs

section Helpers

variable {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
  [_root_.Iris.InvGS_gen hlc GF]

@[simp] theorem empty_run {E : LeanDev.ITree.Effect.{0}}
    (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (MagicSpecs.empty (GF := GF) (E := E)).run i M Ψ = iprop(|={M}=> False) := rfl

/-- Combine domain-specific `MagicSpecs GF SpecE` handlers by dispatching on `c.domain`. -/
def ofDomains (specs : String → MagicSpecs GF SpecE) : MagicSpecs GF SpecE where
  run c M Ψ := (specs c.domain).run c M Ψ
  ne c M n _ _ hΨ := (specs c.domain).ne c M n hΨ
  wand_fupd c M Ψ₁ Ψ₂ := (specs c.domain).wand_fupd c M Ψ₁ Ψ₂
  fupd_absorb c M Ψ := (specs c.domain).fupd_absorb c M Ψ
  mask_mono c _ _ hsub Ψ := (specs c.domain).mask_mono c hsub Ψ

@[simp] theorem ofDomains_run (specs : String → MagicSpecs GF SpecE)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) :
    (ofDomains specs).run c M Ψ = (specs c.domain).run c M Ψ := rfl

theorem ofDomains_ne {specs₁ specs₂ : String → MagicSpecs GF SpecE} {n : Nat}
    (h : specs₁ ≡{n}≡ specs₂) :
    ofDomains specs₁ ≡{n}≡ ofDomains specs₂ :=
  fun c M Ψ => h c.domain c M Ψ

instance instNonExpansiveOfDomains :
    OFE.NonExpansive (ofDomains (hlc := hlc) (GF := GF)) where
  ne {_ _ _} h := ofDomains_ne h

theorem ofDomains_congr {specs₁ specs₂ : String → MagicSpecs GF SpecE}
    (h : ∀ d, specs₁ d = specs₂ d) :
    ofDomains specs₁ = ofDomains specs₂ :=
  congrArg ofDomains (funext h)

@[simp] theorem wpWith_specE_call (MSpecs : MagicSpecs GF SpecE) (M : CoPset)
    (Φ_panic : IProp GF) (domain op : String) (args : List DataVal) (ret : SpecRetShape)
    (extra : Option (Qp × LLBC.Val) := none) (Φ : ret.TypeOf → IProp GF) :
    wpWith MSpecs M Φ_panic (SpecE.call domain op args ret extra) Φ =
      MSpecs.run ({ domain, op, args, extra, ret } : SpecCall) M Φ :=
  wpWith_trigger_inr (E := SpecE) ({ domain, op, args, extra, ret } : SpecCall) Φ

@[simp] theorem wp_specE_call (MSpecs : MagicSpecs GF SpecE) (M : CoPset)
    (domain op : String) (args : List DataVal) (ret : SpecRetShape)
    (extra : Option (Qp × LLBC.Val) := none) (Φ : ret.TypeOf → IProp GF) :
    wp MSpecs M (SpecE.call domain op args ret extra) Φ =
      MSpecs.run ({ domain, op, args, extra, ret } : SpecCall) M Φ :=
  wpWith_specE_call MSpecs M iprop(False) domain op args ret extra Φ

/-- Disjunctive combination of two `MagicSpecs` tables (wrapped in `|={M}=>` for absorption). -/
def or {E : LeanDev.ITree.Effect.{0}} (ms₁ ms₂ : MagicSpecs GF E) : MagicSpecs GF E where
  run i M Ψ := iprop(|={M}=> ms₁.run i M Ψ ∨ ms₂.run i M Ψ)
  ne i M _ _ _ hΨ := BIFUpdate.ne.ne (or_ne.ne (ms₁.ne i M _ hΨ) (ms₂.ne i M _ hΨ))
  wand_fupd i M Ψ₁ Ψ₂ := by
    iintro Hw H
    imod H
    icases H with (H1 | H2)
    · ihave H1' : (|={M}=> ms₁.run i M Ψ₂) $$ [Hw H1]
      · iapply (ms₁.wand_fupd i M Ψ₁ Ψ₂) $$ Hw H1
      imod H1'
      imodintro
      ileft
      iexact H1'
    · ihave H2' : (|={M}=> ms₂.run i M Ψ₂) $$ [Hw H2]
      · iapply (ms₂.wand_fupd i M Ψ₁ Ψ₂) $$ Hw H2
      imod H2'
      imodintro
      iright
      iexact H2'
  fupd_absorb i M Ψ := by rw [fupd_idem_eq]
  mask_mono i {M₁ M₂} hsub Ψ :=
    (fupd_mask_mono hsub).trans (fupd_mono (or_mono (ms₁.mask_mono i hsub Ψ) (ms₂.mask_mono i hsub Ψ)))

@[simp] theorem or_run {E : LeanDev.ITree.Effect.{0}} (ms₁ ms₂ : MagicSpecs GF E)
    (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (MagicSpecs.or ms₁ ms₂).run i M Ψ = iprop(|={M}=> ms₁.run i M Ψ ∨ ms₂.run i M Ψ) := rfl

theorem or_inl {E : LeanDev.ITree.Effect.{0}} (ms₁ ms₂ : MagicSpecs GF E)
    (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF) :
    ms₁.run i M Ψ ⊢ (MagicSpecs.or ms₁ ms₂).run i M Ψ :=
  or_intro_l.trans fupd_intro

theorem or_inr {E : LeanDev.ITree.Effect.{0}} (ms₁ ms₂ : MagicSpecs GF E)
    (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF) :
    ms₂.run i M Ψ ⊢ (MagicSpecs.or ms₁ ms₂).run i M Ψ :=
  or_intro_r.trans fupd_intro

instance instNonExpansive₂Or {E : LeanDev.ITree.Effect.{0}} :
    OFE.NonExpansive₂ (MagicSpecs.or (GF := GF) (E := E)) where
  ne {_ _ _} h₁ {_ _} h₂ i M Ψ := BIFUpdate.ne.ne (or_ne.ne (h₁ i M Ψ) (h₂ i M Ψ))

end Helpers

end MagicSpecs

/-! ## Thread-Indexed `MagicSpecs` (`ThreadMagicSpecs`) and Banach Fixpoint -/

/-- Thread-indexed external specification family for concurrent `LLBC` / `LLBC#` verification. -/
abbrev ThreadMagicSpecs {hlc : _root_.Iris.HasLC} (GF : _root_.Iris.BundledGFunctors)
    [_root_.Iris.InvGS_gen hlc GF] (E : LeanDev.ITree.Effect.{0}) :=
  LLBC.ThreadId → MagicSpecs GF E

namespace ThreadMagicSpecs

section InstancesAndEq

variable {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
  [_root_.Iris.InvGS_gen hlc GF] {E : LeanDev.ITree.Effect.{0}}

-- Sanity checks that `Inhabited`, `OFE`, and `IsCOFE` resolve for `ThreadMagicSpecs GF E`.
example : Inhabited (ThreadMagicSpecs GF E) := inferInstance
example : OFE (ThreadMagicSpecs GF E) := inferInstance
example : IsCOFE (ThreadMagicSpecs GF E) := inferInstance

/-- Empty thread-indexed `MagicSpecs` family. -/
def empty : ThreadMagicSpecs GF E := fun _ => MagicSpecs.empty

@[simp] theorem empty_apply (γt : LLBC.ThreadId) :
    (ThreadMagicSpecs.empty (GF := GF) (E := E)) γt = MagicSpecs.empty := rfl

theorem eq_iff_dist {ms₁ ms₂ : ThreadMagicSpecs GF E} :
    ms₁ = ms₂ ↔ ∀ n (γt : LLBC.ThreadId), ms₁ γt ≡{n}≡ ms₂ γt := by
  constructor
  · rintro rfl _ _; exact .rfl
  · intro h
    funext γt
    exact OFE.eq_dist.mpr (fun n => h n γt)

theorem eq_of_dist {ms₁ ms₂ : ThreadMagicSpecs GF E}
    (h : ∀ n (γt : LLBC.ThreadId), ms₁ γt ≡{n}≡ ms₂ γt) :
    ms₁ = ms₂ :=
  eq_iff_dist.mpr h

end InstancesAndEq

end ThreadMagicSpecs

namespace MagicSpecs

section Fixpoint

variable {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
  [_root_.Iris.InvGS_gen hlc GF] {E : LeanDev.ITree.Effect.{0}}

/-- Banach fixpoint for a contractive thread-indexed `MagicSpecs` step function `F`. -/
noncomputable def fixThread (F : ThreadMagicSpecs GF E → ThreadMagicSpecs GF E)
    [OFE.Contractive F] : ThreadMagicSpecs GF E :=
  fixpoint F

/-- Exact propositional unfolding equation for `MagicSpecs.fixThread`. -/
theorem fixThread_unfold (F : ThreadMagicSpecs GF E → ThreadMagicSpecs GF E)
    [hc : OFE.Contractive F] :
    fixThread F = F (fixThread F) :=
  fixpoint_unfold { f := F, contractive := hc }

/-- Pointwise unfolding equation at a thread handle `γt`. -/
theorem fixThread_unfold_at (F : ThreadMagicSpecs GF E → ThreadMagicSpecs GF E)
    [OFE.Contractive F] (γt : LLBC.ThreadId) :
    fixThread F γt = F (fixThread F) γt :=
  congrFun (fixThread_unfold F) γt

/-- Uniqueness of the `fixThread` Banach fixpoint. -/
theorem fixThread_unique (F : ThreadMagicSpecs GF E → ThreadMagicSpecs GF E)
    [hc : OFE.Contractive F] {x : ThreadMagicSpecs GF E} (hx : x = F x) :
    x = fixThread F :=
  fixpoint_unique (f := { f := F, contractive := hc }) hx

theorem fixThread_proper {F₁ F₂ : ThreadMagicSpecs GF E → ThreadMagicSpecs GF E}
    [OFE.Contractive F₁] [OFE.Contractive F₂] (h : ∀ x, F₁ x = F₂ x) :
    fixThread F₁ = fixThread F₂ :=
  fixpoint_proper h

end Fixpoint

end MagicSpecs

namespace ThreadMagicSpecs

noncomputable abbrev fix := @MagicSpecs.fixThread
abbrev fix_unfold := @MagicSpecs.fixThread_unfold
abbrev fix_unfold_at := @MagicSpecs.fixThread_unfold_at
abbrev fix_unique := @MagicSpecs.fixThread_unique
abbrev fix_proper := @MagicSpecs.fixThread_proper

section ContractivenessHelpers

variable {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
  [_root_.Iris.InvGS_gen hlc GF] {E : LeanDev.ITree.Effect.{0}}

/-- Composing Iris `▷` (`BILaterContractive`) with any `NonExpansive` predicate yields a
    `Contractive` function into `IProp GF`. -/
theorem later_contractive_of_ne {α : Type _} [OFE α]
    (f : α → IProp GF) [hf : OFE.NonExpansive f] :
    OFE.Contractive (fun x => iprop(▷ f x)) :=
  ⟨fun {_ _ _} h =>
    (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist
      (fun m hm => hf.ne (h m hm))⟩

/-- Pointwise `Contractive` for two-argument curried functions implies `Contractive`. -/
theorem contractive_fun₂ {α β₁ β₂ γ : Type _} [OFE α] [OFE γ]
    (f : α → β₁ → β₂ → γ) (hf : ∀ b₁ b₂, OFE.Contractive (fun a => f a b₁ b₂)) :
    OFE.Contractive f where
  distLater_dist h b₁ b₂ := (hf b₁ b₂).distLater_dist h

instance instNonExpansiveWpWithThread {R : Type} (γt : LLBC.ThreadId)
    (M : CoPset) (Φ_panic : IProp GF) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.NonExpansive (fun self : ThreadMagicSpecs GF E => wpWith (self γt) M Φ_panic t Φ) where
  ne {_ _ _} h := (instNonExpansiveWpWithMagicSpecs M Φ_panic t Φ).ne (h γt)

instance instNonExpansiveWpThread {R : Type} (γt : LLBC.ThreadId)
    (M : CoPset) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.NonExpansive (fun self : ThreadMagicSpecs GF E => wp (self γt) M t Φ) :=
  instNonExpansiveWpWithThread γt M iprop(False) t Φ

instance instContractiveLaterWpWithThread {R : Type} (γt : LLBC.ThreadId)
    (M : CoPset) (Φ_panic : IProp GF) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.Contractive (fun self : ThreadMagicSpecs GF E => iprop(▷ wpWith (self γt) M Φ_panic t Φ)) where
  distLater_dist h :=
    (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist
      (fun m hm => (instNonExpansiveWpWithMagicSpecs M Φ_panic t Φ).ne (h m hm γt))

instance instContractiveLaterWpThread {R : Type} (γt : LLBC.ThreadId)
    (M : CoPset) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.Contractive (fun self : ThreadMagicSpecs GF E => iprop(▷ wp (self γt) M t Φ)) :=
  instContractiveLaterWpWithThread γt M iprop(False) t Φ

instance instContractiveLaterWpWithMagicSpecs {R : Type}
    (M : CoPset) (Φ_panic : IProp GF) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.Contractive (fun ms : MagicSpecs GF E => iprop(▷ wpWith ms M Φ_panic t Φ)) where
  distLater_dist h :=
    (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist
      (fun m hm => (instNonExpansiveWpWithMagicSpecs M Φ_panic t Φ).ne (h m hm))

instance instContractiveLaterWpMagicSpecs {R : Type}
    (M : CoPset) (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    OFE.Contractive (fun ms : MagicSpecs GF E => iprop(▷ wp ms M t Φ)) :=
  instContractiveLaterWpWithMagicSpecs M iprop(False) t Φ

end ContractivenessHelpers

end ThreadMagicSpecs

namespace MagicSpecs

section OfDomainsFix

variable {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
  [_root_.Iris.InvGS_gen hlc GF]

/-- One step of the two-part domain-indexed fixpoint combining non-recursive `base` specs with
    contractive recursive `extra` specs (e.g. `spawn` / `scope`). -/
def ofDomainsFixStep
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (self : ThreadMagicSpecs GF SpecE) : ThreadMagicSpecs GF SpecE :=
  fun γt => ofDomains (fun dom => MagicSpecs.or (base γt dom) (extra self γt dom))

instance instContractiveOfDomainsFixStep
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [hc : OFE.Contractive extra] :
    OFE.Contractive (ofDomainsFixStep base extra) where
  distLater_dist h γt :=
    ofDomains_ne fun dom =>
      (instNonExpansive₂Or (E := SpecE)).ne .rfl (hc.distLater_dist h γt dom)

/-- Two-part Banach fixpoint combinator for `SpecE` thread-indexed magic specs:
    combines non-recursive `base` domain specs with contractive recursive `extra` domain specs. -/
noncomputable def ofDomainsFix
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] : ThreadMagicSpecs GF SpecE :=
  fixThread (ofDomainsFixStep base extra)

theorem ofDomainsFix_unfold
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) :
    ofDomainsFix base extra γt =
      ofDomains (fun dom => MagicSpecs.or (base γt dom) (extra (ofDomainsFix base extra) γt dom)) :=
  fixThread_unfold_at (ofDomainsFixStep base extra) γt

theorem ofDomainsFix_base
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) :
    (base γt c.domain).run c M Ψ ⊢ (ofDomainsFix base extra γt).run c M Ψ := by
  rw [ofDomainsFix_unfold]
  exact or_inl (base γt c.domain) (extra (ofDomainsFix base extra) γt c.domain) c M Ψ

theorem ofDomainsFix_extra
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) :
    (extra (ofDomainsFix base extra) γt c.domain).run c M Ψ ⊢
      (ofDomainsFix base extra γt).run c M Ψ := by
  rw [ofDomainsFix_unfold]
  exact or_inr (base γt c.domain) (extra (ofDomainsFix base extra) γt c.domain) c M Ψ

theorem wpWith_ofDomainsFix_base
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset) (Φ_panic : IProp GF)
    (c : SpecCall) (k : c.ret.TypeOf → ITree (BaseE ⊕ₑ SpecE) R) (Φ : R → IProp GF) :
    (base γt c.domain).run c M (fun o => wpWith (ofDomainsFix base extra γt) M Φ_panic (k o) Φ) ⊢
      wpWith (ofDomainsFix base extra γt) M Φ_panic (.vis (.inr c) k) Φ := by
  rw [wpWith_vis_inr (E := SpecE)]
  exact ofDomainsFix_base base extra γt c M _

theorem wpWith_ofDomainsFix_extra
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset) (Φ_panic : IProp GF)
    (c : SpecCall) (k : c.ret.TypeOf → ITree (BaseE ⊕ₑ SpecE) R) (Φ : R → IProp GF) :
    (extra (ofDomainsFix base extra) γt c.domain).run c M
        (fun o => wpWith (ofDomainsFix base extra γt) M Φ_panic (k o) Φ) ⊢
      wpWith (ofDomainsFix base extra γt) M Φ_panic (.vis (.inr c) k) Φ := by
  rw [wpWith_vis_inr (E := SpecE)]
  exact ofDomainsFix_extra base extra γt c M _

theorem wp_ofDomainsFix_base
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset)
    (c : SpecCall) (k : c.ret.TypeOf → ITree (BaseE ⊕ₑ SpecE) R) (Φ : R → IProp GF) :
    (base γt c.domain).run c M (fun o => wp (ofDomainsFix base extra γt) M (k o) Φ) ⊢
      wp (ofDomainsFix base extra γt) M (.vis (.inr c) k) Φ :=
  wpWith_ofDomainsFix_base base extra γt M iprop(False) c k Φ

theorem wp_ofDomainsFix_extra
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset)
    (c : SpecCall) (k : c.ret.TypeOf → ITree (BaseE ⊕ₑ SpecE) R) (Φ : R → IProp GF) :
    (extra (ofDomainsFix base extra) γt c.domain).run c M
        (fun o => wp (ofDomainsFix base extra γt) M (k o) Φ) ⊢
      wp (ofDomainsFix base extra γt) M (.vis (.inr c) k) Φ :=
  wpWith_ofDomainsFix_extra base extra γt M iprop(False) c k Φ

end OfDomainsFix

end MagicSpecs

end LeanDev.ITree.Iris
