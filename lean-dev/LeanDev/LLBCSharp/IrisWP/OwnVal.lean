import LeanDev.LLBC.Iris
import LeanDev.LLBCSharp.StateWF.CountingBase
import LeanDev.LLBCSharp.IrisWP.HLLCEvalRules

/-!
# Value-Level Ownership for `LLBCSharp` -> `(LLBC.Iris, HLLC.Iris)` (`OwnVal`)

Defines the pure translation bridges (`toLLBCLit`, `toLLBCField`, `toLLBCValStep`,
`toLLBCValHole`, `toLLBCTy`, `OwnPlainVal`, `CopyPlainVal`) and modular fractional
value-level ownership (`OwnValFrac` and `OwnVal`) bridging `LLBCSharp.Val`,
`LLBC.Val`, and `HLLC.Val`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Pure Bridges (`toLLBCLit`, `toLLBCField`, `toLLBCValHole`, `toLLBCTy`, `OwnPlainVal`) -/

/-- Translate an `LLBCSharp.Lit` to an `LLBC.Lit`. -/
abbrev toLLBCLit : LLBCSharp.Lit → LLBC.Lit :=
  LLBCSharp.evalLit

@[simp] theorem toLLBCLit_bool (b : Bool) : toLLBCLit (.bool b) = .bool b := rfl
@[simp] theorem toLLBCLit_int (n : Int) : toLLBCLit (.int n) = .int n := rfl
@[simp] theorem toLLBCLit_unit : toLLBCLit .unit = .unit := rfl

@[simp]
theorem toLLBCLit_inj {l₁ l₂ : LLBCSharp.Lit} :
    toLLBCLit l₁ = toLLBCLit l₂ ↔ l₁ = l₂ := by
  cases l₁ <;> cases l₂ <;> simp

/-- Translate an `LLBCSharp.Field` to an `LLBC.Field`. -/
def toLLBCField : LLBCSharp.Field → LLBC.Field
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right

/-- Translate an `LLBCSharp.ValStep` to an `LLBC.ValStep`. -/
def toLLBCValStep : LLBCSharp.ValStep → LLBC.ValStep
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right
  | .borrowMut => .borrowMut
  | .loanShr => .loanShr

/-- Translate an `LLBCSharp.ValHole` to an `LLBC.ValHole`. -/
def toLLBCValHole : LLBCSharp.ValHole → LLBC.ValHole
  | .here => .here
  | .step vh δ => .step (toLLBCValHole vh) (toLLBCValStep δ)

@[simp] theorem toLLBCValHole_here : toLLBCValHole .here = .here := rfl
@[simp] theorem toLLBCValHole_step (vh : LLBCSharp.ValHole) (δ : LLBCSharp.ValStep) :
    toLLBCValHole (.step vh δ) = .step (toLLBCValHole vh) (toLLBCValStep δ) := rfl

@[simp] theorem toLLBCValHole_append (vh₁ vh₂ : LLBCSharp.ValHole) :
    toLLBCValHole (vh₁.append vh₂) = (toLLBCValHole vh₁).append (toLLBCValHole vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [LLBCSharp.ValHole.append, LLBC.ValHole.append, ih]

/-- Translate an `LLBCSharp.ValHole` to a loan-free `LLBC.ValHole` by erasing `.loanShr` steps. -/
def stripShrValHole : LLBCSharp.ValHole → LLBC.ValHole
  | .here => .here
  | .step vh .loanShr => stripShrValHole vh
  | .step vh δ => .step (stripShrValHole vh) (toLLBCValStep δ)

@[simp] theorem stripShrValHole_here : stripShrValHole .here = .here := rfl
@[simp] theorem stripShrValHole_step_loanShr (vh : LLBCSharp.ValHole) :
    stripShrValHole (.step vh .loanShr) = stripShrValHole vh := rfl

@[simp] theorem stripShrValHole_insideSharedValue_false (vh : LLBCSharp.ValHole) :
    (stripShrValHole vh).insideSharedValue = Bool.false := by
  induction vh with
  | here => rfl
  | step vh δ ih =>
    cases δ <;> simp [stripShrValHole, toLLBCValStep,
      LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, ih]

theorem stripShrValHole_eq_toLLBCValHole_of_not_insideSharedValue {vh : LLBCSharp.ValHole}
    (h : vh.insideSharedValue = Bool.false) :
    stripShrValHole vh = toLLBCValHole vh := by
  induction vh with
  | here => rfl
  | step vh δ ih =>
    simp only [LLBCSharp.ValHole.insideSharedValue, Bool.or_eq_false_iff] at h
    rcases h with ⟨hδ, hvh⟩
    cases δ <;> simp [LLBCSharp.ValStep.isShared] at hδ <;>
      simp [stripShrValHole, toLLBCValHole, ih hvh]

@[simp] theorem stripShrValHole_append (vh₁ vh₂ : LLBCSharp.ValHole) :
    stripShrValHole (vh₁.append vh₂) = (stripShrValHole vh₁).append (stripShrValHole vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih =>
    cases δ <;> simp [LLBCSharp.ValHole.append, LLBC.ValHole.append, stripShrValHole, ih]

theorem llbc_stripShrLoans_of_update {v u w v' : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hstrip : w.stripShrLoans = u.stripShrLoans) :
    v'.stripShrLoans = v.stripShrLoans := by
  induction vh generalizing u w v' with
  | here =>
    simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook
    simp only [LLBC.Val.update, Option.some.injEq] at hupd; subst hupd
    exact hstrip
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> simp only [LLBC.Val.update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      cases hlook
      rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [LLBC.Val.stripShrLoans, hstrip])

/-- Translate an `LLBCSharp.Ty` to an `LLBC.Ty`. -/
def toLLBCTy : LLBCSharp.Ty → LLBC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (toLLBCTy τ₀) (toLLBCTy τ₁)
  | .sum τ₀ τ₁ => .sum (toLLBCTy τ₀) (toLLBCTy τ₁)
  | .ref ρ τ => .ref ρ (toLLBCTy τ)
  | .refMut ρ τ => .refMut ρ (toLLBCTy τ)
  | .rawPtr τ => .rawPtr (toLLBCTy τ)

@[simp]
theorem toLLBCTy_inj {τ₁ τ₂ : LLBCSharp.Ty} :
    toLLBCTy τ₁ = toLLBCTy τ₂ ↔ τ₁ = τ₂ := by
  constructor
  · induction τ₁ generalizing τ₂ with
    | bool | int | unit => cases τ₂ <;> simp [toLLBCTy]
    | pair _ _ ih₀ ih₁ => cases τ₂ <;> simp [toLLBCTy]; intro h₀ h₁; exact ⟨ih₀ h₀, ih₁ h₁⟩
    | sum _ _ ih₀ ih₁ => cases τ₂ <;> simp [toLLBCTy]; intro h₀ h₁; exact ⟨ih₀ h₀, ih₁ h₁⟩
    | ref _ _ ih => cases τ₂ <;> simp [toLLBCTy]; intro hρ hτ; exact ⟨hρ, ih hτ⟩
    | refMut _ _ ih => cases τ₂ <;> simp [toLLBCTy]; intro hρ hτ; exact ⟨hρ, ih hτ⟩
    | rawPtr _ ih => cases τ₂ <;> simp [toLLBCTy]; intro hτ; exact ih hτ
  · intro h; subst h; rfl

@[simp]
theorem sizeof_toLLBCTy (τ : LLBCSharp.Ty) : (toLLBCTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [toLLBCTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, *]

@[simp]
theorem fstSize_toLLBCTy (τ : LLBCSharp.Ty) : (toLLBCTy τ).fstSize = τ.fstSize := by
  cases τ <;> simp [toLLBCTy, LLBC.Ty.fstSize, LLBCSharp.Ty.fstSize]

@[simp]
theorem derefTy_toLLBCTy (τ : LLBCSharp.Ty) :
    (toLLBCTy τ).derefTy = toLLBCTy τ.derefTy := by
  cases τ <;> simp [toLLBCTy, LLBC.Ty.derefTy, LLBCSharp.Ty.derefTy]

@[simp]
theorem projTy_toLLBCTy (τ : LLBCSharp.Ty) (f : LLBCSharp.Field) :
    (toLLBCTy τ).projTy (toLLBCField f) = toLLBCTy (τ.projTy f) := by
  cases τ <;> cases f <;> simp [toLLBCTy, toLLBCField, LLBC.Ty.projTy, LLBCSharp.Ty.projTy]

theorem sizeof_toLLBCTy_eq_of_eqUpToRegions {τ₁ τ₂ : LLBCSharp.Ty}
    (h : τ₁.EqUpToRegions τ₂) : (toLLBCTy τ₁).sizeof = (toLLBCTy τ₂).sizeof := by
  simp only [sizeof_toLLBCTy]
  exact LLBCSharp.sizeof_eq_of_eqUpToRegions h

/-- Pure structural correspondence between plain (`lit`, `pair`, `left`, `right`)
    `LLBC.Val` and `HLLC.Val`. -/
inductive OwnPlainVal : LLBC.Val → HLLC.Val → Prop where
  | lit (l : LLBC.Lit) : OwnPlainVal (.lit l) (.lit l)
  | rawPtr (bi off : Nat) : OwnPlainVal (.rawPtr bi off) (.rawPtr bi off)
  | pair {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : HLLC.Val}
      (h₀ : OwnPlainVal v₀ hv₀) (h₁ : OwnPlainVal v₁ hv₁) :
      OwnPlainVal (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {v : LLBC.Val} {τ₁ : LLBC.Ty} {hv : HLLC.Val}
      (h : OwnPlainVal v hv) :
      OwnPlainVal (.left v τ₁) (.inl hv)
  | right {v : LLBC.Val} {τ₀ : LLBC.Ty} {hv : HLLC.Val}
      (h : OwnPlainVal v hv) :
      OwnPlainVal (.right v τ₀) (.inr hv)

namespace OwnPlainVal

theorem isLLBC {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    v.isLLBC = Bool.true := by
  induction h <;> simp [LLBC.Val.isLLBC, *]

theorem hasNoLoanShr {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    v.hasNoLoanShr = Bool.true := by
  induction h <;> simp [LLBC.Val.hasNoLoanShr, *]

theorem hasOuterLoan_false {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    v.hasOuterLoan = Bool.false := by
  induction h <;> simp [LLBC.Val.hasOuterLoan, *]

theorem canTakeMutBor {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    v.canTakeMutBor = Bool.true := by
  induction h <;> simp [LLBC.Val.canTakeMutBor, *]

theorem canTakeImmBor {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    v.canTakeImmBor = Bool.true := by
  induction h <;> simp [LLBC.Val.canTakeImmBor, *]

theorem canEndMutBor {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    v.canEndMutBor = Bool.true := by
  induction h <;> simp [LLBC.Val.canEndMutBor, *]

theorem containsLoan_false {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) (ℓ : LLBC.Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction h <;> simp [LLBC.Val.containsLoan, *]

theorem stripShrLoans {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    v.stripShrLoans = v :=
  LLBC.Val.stripShrLoans_eq_self h.hasNoLoanShr

theorem hllcValHasNoLam {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    LLBCSharp.hllcValHasNoLam hv = Bool.true := by
  induction h <;> simp [LLBCSharp.hllcValHasNoLam, *]

theorem det_hllc {v : LLBC.Val} {hv₀ hv₁ : HLLC.Val}
    (h₀ : OwnPlainVal v hv₀) (h₁ : OwnPlainVal v hv₁) : hv₀ = hv₁ := by
  induction h₀ generalizing hv₁ with
  | lit _ | rawPtr _ _ => cases h₁; rfl
  | pair _ _ ih₀ ih₁ => cases h₁ with | pair g₀ g₁ => rw [ih₀ g₀, ih₁ g₁]
  | left _ ih => cases h₁ with | left g => rw [ih g]
  | right _ ih => cases h₁ with | right g => rw [ih g]

theorem copy_self {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    LLBC.CopyVal v v := by
  induction h with
  | lit l => exact .scalar l
  | rawPtr bi off => exact .rawPtr bi off
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ ih => exact .sumLeft ih
  | right _ ih => exact .sumRight ih

theorem copy_eq {v v' : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainVal v hv) (hcopy : LLBC.CopyVal v v') : v' = v := by
  induction h generalizing v' with
  | lit _ | rawPtr _ _ => cases hcopy; rfl
  | pair _ _ ih₀ ih₁ => cases hcopy with | pair g₀ g₁ => rw [ih₀ g₀, ih₁ g₁]
  | left _ ih => cases hcopy with | sumLeft g => rw [ih g]
  | right _ ih => cases hcopy with | sumRight g => rw [ih g]

theorem copyVal_iff_of_ownPlain {v v' : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainVal v hv) :
    LLBC.CopyVal v v' ↔ v' = v :=
  ⟨fun hcopy => h.copy_eq hcopy, fun heq => heq ▸ h.copy_self⟩

theorem exists_valConcretizes {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    ∃ vs : PL.PLVal, ∀ addrof : LLBC.Loan → PL.Addr,
      LLBC.Iris.ValConcretizes addrof v vs := by
  induction h with
  | lit l => exact ⟨[.lit (PL.compileLit l)], fun _ => rfl⟩
  | rawPtr bi off => exact ⟨[.ptr ⟨bi, off⟩], fun _ => rfl⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨vs₀, h₀⟩ := ih₀
    obtain ⟨vs₁, h₁⟩ := ih₁
    exact ⟨vs₀ ++ vs₁, fun addrof => ⟨vs₀, vs₁, rfl, h₀ addrof, h₁ addrof⟩⟩
  | @left v τ₁ _ _ ih =>
    obtain ⟨vs₀, h₀⟩ := ih
    refine ⟨.false :: (vs₀ ++ List.replicate (τ₁.sizeof - v.sizeof) .false), fun addrof => ?_⟩
    exact ⟨vs₀, List.replicate (τ₁.sizeof - v.sizeof) .false, rfl, h₀ addrof, List.length_replicate⟩
  | @right v τ₀ _ _ ih =>
    obtain ⟨vs₀, h₀⟩ := ih
    refine ⟨.true :: (vs₀ ++ List.replicate (τ₀.sizeof - v.sizeof) .false), fun addrof => ?_⟩
    exact ⟨vs₀, List.replicate (τ₀.sizeof - v.sizeof) .false, rfl, h₀ addrof, List.length_replicate⟩

theorem valConcretizes_agree_addrof {addrof₁ addrof₂ : LLBC.Loan → PL.Addr}
    {v : LLBC.Val} {hv : HLLC.Val} {vs : PL.PLVal}
    (h : OwnPlainVal v hv) (hc : LLBC.Iris.ValConcretizes addrof₁ v vs) :
    LLBC.Iris.ValConcretizes addrof₂ v vs := by
  induction h generalizing vs with
  | lit _ | rawPtr _ _ => exact hc
  | pair _ _ ih₀ ih₁ =>
    rcases hc with ⟨vs₀, vs₁, rfl, hc₀, hc₁⟩
    exact ⟨vs₀, vs₁, rfl, ih₀ hc₀, ih₁ hc₁⟩
  | left _ ih =>
    rcases hc with ⟨vs₀, pad, rfl, hc₀, hpad⟩
    exact ⟨vs₀, pad, rfl, ih hc₀, hpad⟩
  | right _ ih =>
    rcases hc with ⟨vs₀, pad, rfl, hc₀, hpad⟩
    exact ⟨vs₀, pad, rfl, ih hc₀, hpad⟩

theorem hasValConcretizes_of_valConcretizes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {addrof : LLBC.Loan → PL.Addr}
    {v : LLBC.Val} {hv : HLLC.Val} {vs : PL.PLVal}
    (h : OwnPlainVal v hv) (hc : LLBC.Iris.ValConcretizes addrof v vs) :
    ⊢@{IProp GF} LLBC.Iris.HasValConcretizes v vs := by
  induction h generalizing vs with
  | lit _ | rawPtr _ _ =>
    dsimp only [LLBC.Iris.HasValConcretizes]
    ipureintro; exact hc
  | pair _ _ ih₀ ih₁ =>
    rcases hc with ⟨vs₀, vs₁, rfl, hc₀, hc₁⟩
    dsimp only [LLBC.Iris.HasValConcretizes]
    iexists vs₀, vs₁
    isplit; · ipureintro; rfl
    isplit; · exact ih₀ hc₀
    · exact ih₁ hc₁
  | left _ ih =>
    rcases hc with ⟨vs₀, pad, rfl, hc₀, hpad⟩
    dsimp only [LLBC.Iris.HasValConcretizes]
    iexists vs₀, pad
    isplit; · ipureintro; exact ⟨rfl, hpad⟩
    · exact ih hc₀
  | right _ ih =>
    rcases hc with ⟨vs₀, pad, rfl, hc₀, hpad⟩
    dsimp only [LLBC.Iris.HasValConcretizes]
    iexists vs₀, pad
    isplit; · ipureintro; exact ⟨rfl, hpad⟩
    · exact ih hc₀

theorem exists_hasValConcretizes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    ∃ vs : PL.PLVal, ⊢@{IProp GF} LLBC.Iris.HasValConcretizes v vs := by
  obtain ⟨vs, hvs⟩ := h.exists_valConcretizes
  exact ⟨vs, h.hasValConcretizes_of_valConcretizes (hvs (fun _ => default))⟩

end OwnPlainVal

/-- Type-indexed plain-value correspondence `OwnPlainValTy τ v_llbc hv`,
    enforcing constructor alignment and sum-branch padding sizes matching `τ`. -/
inductive OwnPlainValTy : LLBCSharp.Ty → LLBC.Val → HLLC.Val → Prop where
  | bool (b : Bool) : OwnPlainValTy .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : OwnPlainValTy .int (.lit (.int n)) (.lit (.int n))
  | unit : OwnPlainValTy .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : LLBCSharp.Ty) :
      OwnPlainValTy (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : HLLC.Val}
      (h₀ : OwnPlainValTy τ₀ v₀ hv₀) (h₁ : OwnPlainValTy τ₁ v₁ hv₁) :
      OwnPlainValTy (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv : HLLC.Val}
      (h : OwnPlainValTy τ₀ v hv) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof) :
      OwnPlainValTy (.sum τ₀ τ₁) (.left v τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv : HLLC.Val}
      (h : OwnPlainValTy τ₁ v hv) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof) :
      OwnPlainValTy (.sum τ₀ τ₁) (.right v τ₀_llbc) (.inr hv)

namespace OwnPlainValTy

theorem left_toLLBC {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ₀ v hv) :
    OwnPlainValTy (.sum τ₀ τ₁) (.left v (toLLBCTy τ₁)) (.inl hv) :=
  .left h (sizeof_toLLBCTy τ₁)

theorem right_toLLBC {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ₁ v hv) :
    OwnPlainValTy (.sum τ₀ τ₁) (.right v (toLLBCTy τ₀)) (.inr hv) :=
  .right h (sizeof_toLLBCTy τ₀)

theorem to_ownPlainVal {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v hv) : OwnPlainVal v hv := by
  induction h with
  | bool b => exact .lit (.bool b)
  | int n => exact .lit (.int n)
  | unit => exact .lit .unit
  | rawPtr bi off _ => exact .rawPtr bi off
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

theorem sizeof_eq {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v hv) : v.sizeof = τ.sizeof := by
  induction h <;> simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, *]

theorem copy_self {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v hv) : LLBC.CopyVal v v :=
  h.to_ownPlainVal.copy_self

theorem copy_eq {τ : LLBCSharp.Ty} {v v' : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v hv) (hcopy : LLBC.CopyVal v v') : v' = v :=
  h.to_ownPlainVal.copy_eq hcopy

theorem valHasType (prog : HLLC.Prog := []) {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v hv) : HLLC.ValHasType prog hv (eraseTySharp τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

theorem eqUpToRegions {τ τ' : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v hv) (heq : τ.EqUpToRegions τ') : OwnPlainValTy τ' v hv := by
  induction h generalizing τ' with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | rawPtr bi off _ => cases heq with | rawPtr _ => exact .rawPtr bi off _
  | pair _ _ ih₀ ih₁ => cases heq with | pair r₀ r₁ => exact .pair (ih₀ r₀) (ih₁ r₁)
  | left _ hsz₁ ih =>
    cases heq with | sum r₀ r₁ => exact .left (ih r₀) (hsz₁.trans (LLBCSharp.sizeof_eq_of_eqUpToRegions r₁))
  | right _ hsz₀ ih =>
    cases heq with | sum r₀ r₁ => exact .right (ih r₁) (hsz₀.trans (LLBCSharp.sizeof_eq_of_eqUpToRegions r₀))

theorem inv_int {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy .int v hv) : ∃ n : Int, v = .lit (.int n) ∧ hv = .lit (.int n) := by
  cases h with | int n => exact ⟨n, rfl, rfl⟩

theorem inv_bool {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy .bool v hv) : ∃ b : Bool, v = .lit (.bool b) ∧ hv = .lit (.bool b) := by
  cases h with | bool b => exact ⟨b, rfl, rfl⟩

theorem inv_unit {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy .unit v hv) : v = .lit .unit ∧ hv = .lit .unit := by
  cases h; exact ⟨rfl, rfl⟩

theorem inv_rawPtr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy (.rawPtr τ) v hv) :
    ∃ bi off : Nat, v = .rawPtr bi off ∧ hv = .rawPtr bi off := by
  cases h with | rawPtr bi off _ => exact ⟨bi, off, rfl, rfl⟩

theorem inv_pair {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy (.pair τ₀ τ₁) v hv) :
    ∃ v₀ v₁ hv₀ hv₁, v = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      OwnPlainValTy τ₀ v₀ hv₀ ∧ OwnPlainValTy τ₁ v₁ hv₁ := by
  cases h with | pair h₀ h₁ => exact ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

theorem inv_sum {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy (.sum τ₀ τ₁) v hv) :
    (∃ v₀ τ₁_llbc hv₀, v = .left v₀ τ₁_llbc ∧ hv = .inl hv₀ ∧
      τ₁_llbc.sizeof = τ₁.sizeof ∧ v₀.sizeof = τ₀.sizeof ∧ OwnPlainValTy τ₀ v₀ hv₀) ∨
    (∃ v₁ τ₀_llbc hv₁, v = .right v₁ τ₀_llbc ∧ hv = .inr hv₁ ∧
      τ₀_llbc.sizeof = τ₀.sizeof ∧ v₁.sizeof = τ₁.sizeof ∧ OwnPlainValTy τ₁ v₁ hv₁) := by
  cases h with
  | left h₀ hsz => exact Or.inl ⟨_, _, _, rfl, rfl, hsz, h₀.sizeof_eq, h₀⟩
  | right h₁ hsz => exact Or.inr ⟨_, _, _, rfl, rfl, hsz, h₁.sizeof_eq, h₁⟩

theorem inv_sum_left {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv₀ : HLLC.Val}
    (h : OwnPlainValTy (.sum τ₀ τ₁) v (.inl hv₀)) :
    ∃ v₀ τ₁_llbc, v = .left v₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ OwnPlainValTy τ₀ v₀ hv₀ := by
  cases h with | left h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

theorem inv_sum_right {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv₀ : HLLC.Val}
    (h : OwnPlainValTy (.sum τ₀ τ₁) v (.inr hv₀)) :
    ∃ v₀ τ₀_llbc, v = .right v₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ OwnPlainValTy τ₁ v₀ hv₀ := by
  cases h with | right h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

end OwnPlainValTy

/-- Copy relation on plain runtime `LLBC.Val`s: plain values copy identically (`v' = v`). -/
def CopyPlainVal (v v' : LLBC.Val) : Prop :=
  (∃ hv, OwnPlainVal v hv) ∧ v' = v

theorem CopyPlainVal.to_llbc {v v' : LLBC.Val} (h : CopyPlainVal v v') :
    LLBC.CopyVal v v' := by
  rcases h with ⟨⟨hv, hp⟩, rfl⟩
  exact hp.copy_self

theorem OwnPlainVal.copyPlain_iff {v v' : LLBC.Val} {hv : HLLC.Val} (h : OwnPlainVal v hv) :
    CopyPlainVal v v' ↔ v' = v :=
  ⟨fun hc => hc.2, fun heq => ⟨⟨hv, h⟩, heq⟩⟩

theorem OwnPlainVal.llbcCopy_iff_copyPlain {v v' : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainVal v hv) :
    LLBC.CopyVal v v' ↔ CopyPlainVal v v' :=
  (h.copyVal_iff_of_ownPlain).trans (h.copyPlain_iff).symm

/-- Translate a concrete plain `LLBCSharp.Val` (`lit`, `pair`, `left`, `right`) to `LLBC.Val`. -/
def toLLBCPlainVal? : LLBCSharp.Val → Option LLBC.Val
  | .lit l => some (.lit (toLLBCLit l))
  | .rawPtr bi off _ => some (.rawPtr bi off)
  | .pair v₀ v₁ =>
      match toLLBCPlainVal? v₀, toLLBCPlainVal? v₁ with
      | some w₀, some w₁ => some (.pair w₀ w₁)
      | _, _ => none
  | .left v τ₁ => (toLLBCPlainVal? v).map (fun w => .left w (toLLBCTy τ₁))
  | .right v τ₀ => (toLLBCPlainVal? v).map (fun w => .right w (toLLBCTy τ₀))
  | _ => none

theorem toLLBCPlainVal?_ownPlain {v : LLBCSharp.Val} {v_llbc : LLBC.Val}
    (h : toLLBCPlainVal? v = some v_llbc) :
    ∃ hv, OwnPlainVal v_llbc hv := by
  induction v generalizing v_llbc with
  | lit l => simp [toLLBCPlainVal?] at h; subst h; exact ⟨_, .lit _⟩
  | rawPtr bi off _ => simp [toLLBCPlainVal?] at h; subst h; exact ⟨_, .rawPtr bi off⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [toLLBCPlainVal?] at h
    cases h₀ : toLLBCPlainVal? v₀ <;> cases h₁ : toLLBCPlainVal? v₁ <;>
      simp [h₀, h₁] at h
    subst h
    obtain ⟨hv₀, hp₀⟩ := ih₀ h₀
    obtain ⟨hv₁, hp₁⟩ := ih₁ h₁
    exact ⟨.pair hv₀ hv₁, .pair hp₀ hp₁⟩
  | left v τ₁ ih =>
    simp only [toLLBCPlainVal?, Option.map_eq_some_iff] at h
    rcases h with ⟨w, hw, rfl⟩
    obtain ⟨hv, hp⟩ := ih hw
    exact ⟨.inl hv, .left hp⟩
  | right v τ₀ ih =>
    simp only [toLLBCPlainVal?, Option.map_eq_some_iff] at h
    rcases h with ⟨w, hw, rfl⟩
    obtain ⟨hv, hp⟩ := ih hw
    exact ⟨.inr hv, .right hp⟩
  | _ => simp [toLLBCPlainVal?] at h

theorem isPlainVal_of_toLLBCPlainVal? {v : LLBCSharp.Val} {v_llbc : LLBC.Val}
    (h : toLLBCPlainVal? v = some v_llbc) :
    v.isPlainVal = Bool.true ∧ v.isConcrete = Bool.true := by
  induction v generalizing v_llbc with
  | lit _ | rawPtr _ _ _ => simp [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.isConcrete]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [toLLBCPlainVal?] at h
    cases h₀ : toLLBCPlainVal? v₀ <;> cases h₁ : toLLBCPlainVal? v₁ <;>
      simp [h₀, h₁] at h
    have g₀ := ih₀ h₀
    have g₁ := ih₁ h₁
    simp [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.isConcrete, g₀, g₁]
  | left v τ₁ ih | right v τ₀ ih =>
    simp only [toLLBCPlainVal?, Option.map_eq_some_iff] at h
    rcases h with ⟨w, hw, _⟩
    simpa [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.isConcrete] using ih hw
  | _ => simp [toLLBCPlainVal?] at h

theorem copyVal_concrete_plain_eq {m : SymMode} {Ω : State} {v v' : LLBCSharp.Val}
    (hp : v.isPlainVal = Bool.true) (hc : v.isConcrete = Bool.true)
    (hcopy : LLBCSharp.CopyVal m Ω v v') : v' = v := by
  induction hcopy with
  | scalar _ | rawPtr _ _ _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.isConcrete] at hp hc
    rw [ih₀ hp.1 hc.1, ih₁ hp.2 hc.2]
  | sumLeft _ ih | sumRight _ ih =>
    simp [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.isConcrete] at hp hc
    rw [ih hp hc]
  | sharedBorrow _ _ | sharedLoan _ | sym _ _ =>
    simp [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.isConcrete] at hp hc

theorem toLLBCPlainVal?_copyVal {m : SymMode} {Ω : State} {v v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} (ht : toLLBCPlainVal? v = some v_llbc)
    (hcopy : LLBCSharp.CopyVal m Ω v v') :
    v' = v ∧ CopyPlainVal v_llbc v_llbc ∧ LLBC.CopyVal v_llbc v_llbc := by
  obtain ⟨hp, hc⟩ := isPlainVal_of_toLLBCPlainVal? ht
  obtain ⟨hv, hown⟩ := toLLBCPlainVal?_ownPlain ht
  exact ⟨copyVal_concrete_plain_eq hp hc hcopy, ⟨⟨hv, hown⟩, rfl⟩, hown.copy_self⟩

/-! ## Section 2: Shared-Loan Context (`ShrCtx`) and Fractional Accounting (`FracMap`) -/

/-- Canonical shared-loan target map: maps each active shared loan `ℓ : LLBCSharp.Loan`
    to `(u_pl, hv_s)`, the runtime `LLBC.Val` stored in `ℓ_pl ↦shr{q} u_pl` and its `HLLC.Val`. -/
abbrev ShrCtx := LLBCSharp.Loan → Option (LLBC.Val × HLLC.Val)

namespace ShrCtx

def empty : ShrCtx := fun _ => none

def put (S : ShrCtx) (ℓ : LLBCSharp.Loan) (v? : Option (LLBC.Val × HLLC.Val)) : ShrCtx :=
  fun ℓ' => if ℓ' == ℓ then v? else S ℓ'

@[simp] theorem put_self (S : ShrCtx) (ℓ : LLBCSharp.Loan) (v? : Option (LLBC.Val × HLLC.Val)) :
    (S.put ℓ v?) ℓ = v? := by
  simp [put]

@[simp] theorem put_ne (S : ShrCtx) {ℓ ℓ' : LLBCSharp.Loan} (v? : Option (LLBC.Val × HLLC.Val))
    (hne : ℓ' ≠ ℓ) : (S.put ℓ v?) ℓ' = S ℓ' := by
  simp [put, beq_iff_eq, hne]

end ShrCtx

/-- Non-negative rational numbers `{ q : Rat // 0 ≤ q }`. -/
abbrev Qnn := { q : Rat // 0 ≤ q }

namespace Qnn

def zero : Qnn := ⟨0, by decide⟩
instance : Zero Qnn := ⟨zero⟩

def ofQp (q : Qp) : Qnn := ⟨q.val, Rat.le_of_lt q.property⟩

def add (a b : Qnn) : Qnn := ⟨a.val + b.val, by have := a.property; have := b.property; grind⟩
instance : Add Qnn := ⟨add⟩

def sub (a b : Qnn) : Qnn :=
  if h : b.val < a.val then ⟨a.val - b.val, by grind⟩ else 0

def half (a : Qnn) : Qnn := ⟨a.val / 2, by have := a.property; grind⟩

@[simp] theorem zero_val : (0 : Qnn).val = 0 := rfl
@[simp] theorem ofQp_val (q : Qp) : (ofQp q).val = q.val := rfl
@[simp] theorem add_val (a b : Qnn) : (a + b).val = a.val + b.val := rfl
@[simp] theorem half_val (a : Qnn) : a.half.val = a.val / 2 := rfl

@[simp] theorem add_zero (a : Qnn) : a + 0 = a := Subtype.ext (by change a.val + 0 = a.val; grind)
@[simp] theorem zero_add (a : Qnn) : 0 + a = a := Subtype.ext (by change 0 + a.val = a.val; grind)
theorem add_comm (a b : Qnn) : a + b = b + a := Subtype.ext (Rat.add_comm _ _)
theorem add_assoc (a b c : Qnn) : (a + b) + c = a + (b + c) := Subtype.ext (Rat.add_assoc _ _ _)
@[simp] theorem half_add_half (a : Qnn) : a.half + a.half = a :=
  Subtype.ext (by change a.val / 2 + a.val / 2 = a.val; grind)
@[simp] theorem sub_zero (a : Qnn) : sub a 0 = a := by
  by_cases hlt : (0 : Rat) < a.val
  · simp [sub, hlt]; exact Subtype.ext (by change a.val - 0 = a.val; grind)
  · simp [sub, hlt]; exact Subtype.ext (by have := a.property; change 0 = a.val; grind)
@[simp] theorem zero_sub (a : Qnn) : sub 0 a = 0 := by
  by_cases hlt : a.val < (0 : Rat)
  · have := a.property; grind
  · simp [sub, hlt]
theorem add_sub_cancel {a r : Qnn} (h : r.val ≤ a.val) : r + sub a r = a := by
  by_cases hlt : r.val < a.val
  · simp [sub, hlt]; exact Subtype.ext (by change r.val + (a.val - r.val) = a.val; grind)
  · simp [sub, hlt]; exact Subtype.ext (by grind)

theorem eq_zero_of_not_pos {q : Qnn} (h : ¬ 0 < q.val) : q = 0 :=
  Subtype.ext (by have := q.property; change q.val = 0; grind)

end Qnn

/-- Non-negative path-indexed fraction vector with finite range (`@[ext]` reduces equality to `fn`). -/
@[ext]
structure NFrac where
  fn : List LLBC.ValStep → Qnn
  finite_range : ∃ S : List Qnn, ∀ p, fn p ∈ S

namespace NFrac

def constQnn (c : Qnn) : NFrac where
  fn _ := c
  finite_range := ⟨[c], fun _ => List.mem_singleton.mpr rfl⟩

def zero : NFrac := constQnn 0
instance : Zero NFrac := ⟨zero⟩

def constQp (q : Qp) : NFrac := constQnn (Qnn.ofQp q)

def here (F : NFrac) : Qnn := F.fn []

def step (δ : LLBC.ValStep) (F : NFrac) : NFrac where
  fn p := F.fn (δ :: p)
  finite_range := let ⟨S, hS⟩ := F.finite_range; ⟨S, fun p => hS (δ :: p)⟩

def atHole : LLBC.ValHole → NFrac → NFrac
  | .here, F => F
  | .step vh δ, F => (atHole vh F).step δ

def add (F₁ F₂ : NFrac) : NFrac where
  fn p := F₁.fn p + F₂.fn p
  finite_range := by
    obtain ⟨S₁, h₁⟩ := F₁.finite_range
    obtain ⟨S₂, h₂⟩ := F₂.finite_range
    refine ⟨S₁.flatMap (fun a => S₂.map (fun b => a + b)), fun p => ?_⟩
    exact List.mem_flatMap.mpr ⟨F₁.fn p, h₁ p, List.mem_map_of_mem (h₂ p)⟩

instance : Add NFrac := ⟨add⟩

def sub (F₁ F₂ : NFrac) : NFrac where
  fn p := Qnn.sub (F₁.fn p) (F₂.fn p)
  finite_range := by
    obtain ⟨S₁, h₁⟩ := F₁.finite_range
    obtain ⟨S₂, h₂⟩ := F₂.finite_range
    refine ⟨S₁.flatMap (fun a => S₂.map (fun b => Qnn.sub a b)), fun p => ?_⟩
    exact List.mem_flatMap.mpr ⟨F₁.fn p, h₁ p, List.mem_map_of_mem (h₂ p)⟩

def half (F : NFrac) : NFrac where
  fn p := (F.fn p).half
  finite_range := by
    obtain ⟨S, hS⟩ := F.finite_range
    exact ⟨S.map Qnn.half, fun p => List.mem_map_of_mem (hS p)⟩

def le (F₁ F₂ : NFrac) : Prop := ∀ p, (F₁.fn p).val ≤ (F₂.fn p).val

/-- Embed `G` under single step `δ` and `0` on all other steps / at `[]`. -/
def embedStep (δ : LLBC.ValStep) (G : NFrac) : NFrac where
  fn
    | [] => 0
    | δ' :: p => if δ' == δ then G.fn p else 0
  finite_range := by
    obtain ⟨S, hS⟩ := G.finite_range
    refine ⟨0 :: S, fun p => ?_⟩
    cases p with
    | nil => exact List.mem_cons_self
    | cons δ' p =>
      dsimp only
      split
      · exact List.mem_cons_of_mem _ (hS p)
      · exact List.mem_cons_self

/-- Embed `G` at `vh : LLBC.ValHole` (and `0` outside `vh`). -/
def embedHole : LLBC.ValHole → NFrac → NFrac
  | .here, G => G
  | .step vh δ, G => embedHole vh (embedStep δ G)

@[simp] theorem zero_fn (p : List LLBC.ValStep) : (0 : NFrac).fn p = 0 := rfl
@[simp] theorem constQp_fn (q : Qp) (p : List LLBC.ValStep) : (constQp q).fn p = Qnn.ofQp q := rfl
@[simp] theorem add_fn (F₁ F₂ : NFrac) (p : List LLBC.ValStep) :
    (F₁ + F₂).fn p = F₁.fn p + F₂.fn p := rfl
@[simp] theorem sub_fn (F₁ F₂ : NFrac) (p : List LLBC.ValStep) :
    (sub F₁ F₂).fn p = Qnn.sub (F₁.fn p) (F₂.fn p) := rfl
@[simp] theorem half_fn (F : NFrac) (p : List LLBC.ValStep) :
    F.half.fn p = (F.fn p).half := rfl
@[simp] theorem step_fn (δ : LLBC.ValStep) (F : NFrac) (p : List LLBC.ValStep) :
    (F.step δ).fn p = F.fn (δ :: p) := rfl
theorem here_def (F : NFrac) : F.here = F.fn [] := rfl

@[simp] theorem zero_here : (0 : NFrac).here = 0 := rfl
@[simp] theorem zero_step (δ : LLBC.ValStep) : (0 : NFrac).step δ = 0 := by ext p; rfl
@[simp] theorem zero_atHole (vh : LLBC.ValHole) : (0 : NFrac).atHole vh = 0 := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [atHole, ih]

@[simp] theorem constQp_here (q : Qp) : (constQp q).here = Qnn.ofQp q := rfl
@[simp] theorem constQp_step (q : Qp) (δ : LLBC.ValStep) : (constQp q).step δ = constQp q := by
  ext p; rfl
@[simp] theorem constQp_atHole (q : Qp) (vh : LLBC.ValHole) :
    (constQp q).atHole vh = constQp q := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [atHole, ih]

@[simp] theorem add_here (F₁ F₂ : NFrac) : (F₁ + F₂).here = F₁.here + F₂.here := rfl
@[simp] theorem add_step (F₁ F₂ : NFrac) (δ : LLBC.ValStep) :
    (F₁ + F₂).step δ = F₁.step δ + F₂.step δ := by ext p; rfl
@[simp] theorem add_atHole (F₁ F₂ : NFrac) (vh : LLBC.ValHole) :
    (F₁ + F₂).atHole vh = F₁.atHole vh + F₂.atHole vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [atHole, ih]

@[simp] theorem sub_step (F₁ F₂ : NFrac) (δ : LLBC.ValStep) :
    (sub F₁ F₂).step δ = sub (F₁.step δ) (F₂.step δ) := by ext p; rfl
@[simp] theorem sub_atHole (F₁ F₂ : NFrac) (vh : LLBC.ValHole) :
    (sub F₁ F₂).atHole vh = sub (F₁.atHole vh) (F₂.atHole vh) := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [atHole, ih]

@[simp] theorem embedStep_here (δ : LLBC.ValStep) (G : NFrac) : (embedStep δ G).here = 0 := rfl
@[simp] theorem embedStep_step_self (δ : LLBC.ValStep) (G : NFrac) :
    (embedStep δ G).step δ = G := by ext p; simp [embedStep]
@[simp] theorem embedStep_step_ne {δ δ' : LLBC.ValStep} (hne : δ' ≠ δ) (G : NFrac) :
    (embedStep δ G).step δ' = 0 := by ext p; simp [embedStep, beq_iff_eq, hne]
@[simp] theorem embedHole_atHole (vh : LLBC.ValHole) (G : NFrac) :
    (embedHole vh G).atHole vh = G := by
  induction vh generalizing G with
  | here => rfl
  | step vh δ ih => simp [embedHole, atHole, ih]

@[simp] theorem add_zero (F : NFrac) : F + 0 = F := by ext p; simp
@[simp] theorem zero_add (F : NFrac) : 0 + F = F := by ext p; simp
theorem add_comm (F₁ F₂ : NFrac) : F₁ + F₂ = F₂ + F₁ := by
  ext p; exact congrArg Subtype.val (Qnn.add_comm (F₁.fn p) (F₂.fn p))
theorem add_assoc (F₁ F₂ F₃ : NFrac) : (F₁ + F₂) + F₃ = F₁ + (F₂ + F₃) := by
  ext p; exact congrArg Subtype.val (Qnn.add_assoc (F₁.fn p) (F₂.fn p) (F₃.fn p))
@[simp] theorem half_add_half (F : NFrac) : F.half + F.half = F := by ext p; simp
@[simp] theorem half_zero : (0 : NFrac).half = 0 := by
  ext p; change (0 : Rat) / 2 = 0; grind
@[simp] theorem sub_zero (F : NFrac) : sub F 0 = F := by ext p; simp
@[simp] theorem zero_sub (F : NFrac) : sub 0 F = 0 := by ext p; simp
theorem add_sub_cancel {F R : NFrac} (h : R.le F) : R + sub F R = F := by
  ext p; exact congrArg Subtype.val (Qnn.add_sub_cancel (h p))

theorem le_refl (F : NFrac) : F.le F := fun _ => Rat.le_refl
theorem le_trans {F₁ F₂ F₃ : NFrac} (h₁ : F₁.le F₂) (h₂ : F₂.le F₃) : F₁.le F₃ :=
  fun p => Rat.le_trans (h₁ p) (h₂ p)
theorem le_add_left (F₁ F₂ : NFrac) : F₁.le (F₁ + F₂) := fun p => by
  have := (F₂.fn p).property; simp; grind
theorem le_add_right (F₁ F₂ : NFrac) : F₂.le (F₁ + F₂) := fun p => by
  have := (F₁.fn p).property; simp; grind
theorem le_sub {R X Y : NFrac} (h : R.le (X + Y)) : (sub R Y).le X := fun p => by
  have hp := h p
  simp only [sub_fn, add_fn, Qnn.add_val] at hp ⊢
  unfold Qnn.sub; split
  · change (R.fn p).val - (Y.fn p).val ≤ (X.fn p).val; grind
  · exact (X.fn p).property

end NFrac

/-- Non-identically-zero path-indexed fraction (used in `FracMap`, `optShrTok`, `rawShrTok`). -/
abbrev ShrFrac := { F : NFrac // ∃ p, 0 < (F.fn p).val }

namespace ShrFrac

def const (q : Qp) : ShrFrac := ⟨NFrac.constQp q, ⟨[], q.property⟩⟩

def add (f₁ f₂ : ShrFrac) : ShrFrac :=
  ⟨f₁.val + f₂.val, let ⟨p, hp⟩ := f₁.property; ⟨p, by
    have h2 := (f₂.val.fn p).property
    simp only [NFrac.add_fn, Qnn.add_val]; grind⟩⟩

instance : Add ShrFrac := ⟨add⟩

def half (f : ShrFrac) : ShrFrac :=
  ⟨f.val.half, let ⟨p, hp⟩ := f.property; ⟨p, by simp only [NFrac.half_fn, Qnn.half_val]; grind⟩⟩

def IsPos (f : ShrFrac) : Prop := ∀ p, 0 < (f.val.fn p).val

@[simp] theorem const_val (q : Qp) : (const q).val = NFrac.constQp q := rfl
@[simp] theorem add_val (f₁ f₂ : ShrFrac) : (f₁ + f₂).val = f₁.val + f₂.val := rfl
@[simp] theorem half_val (f : ShrFrac) : f.half.val = f.val.half := rfl

theorem add_comm (f₁ f₂ : ShrFrac) : f₁ + f₂ = f₂ + f₁ := Subtype.ext (NFrac.add_comm _ _)
theorem add_assoc (f₁ f₂ f₃ : ShrFrac) : (f₁ + f₂) + f₃ = f₁ + (f₂ + f₃) :=
  Subtype.ext (NFrac.add_assoc _ _ _)
@[simp] theorem half_add_half (f : ShrFrac) : f.half + f.half = f :=
  Subtype.ext (NFrac.half_add_half _)
@[simp] theorem half_const (q : Qp) : (const q).half = const q.half := by
  apply Subtype.ext; ext p; rfl

end ShrFrac

/-- Everywhere-positive path-indexed fraction (used in `OwnShrPayload`, `OwnValLoanFrac`, active `f_pool`). -/
abbrev PosFrac := { F : NFrac // ∀ p, 0 < (F.fn p).val }

namespace PosFrac

def const (q : Qp) : PosFrac := ⟨NFrac.constQp q, fun _ => q.property⟩
instance : One PosFrac := ⟨const 1⟩

def toShrFrac (F : PosFrac) : ShrFrac := ⟨F.val, ⟨[], F.property []⟩⟩
def here (F : PosFrac) : Qp := ⟨(F.val.here).val, F.property []⟩
def step (δ : LLBC.ValStep) (F : PosFrac) : PosFrac :=
  ⟨F.val.step δ, fun p => F.property (δ :: p)⟩

def atHole : LLBC.ValHole → PosFrac → PosFrac
  | .here, F => F
  | .step vh δ, F => (atHole vh F).step δ

def add (F₁ F₂ : PosFrac) : PosFrac :=
  ⟨F₁.val + F₂.val, fun p => by
    have h1 := F₁.property p
    have h2 := F₂.property p
    simp only [NFrac.add_fn, Qnn.add_val]; grind⟩

instance : Add PosFrac := ⟨add⟩

def addNFrac (F : PosFrac) (G : NFrac) : PosFrac :=
  ⟨F.val + G, fun p => by
    have h1 := F.property p
    have h2 := (G.fn p).property
    simp only [NFrac.add_fn, Qnn.add_val]; grind⟩

def addShr (F : PosFrac) (g : ShrFrac) : PosFrac := F.addNFrac g.val

def half (F : PosFrac) : PosFrac :=
  ⟨F.val.half, fun p => by have h := F.property p; simp only [NFrac.half_fn, Qnn.half_val]; grind⟩

def subConst (F : PosFrac) (δ : Qp) (h : ∀ p, δ.val < (F.val.fn p).val) : PosFrac :=
  ⟨⟨fun p => ⟨(F.val.fn p).val - δ.val, by have hp := h p; grind⟩, by
    obtain ⟨S, hS⟩ := F.val.finite_range
    refine ⟨S.map (fun x => Qnn.sub x (Qnn.ofQp δ)), fun p => ?_⟩
    have hsub : (⟨(F.val.fn p).val - δ.val, by have hp := h p; grind⟩ : Qnn) =
        Qnn.sub (F.val.fn p) (Qnn.ofQp δ) := by
      have hlt : δ.val < (F.val.fn p).val := h p
      simp [Qnn.sub, hlt]
    rw [hsub]
    exact List.mem_map_of_mem (hS p)⟩, fun p => by have hp := h p; grind⟩

theorem subConst_add (F : PosFrac) (δ : Qp) (h : ∀ p, δ.val < (F.val.fn p).val) :
    F = F.subConst δ h + const δ := by
  apply Subtype.ext; ext p
  change (F.val.fn p).val = ((F.val.fn p).val - δ.val) + δ.val
  grind

theorem add_right_cancel {A B C : PosFrac} (h : A + C = B + C) : A = B := by
  apply Subtype.ext; ext p
  have hp := congrArg (fun X : PosFrac => (X.val.fn p).val) h
  change (A.val.fn p).val + (C.val.fn p).val = (B.val.fn p).val + (C.val.fn p).val at hp
  grind

theorem exists_lb (F : PosFrac) : ∃ m : Qp, ∀ p, m.val ≤ (F.val.fn p).val := by
  obtain ⟨S, hS⟩ := F.val.finite_range
  let S_pos := S.filter (fun x : Qnn => decide (0 < x.val))
  have hmem0 : F.val.fn [] ∈ S_pos :=
    List.mem_filter.mpr ⟨hS [], decide_eq_true (F.property [])⟩
  have hne : S_pos ≠ [] := List.ne_nil_of_mem hmem0
  suffices h : ∀ (L : List Qnn), L ≠ [] → (∀ x ∈ L, 0 < x.val) →
      ∃ m : Qp, ∀ x ∈ L, m.val ≤ x.val by
    obtain ⟨m, hm⟩ := h S_pos hne (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    exact ⟨m, fun p => hm (F.val.fn p) (List.mem_filter.mpr ⟨hS p, decide_eq_true (F.property p)⟩)⟩
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a tl ih =>
    intro _ hall
    have ha : 0 < a.val := hall a List.mem_cons_self
    cases tl with
    | nil => exact ⟨⟨a.val, ha⟩, fun x hx => by simp at hx; subst hx; exact Rat.le_refl⟩
    | cons b tl' =>
      obtain ⟨m, hm⟩ := ih (List.cons_ne_nil b tl') (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨if a.val ≤ m.val then ⟨a.val, ha⟩ else m, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · split <;> grind
      · have := hm x hxtl; split <;> grind

@[simp] theorem const_val (q : Qp) : (const q).val = NFrac.constQp q := rfl
@[simp] theorem one_val : (1 : PosFrac).val = NFrac.constQp 1 := rfl
@[simp] theorem toShrFrac_val (F : PosFrac) : F.toShrFrac.val = F.val := rfl
@[simp] theorem add_val (F₁ F₂ : PosFrac) : (F₁ + F₂).val = F₁.val + F₂.val := rfl
@[simp] theorem addNFrac_val (F : PosFrac) (G : NFrac) : (F.addNFrac G).val = F.val + G := rfl
@[simp] theorem addShr_val (F : PosFrac) (g : ShrFrac) : (F.addShr g).val = F.val + g.val := rfl
@[simp] theorem half_val (F : PosFrac) : F.half.val = F.val.half := rfl
@[simp] theorem step_val (δ : LLBC.ValStep) (F : PosFrac) : (F.step δ).val = F.val.step δ := rfl
@[simp] theorem atHole_val (vh : LLBC.ValHole) (F : PosFrac) :
    (F.atHole vh).val = F.val.atHole vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [atHole, NFrac.atHole, ih]

@[simp] theorem one_step (δ : LLBC.ValStep) : ((1 : PosFrac).step δ) = 1 := by
  apply Subtype.ext; ext p; rfl
@[simp] theorem one_here : ((1 : PosFrac).here) = 1 := Subtype.ext rfl
@[simp] theorem const_step (q : Qp) (δ : LLBC.ValStep) : (const q).step δ = const q := by
  apply Subtype.ext; ext p; rfl
@[simp] theorem const_here (q : Qp) : (const q).here = q := Subtype.ext rfl
@[simp] theorem const_toShrFrac (q : Qp) : (const q).toShrFrac = ShrFrac.const q := rfl
@[simp] theorem add_here (F₁ F₂ : PosFrac) : (F₁ + F₂).here = F₁.here + F₂.here :=
  Subtype.ext rfl
@[simp] theorem add_step (F₁ F₂ : PosFrac) (δ : LLBC.ValStep) :
    (F₁ + F₂).step δ = F₁.step δ + F₂.step δ := by
  apply Subtype.ext; ext p; rfl
@[simp] theorem add_toShrFrac (F₁ F₂ : PosFrac) :
    (F₁ + F₂).toShrFrac = F₁.toShrFrac + F₂.toShrFrac := rfl
@[simp] theorem half_add_half (F : PosFrac) : F.half + F.half = F :=
  Subtype.ext (NFrac.half_add_half _)
@[simp] theorem half_toShrFrac (F : PosFrac) : F.half.toShrFrac = F.toShrFrac.half := rfl
@[simp] theorem half_const (q : Qp) : (const q).half = const q.half := by
  apply Subtype.ext; ext p; rfl
theorem add_comm (F₁ F₂ : PosFrac) : F₁ + F₂ = F₂ + F₁ := Subtype.ext (NFrac.add_comm _ _)
theorem add_assoc (F₁ F₂ F₃ : PosFrac) : (F₁ + F₂) + F₃ = F₁ + (F₂ + F₃) :=
  Subtype.ext (NFrac.add_assoc _ _ _)
theorem toShrFrac_inj {F₁ F₂ : PosFrac} (h : F₁.toShrFrac = F₂.toShrFrac) : F₁ = F₂ :=
  Subtype.ext (congrArg (fun x : ShrFrac => x.val) h)

end PosFrac

def optToNFrac : Option ShrFrac → NFrac
  | none => 0
  | some f => f.val

noncomputable def nfracToOpt (F : NFrac) : Option ShrFrac :=
  open Classical in if h : ∃ p, 0 < (F.fn p).val then some ⟨F, h⟩ else none

@[simp] theorem optToNFrac_none : optToNFrac none = 0 := rfl
@[simp] theorem optToNFrac_some (f : ShrFrac) : optToNFrac (some f) = f.val := rfl

@[simp] theorem nfracToOpt_zero : nfracToOpt 0 = none := by
  unfold nfracToOpt; split
  · rename_i hex; rcases hex with ⟨_, hp⟩; simp at hp
  · rfl

@[simp] theorem nfracToOpt_optToNFrac (x : Option ShrFrac) : nfracToOpt (optToNFrac x) = x := by
  cases x with
  | none => exact nfracToOpt_zero
  | some f => simp [nfracToOpt, f.property]

@[simp] theorem optToNFrac_nfracToOpt (F : NFrac) : optToNFrac (nfracToOpt F) = F := by
  unfold nfracToOpt
  split
  · rfl
  · rename_i hneg
    ext p; simp only [optToNFrac_none, NFrac.zero_fn, Qnn.zero_val]
    have hp := (F.fn p).property
    have hle : ¬ 0 < (F.fn p).val := fun hlt => hneg ⟨p, hlt⟩
    grind

theorem optToNFrac_inj {x y : Option ShrFrac} (h : optToNFrac x = optToNFrac y) : x = y := by
  have := congrArg nfracToOpt h
  simpa using this

/-- Optional path-indexed fraction addition forming a commutative monoid with `none` as unit. -/
def optQpAdd : Option ShrFrac → Option ShrFrac → Option ShrFrac
  | none, y => y
  | x, none => x
  | some q₁, some q₂ => some (q₁ + q₂)

@[simp] theorem optQpAdd_none_left (y : Option ShrFrac) : optQpAdd none y = y := rfl
@[simp] theorem optQpAdd_none_right (x : Option ShrFrac) : optQpAdd x none = x := by
  cases x <;> rfl

@[simp] theorem optToNFrac_add (x y : Option ShrFrac) :
    optToNFrac (optQpAdd x y) = optToNFrac x + optToNFrac y := by
  cases x <;> cases y <;> simp [optQpAdd]

theorem optQpAdd_comm (x y : Option ShrFrac) : optQpAdd x y = optQpAdd y x := by
  apply optToNFrac_inj; simp [NFrac.add_comm]

theorem optQpAdd_assoc (x y z : Option ShrFrac) :
    optQpAdd (optQpAdd x y) z = optQpAdd x (optQpAdd y z) := by
  apply optToNFrac_inj; simp [NFrac.add_assoc]

theorem qp_add_comm (p q : Qp) : p + q = q + p :=
  Subtype.ext (Rat.add_comm p.val q.val)

theorem qp_add_assoc (p q r : Qp) : (p + q) + r = p + (q + r) :=
  Subtype.ext (Rat.add_assoc p.val q.val r.val)

theorem optQpAdd_half_self (x : Option ShrFrac) :
    optQpAdd (x.map ShrFrac.half) (x.map ShrFrac.half) = x := by
  cases x with
  | none => rfl
  | some q => simp [optQpAdd]

theorem optQpAdd_map_half (x y : Option ShrFrac) :
    (optQpAdd x y).map ShrFrac.half = optQpAdd (x.map ShrFrac.half) (y.map ShrFrac.half) := by
  cases x with
  | none => cases y <;> rfl
  | some q₁ =>
    cases y with
    | none => rfl
    | some q₂ =>
      simp only [optQpAdd, Option.map_some, Option.some.injEq]
      apply Subtype.ext; ext p
      change (q₁.val.fn p + q₂.val.fn p).half.val =
        (q₁.val.fn p).half.val + (q₂.val.fn p).half.val
      simp only [Qnn.half_val, Qnn.add_val]; grind

/-- Optional path-indexed fraction ordering (`none ≤ everything`). -/
def optQpLe : Option ShrFrac → Option ShrFrac → Prop
  | none, _ => True
  | some _, none => False
  | some q₁, some q₂ => NFrac.le q₁.val q₂.val

/-- Optional path-indexed fraction subtraction `x - r`. -/
noncomputable def optQpSub (x r : Option ShrFrac) : Option ShrFrac :=
  nfracToOpt (NFrac.sub (optToNFrac x) (optToNFrac r))

noncomputable def optFracAtHole (vh : LLBC.ValHole) (oq : Option ShrFrac) : Option ShrFrac :=
  nfracToOpt ((optToNFrac oq).atHole vh)

@[simp] theorem optToNFrac_sub (x r : Option ShrFrac) :
    optToNFrac (optQpSub x r) = NFrac.sub (optToNFrac x) (optToNFrac r) :=
  optToNFrac_nfracToOpt _

@[simp] theorem optToNFrac_atHole (vh : LLBC.ValHole) (oq : Option ShrFrac) :
    optToNFrac (optFracAtHole vh oq) = (optToNFrac oq).atHole vh :=
  optToNFrac_nfracToOpt _

@[simp] theorem optFracAtHole_none (vh : LLBC.ValHole) : optFracAtHole vh none = none := by
  simp [optFracAtHole]

@[simp] theorem optQpSub_none_right (x : Option ShrFrac) : optQpSub x none = x := by
  apply optToNFrac_inj; simp

@[simp] theorem optQpSub_none_left (r : Option ShrFrac) : optQpSub none r = none := by
  apply optToNFrac_inj; simp

theorem optQpLe_iff_nfrac (x y : Option ShrFrac) :
    optQpLe x y ↔ NFrac.le (optToNFrac x) (optToNFrac y) := by
  cases x with
  | none =>
    simp only [optQpLe, optToNFrac_none, true_iff]
    intro p; exact ((optToNFrac y).fn p).property
  | some q₁ =>
    cases y with
    | none =>
      simp only [optQpLe, optToNFrac_some, optToNFrac_none, false_iff]
      intro h
      obtain ⟨p, hp⟩ := q₁.property
      have h0 := h p
      simp only [NFrac.zero_fn, Qnn.zero_val] at h0
      grind
    | some q₂ =>
      rfl

@[simp] theorem optQpLe_none (x : Option ShrFrac) : optQpLe none x := trivial

theorem optQpLe_refl (x : Option ShrFrac) : optQpLe x x :=
  (optQpLe_iff_nfrac x x).mpr (NFrac.le_refl _)

theorem optQpLe_trans {x y z : Option ShrFrac} (h₁ : optQpLe x y) (h₂ : optQpLe y z) :
    optQpLe x z :=
  (optQpLe_iff_nfrac x z).mpr
    (NFrac.le_trans ((optQpLe_iff_nfrac x y).mp h₁) ((optQpLe_iff_nfrac y z).mp h₂))

theorem optQpLe_add_left (x y : Option ShrFrac) : optQpLe x (optQpAdd x y) :=
  (optQpLe_iff_nfrac x (optQpAdd x y)).mpr (by
    rw [optToNFrac_add]; exact NFrac.le_add_left _ _)

theorem optQpLe_add_right (x y : Option ShrFrac) : optQpLe y (optQpAdd x y) := by
  rw [optQpAdd_comm]; exact optQpLe_add_left y x

theorem optQpAdd_optQpSub_cancel {x r : Option ShrFrac} (h : optQpLe r x) :
    optQpAdd r (optQpSub x r) = x := by
  apply optToNFrac_inj
  simp only [optToNFrac_add, optToNFrac_sub]
  exact NFrac.add_sub_cancel ((optQpLe_iff_nfrac r x).mp h)

theorem optQpLe_optQpSub {r x y : Option ShrFrac} (h : optQpLe r (optQpAdd x y)) :
    optQpLe (optQpSub r y) x := by
  rw [optQpLe_iff_nfrac, optToNFrac_sub]
  rw [optQpLe_iff_nfrac, optToNFrac_add] at h
  exact NFrac.le_sub h

theorem optQpLe_isSome {x y : Option ShrFrac} (h : optQpLe x y) (hs : x.isSome = Bool.true) :
    y.isSome = Bool.true := by
  cases x with
  | none => simp at hs
  | some _ => cases y <;> simp [optQpLe] at h ⊢

def optFracIsPos : Option ShrFrac → Prop
  | none => False
  | some f => f.IsPos

theorem optFracIsPos_iff {oq : Option ShrFrac} :
    optFracIsPos oq ↔ ∃ F : PosFrac, oq = some F.toShrFrac := by
  cases oq with
  | none => exact ⟨False.elim, fun ⟨_, h⟩ => by cases h⟩
  | some f =>
    refine ⟨fun hf => ⟨⟨f.val, hf⟩, rfl⟩, fun ⟨F, hF⟩ => ?_⟩
    cases hF; exact F.property

theorem optFracIsPos.isSome {oq : Option ShrFrac} (h : optFracIsPos oq) :
    oq.isSome = Bool.true := by
  cases oq with
  | none => cases h
  | some _ => rfl

theorem optFracIsPos_some_toShrFrac (F : PosFrac) : optFracIsPos (some F.toShrFrac) :=
  F.property

theorem optFracIsPos_add_left {x y : Option ShrFrac} (h : optFracIsPos x) :
    optFracIsPos (optQpAdd x y) := by
  cases x with
  | none => cases h
  | some f =>
    cases y with
    | none => exact h
    | some g =>
      intro p
      have hf := h p
      have hg := (g.val.fn p).property
      change 0 < (f.val.fn p).val + (g.val.fn p).val
      grind

theorem optFracIsPos_add_right {x y : Option ShrFrac} (h : optFracIsPos y) :
    optFracIsPos (optQpAdd x y) := by
  rw [optQpAdd_comm]; exact optFracIsPos_add_left h

theorem optFracIsPos_map_half {x : Option ShrFrac} (h : optFracIsPos x) :
    optFracIsPos (x.map ShrFrac.half) := by
  cases x with
  | none => cases h
  | some f =>
    intro p
    have hf := h p
    change 0 < (f.val.fn p).val / 2
    grind

/-- Per-loan fractional shared-borrow permission accounting map. -/
abbrev FracMap := LLBCSharp.Loan → Option ShrFrac

namespace FracMap

def empty : FracMap := fun _ => none
def single (ℓ : LLBCSharp.Loan) (q : ShrFrac) : FracMap := fun ℓ' => if ℓ' == ℓ then some q else none
def add (f g : FracMap) : FracMap := fun ℓ => optQpAdd (f ℓ) (g ℓ)
def half (f : FracMap) : FracMap := fun ℓ => (f ℓ).map ShrFrac.half

@[simp] theorem empty_apply (ℓ : LLBCSharp.Loan) : empty ℓ = none := rfl
@[simp] theorem single_apply (ℓ ℓ' : LLBCSharp.Loan) (q : ShrFrac) :
    single ℓ q ℓ' = if ℓ' == ℓ then some q else none := rfl
@[simp] theorem add_apply (f g : FracMap) (ℓ : LLBCSharp.Loan) :
    add f g ℓ = optQpAdd (f ℓ) (g ℓ) := rfl
@[simp] theorem half_apply (f : FracMap) (ℓ : LLBCSharp.Loan) :
    half f ℓ = (f ℓ).map ShrFrac.half := rfl

@[simp] theorem add_empty (f : FracMap) : add f empty = f := by
  funext ℓ; simp

@[simp] theorem empty_add (f : FracMap) : add empty f = f := by
  funext ℓ; simp

theorem add_comm (f g : FracMap) : add f g = add g f := by
  funext ℓ; exact optQpAdd_comm (f ℓ) (g ℓ)

theorem add_assoc (f g h : FracMap) : add (add f g) h = add f (add g h) := by
  funext ℓ; exact optQpAdd_assoc (f ℓ) (g ℓ) (h ℓ)

@[simp] theorem half_empty : half empty = empty := rfl

theorem half_add_half (f : FracMap) : add (half f) (half f) = f := by
  funext ℓ; exact optQpAdd_half_self (f ℓ)

theorem half_add (f g : FracMap) : half (add f g) = add (half f) (half g) := by
  funext ℓ; exact optQpAdd_map_half (f ℓ) (g ℓ)

theorem half_single (ℓ : LLBCSharp.Loan) (q : ShrFrac) :
    half (single ℓ q) = single ℓ q.half := by
  funext ℓ'; by_cases h : ℓ' = ℓ <;> simp [h]

theorem isSome_add (f g : FracMap) (ℓ : LLBCSharp.Loan) :
    (add f g ℓ).isSome = ((f ℓ).isSome || (g ℓ).isSome) := by
  cases hf : f ℓ <;> cases hg : g ℓ <;> simp [optQpAdd, hf, hg]

theorem isSome_single (ℓ ℓ' : LLBCSharp.Loan) (q : ShrFrac) :
    (single ℓ q ℓ').isSome = (ℓ' == ℓ) := by
  by_cases h : ℓ' = ℓ <;> simp [h]

noncomputable def sub (f g : FracMap) : FracMap := fun ℓ => optQpSub (f ℓ) (g ℓ)

@[simp] theorem sub_apply (f g : FracMap) (ℓ : LLBCSharp.Loan) :
    sub f g ℓ = optQpSub (f ℓ) (g ℓ) := rfl

@[simp] theorem sub_empty (f : FracMap) : sub f empty = f := by
  funext ℓ; simp

theorem add_sub_cancel {f r : FracMap} (h : ∀ ℓ, optQpLe (r ℓ) (f ℓ)) :
    add r (sub f r) = f := by
  funext ℓ; exact optQpAdd_optQpSub_cancel (h ℓ)

theorem le_sub {r x y : FracMap} (h : ∀ ℓ, optQpLe (r ℓ) (add x y ℓ)) :
    ∀ ℓ, optQpLe (sub r y ℓ) (x ℓ) := fun ℓ =>
  optQpLe_optQpSub (h ℓ)

end FracMap
/-- Whether `v : LLBCSharp.Val` contains no `.loanShr` wrapper anywhere. -/
def valHasNoLoanShr : LLBCSharp.Val → Bool
  | .loanShr _ _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => valHasNoLoanShr v
  | .pair v₀ v₁ => valHasNoLoanShr v₀ && valHasNoLoanShr v₁

/-- Whether `v : LLBCSharp.Val` contains a shared or reserved borrow of `ℓ`. -/
def valContainsBorrowShrRes (ℓ : LLBCSharp.Loan) : LLBCSharp.Val → Bool
  | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ' == ℓ
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valContainsBorrowShrRes ℓ v
  | .pair v₀ v₁ => valContainsBorrowShrRes ℓ v₀ || valContainsBorrowShrRes ℓ v₁
  | _ => Bool.false

theorem valContainsLoan_of_containsBorrowShrRes {ℓ : LLBCSharp.Loan} {v : LLBCSharp.Val}
    (h : valContainsBorrowShrRes ℓ v = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [valContainsBorrowShrRes, beq_iff_eq] at h
    subst h; simp [LLBCSharp.Val.containsLoan]
  | left _ _ ih | right _ _ ih =>
    simpa [valContainsBorrowShrRes, LLBCSharp.Val.containsLoan] using ih h
  | borrowMut ℓ' _ ih | loanShr ℓ' _ ih =>
    simp only [valContainsBorrowShrRes] at h
    simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valContainsBorrowShrRes, Bool.or_eq_true] at h
    simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
    rcases h with h₀ | h₁
    · exact Or.inl (ih₀ h₀)
    · exact Or.inr (ih₁ h₁)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [valContainsBorrowShrRes] at h

/-- Navigate inside an `HLLC.Val` along an `LLBCSharp.ValHole`. -/
def hllcValLookup? (hv : HLLC.Val) : LLBCSharp.ValHole → Option HLLC.Val
  | .here => some hv
  | .step vh .fst =>
    match hllcValLookup? hv vh with
    | some (.pair a _) => some a
    | _ => none
  | .step vh .snd =>
    match hllcValLookup? hv vh with
    | some (.pair _ b) => some b
    | _ => none
  | .step vh .left =>
    match hllcValLookup? hv vh with
    | some (.inl a) => some a
    | _ => none
  | .step vh .right =>
    match hllcValLookup? hv vh with
    | some (.inr b) => some b
    | _ => none
  | .step vh .borrowMut | .step vh .loanShr => hllcValLookup? hv vh

/-- Update an `HLLC.Val` at an `LLBCSharp.ValHole`. -/
def hllcValUpdate? (hv : HLLC.Val) : LLBCSharp.ValHole → HLLC.Val → Option HLLC.Val
  | .here, hw => some hw
  | .step vh .fst, hw =>
    match hllcValLookup? hv vh with
    | some (.pair _ b) => hllcValUpdate? hv vh (.pair hw b)
    | _ => none
  | .step vh .snd, hw =>
    match hllcValLookup? hv vh with
    | some (.pair a _) => hllcValUpdate? hv vh (.pair a hw)
    | _ => none
  | .step vh .left, hw =>
    match hllcValLookup? hv vh with
    | some (.inl _) => hllcValUpdate? hv vh (.inl hw)
    | _ => none
  | .step vh .right, hw =>
    match hllcValLookup? hv vh with
    | some (.inr _) => hllcValUpdate? hv vh (.inr hw)
    | _ => none
  | .step vh .borrowMut, hw | .step vh .loanShr, hw => hllcValUpdate? hv vh hw

theorem hllcValUpdate?_self (hv : HLLC.Val) (vh : LLBCSharp.ValHole) {hu : HLLC.Val}
    (hlook : hllcValLookup? hv vh = some hu) :
    hllcValUpdate? hv vh hu = some hv := by
  induction vh generalizing hu with
  | here => simp [hllcValLookup?] at hlook; subst hlook; rfl
  | step vh δ ih =>
    cases δ <;> simp only [hllcValLookup?] at hlook <;> simp only [hllcValUpdate?]
    · split at hlook <;> try contradiction
      cases hlook; exact ih ‹_›
    · split at hlook <;> try contradiction
      cases hlook; exact ih ‹_›
    · split at hlook <;> try contradiction
      cases hlook; exact ih ‹_›
    · split at hlook <;> try contradiction
      cases hlook; exact ih ‹_›
    · exact ih hlook
    · exact ih hlook
section ShrValCellsN

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

def pointsToCellQnn (a : PL.Addr) (q : Qnn) (c : PL.Cell) : IProp GF :=
  if h : 0 < q.val then iprop(a ↦cell{.own ⟨q.val, h⟩} c) else iprop(emp)

def pointsToSizedSliceQnn (a : PL.Addr) (q : Qnn) (k : Nat) : IProp GF :=
  if h : 0 < q.val then iprop(∃ vs, ⌜vs.length = k⌝ ∗ (a ↦slice{.own ⟨q.val, h⟩} vs)) else iprop(emp)

/-- Whether `F : NFrac` assigns positive weight to at least one node visited along `v : LLBC.Val`. -/
def valActive (F : NFrac) : LLBC.Val → Bool
  | .lit _ | .rawPtr _ _ | .bot _ | .borrowShr _ | .borrowRes _
  | .loanMut _ _ | .loanShr _ _ | .ptr _ => decide (0 < (F.here).val)
  | .pair v₀ v₁ => valActive (F.step .fst) v₀ || valActive (F.step .snd) v₁
  | .left v _ => decide (0 < (F.here).val) || valActive (F.step .left) v
  | .right v _ => decide (0 < (F.here).val) || valActive (F.step .right) v
  | .borrowMut _ v => decide (0 < (F.here).val) || valActive (F.step .borrowMut) v
  | .loc _ v => decide (0 < (F.here).val) || valActive (F.step .loc) v

/-- Path-indexed fractional read-only physical cell ownership of `v : LLBC.Val` at `a : PL.Addr`. -/
def shrValCellsN (F : NFrac) (a : PL.Addr) : LLBC.Val → IProp GF
  | .lit l => pointsToCellQnn a F.here (.lit (PL.compileLit l))
  | .rawPtr bi off => pointsToCellQnn a F.here (.ptr ⟨bi, off⟩)
  | .bot τ => pointsToSizedSliceQnn a F.here τ.sizeof
  | .pair v₀ v₁ =>
      iprop(shrValCellsN (F.step .fst) a v₀ ∗ shrValCellsN (F.step .snd) (a.shift v₀.sizeof) v₁)
  | .left v τ₁ =>
      iprop(pointsToCellQnn a F.here .false ∗
        shrValCellsN (F.step .left) (a.shift 1) v ∗
        pointsToSizedSliceQnn (a.shift (1 + v.sizeof)) F.here (τ₁.sizeof - v.sizeof))
  | .right v τ₀ =>
      iprop(pointsToCellQnn a F.here .true ∗
        shrValCellsN (F.step .right) (a.shift 1) v ∗
        pointsToSizedSliceQnn (a.shift (1 + v.sizeof)) F.here (τ₀.sizeof - v.sizeof))
  | .loanMut ℓ _ => if 0 < (F.here).val then iprop(ℓ ↦addr a) else iprop(emp)
  | .loanShr ℓ _ => if 0 < (F.here).val then iprop(ℓ ↦addr a) else iprop(emp)
  | .borrowMut ℓ v =>
      if valActive F (.borrowMut ℓ v) then
        iprop(∃ a', (ℓ ↦addr a') ∗ pointsToCellQnn a F.here (.ptr a') ∗
          shrValCellsN (F.step .borrowMut) a' v)
      else iprop(emp)
  | .borrowShr ℓ =>
      if h : 0 < (F.here).val then iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own ⟨(F.here).val, h⟩} .ptr a'))
      else iprop(emp)
  | .borrowRes ℓ =>
      if h : 0 < (F.here).val then iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own ⟨(F.here).val, h⟩} .ptr a'))
      else iprop(emp)
  | .loc ℓ v =>
      if valActive F (.loc ℓ v) then iprop(False) else iprop(emp)
  | .ptr _ =>
      if 0 < (F.here).val then iprop(False) else iprop(emp)

/-- Detached path-indexed shared-loan token `shrLoanTokFrac ℓ f v`. -/
def shrLoanTokFrac (ℓ : LLBC.Loan) (f : ShrFrac) (v : LLBC.Val) : IProp GF :=
  iprop(∃ a, (ℓ ↦addr a) ∗ shrValCellsN f.val a v)

instance instTimelessPointsToCellQnn (a : PL.Addr) (q : Qnn) (c : PL.Cell) :
    BI.Timeless (PROP := IProp GF) (pointsToCellQnn a q c) := by
  unfold pointsToCellQnn; split <;> infer_instance

instance instTimelessPointsToSizedSliceQnn (a : PL.Addr) (q : Qnn) (k : Nat) :
    BI.Timeless (PROP := IProp GF) (pointsToSizedSliceQnn a q k) := by
  unfold pointsToSizedSliceQnn; split <;> infer_instance

instance instTimelessShrValCellsN :
    (F : NFrac) → (a : PL.Addr) → (v : LLBC.Val) →
      BI.Timeless (PROP := IProp GF) (shrValCellsN F a v)
  | _, _, .lit _ | _, _, .rawPtr _ _ | _, _, .bot _ => by unfold shrValCellsN; infer_instance
  | _, _, .loanMut _ _ | _, _, .loanShr _ _ | _, _, .borrowShr _ | _, _, .borrowRes _
  | _, _, .loc _ _ | _, _, .ptr _ => by unfold shrValCellsN; split <;> infer_instance
  | F, a, .pair v₀ v₁ => by
    dsimp only [shrValCellsN]
    haveI := instTimelessShrValCellsN (F.step .fst) a v₀
    haveI := instTimelessShrValCellsN (F.step .snd) (a.shift v₀.sizeof) v₁
    infer_instance
  | F, a, .left v _ => by
    dsimp only [shrValCellsN]
    haveI := instTimelessShrValCellsN (F.step .left) (a.shift 1) v
    infer_instance
  | F, a, .right v _ => by
    dsimp only [shrValCellsN]
    haveI := instTimelessShrValCellsN (F.step .right) (a.shift 1) v
    infer_instance
  | F, a, .borrowMut ℓ v => by
    dsimp only [shrValCellsN]
    split
    · haveI := fun a' => instTimelessShrValCellsN (F.step .borrowMut) a' v
      infer_instance
    · infer_instance

instance instTimelessShrLoanTokFrac (ℓ : LLBC.Loan) (f : ShrFrac) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (shrLoanTokFrac ℓ f v) := by
  unfold shrLoanTokFrac; infer_instance

@[simp] theorem pointsToCellQnn_zero (a : PL.Addr) (c : PL.Cell) :
    pointsToCellQnn (GF := GF) a 0 c = iprop(emp) := by
  simp [pointsToCellQnn]

@[simp] theorem pointsToSizedSliceQnn_zero (a : PL.Addr) (k : Nat) :
    pointsToSizedSliceQnn (GF := GF) a 0 k = iprop(emp) := by
  simp [pointsToSizedSliceQnn]

@[simp] theorem pointsToCellQnn_ofQp (a : PL.Addr) (q : Qp) (c : PL.Cell) :
    pointsToCellQnn (GF := GF) a (Qnn.ofQp q) c = iprop(a ↦cell{.own q} c) := by
  simp [pointsToCellQnn, q.property]

@[simp] theorem pointsToSizedSliceQnn_ofQp (a : PL.Addr) (q : Qp) (k : Nat) :
    pointsToSizedSliceQnn (GF := GF) a (Qnn.ofQp q) k =
      iprop(∃ vs, ⌜vs.length = k⌝ ∗ (a ↦slice{.own q} vs)) := by
  simp [pointsToSizedSliceQnn, q.property]

theorem pointsToCellQnn_add (a : PL.Addr) (q₁ q₂ : Qnn) (c : PL.Cell) :
    pointsToCellQnn (GF := GF) a (q₁ + q₂) c ⊣⊢
      pointsToCellQnn a q₁ c ∗ pointsToCellQnn a q₂ c := by
  by_cases h₁ : 0 < q₁.val <;> by_cases h₂ : 0 < q₂.val
  · have hsum : 0 < (q₁ + q₂).val := by simp; grind
    have hsplit := (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} c)
      ⟨q₁.val, h₁⟩ ⟨q₂.val, h₂⟩)
    simp only [pointsToCellQnn, h₁, h₂, hsum, ↓reduceDIte]
    have hqp : (⟨(q₁ + q₂).val, hsum⟩ : Qp) = ⟨q₁.val, h₁⟩ + ⟨q₂.val, h₂⟩ := Subtype.ext rfl
    rwa [hqp]
  · have hq₂ : q₂ = 0 := Qnn.eq_zero_of_not_pos h₂
    subst hq₂; rw [Qnn.add_zero, pointsToCellQnn_zero]; exact BI.sep_emp.symm
  · have hq₁ : q₁ = 0 := Qnn.eq_zero_of_not_pos h₁
    subst hq₁; rw [Qnn.zero_add, pointsToCellQnn_zero]; exact BI.emp_sep.symm
  · have hq₁ : q₁ = 0 := Qnn.eq_zero_of_not_pos h₁
    have hq₂ : q₂ = 0 := Qnn.eq_zero_of_not_pos h₂
    subst hq₁; subst hq₂; rw [Qnn.zero_add, pointsToCellQnn_zero]; exact BI.emp_sep.symm

theorem pointsToSizedSliceQnn_add (a : PL.Addr) (q₁ q₂ : Qnn) (k : Nat) :
    pointsToSizedSliceQnn (GF := GF) a (q₁ + q₂) k ⊣⊢
      pointsToSizedSliceQnn a q₁ k ∗ pointsToSizedSliceQnn a q₂ k := by
  by_cases h₁ : 0 < q₁.val <;> by_cases h₂ : 0 < q₂.val
  · have hsum : 0 < (q₁ + q₂).val := by simp; grind
    have hsplit := (LLBC.Iris.fractional_sized_slice (GF := GF) a k).fractional
      ⟨q₁.val, h₁⟩ ⟨q₂.val, h₂⟩
    simp only [pointsToSizedSliceQnn, h₁, h₂, hsum, ↓reduceDIte]
    have hqp : (⟨(q₁ + q₂).val, hsum⟩ : Qp) = ⟨q₁.val, h₁⟩ + ⟨q₂.val, h₂⟩ := Subtype.ext rfl
    rwa [hqp]
  · have hq₂ : q₂ = 0 := Qnn.eq_zero_of_not_pos h₂
    subst hq₂; rw [Qnn.add_zero, pointsToSizedSliceQnn_zero]; exact BI.sep_emp.symm
  · have hq₁ : q₁ = 0 := Qnn.eq_zero_of_not_pos h₁
    subst hq₁; rw [Qnn.zero_add, pointsToSizedSliceQnn_zero]; exact BI.emp_sep.symm
  · have hq₁ : q₁ = 0 := Qnn.eq_zero_of_not_pos h₁
    have hq₂ : q₂ = 0 := Qnn.eq_zero_of_not_pos h₂
    subst hq₁; subst hq₂; rw [Qnn.zero_add, pointsToSizedSliceQnn_zero]; exact BI.emp_sep.symm

@[simp] theorem valActive_zero (v : LLBC.Val) : valActive 0 v = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | ptr _ =>
    simp [valActive]
  | pair v₀ v₁ ih₀ ih₁ => simp [valActive, ih₀, ih₁]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih => simp [valActive, ih]

theorem shrValCellsN_of_valActive_false {F : NFrac} {a : PL.Addr} {v : LLBC.Val}
    (h : valActive F v = Bool.false) :
    shrValCellsN (GF := GF) F a v ⊣⊢ iprop(emp) := by
  induction v generalizing F a with
  | lit _ | rawPtr _ _ | bot _ =>
    simp only [valActive, decide_eq_false_iff_not] at h
    have h0 : F.here = 0 := Qnn.eq_zero_of_not_pos h
    simp [shrValCellsN, h0]
  | loanMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ptr _ =>
    simp only [valActive, decide_eq_false_iff_not] at h
    simp [shrValCellsN, h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valActive, Bool.or_eq_false_iff] at h
    dsimp only [shrValCellsN]
    exact (BI.sep_congr (ih₀ h.1) (ih₁ h.2)).trans BI.sep_emp
  | left v _ ih | right v _ ih =>
    simp only [valActive, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    have h0 : F.here = 0 := Qnn.eq_zero_of_not_pos h.1
    dsimp only [shrValCellsN]; rw [h0]
    simp only [pointsToCellQnn_zero, pointsToSizedSliceQnn_zero]
    exact (BI.sep_congr .rfl (BI.sep_congr (ih h.2) .rfl)).trans
      (BI.emp_sep.trans BI.sep_emp)
  | borrowMut _ _ _ | loc _ _ _ =>
    simp [shrValCellsN, h]

theorem shrValCellsN_zero (a : PL.Addr) (v : LLBC.Val) :
    shrValCellsN (GF := GF) 0 a v ⊣⊢ iprop(emp) :=
  shrValCellsN_of_valActive_false (valActive_zero v)

theorem valActive_add (F₁ F₂ : NFrac) (v : LLBC.Val) :
    valActive (F₁ + F₂) v = (valActive F₁ v || valActive F₂ v) := by
  induction v generalizing F₁ F₂ with
  | lit _ | rawPtr _ _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | ptr _ =>
    simp only [valActive, NFrac.add_here, Qnn.add_val]
    have h1 := F₁.here.property; have h2 := F₂.here.property
    by_cases p1 : 0 < F₁.here.val <;> by_cases p2 : 0 < F₂.here.val <;> simp [p1, p2] <;> grind
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valActive, NFrac.add_step, ih₀, ih₁]
    exact Bool.or_left_comm _ _ _ ▸ (Bool.or_assoc _ _ _).symm ▸ by
      simp [Bool.or_assoc, Bool.or_left_comm]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih =>
    simp only [valActive, NFrac.add_here, NFrac.add_step, Qnn.add_val, ih]
    have h1 := F₁.here.property; have h2 := F₂.here.property
    by_cases p1 : 0 < F₁.here.val <;> by_cases p2 : 0 < F₂.here.val <;>
      cases valActive (F₁.step _) v <;> cases valActive (F₂.step _) v <;> simp [p1, p2] <;> grind

theorem shrValCellsN_add (F₁ F₂ : NFrac) (a : PL.Addr) (v : LLBC.Val) :
    shrValCellsN (GF := GF) (F₁ + F₂) a v ⊣⊢
      shrValCellsN F₁ a v ∗ shrValCellsN F₂ a v := by
  induction v generalizing F₁ F₂ a with
  | lit _ | rawPtr _ _ =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]; exact pointsToCellQnn_add _ _ _ _
  | bot τ =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]; exact pointsToSizedSliceQnn_add _ _ _ _
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [shrValCellsN]; simp only [NFrac.add_step]
    refine ⟨?_, ?_⟩
    · iintro ⟨H₀, H₁⟩
      icases (ih₀ (F₁.step .fst) (F₂.step .fst) a).mp $$ H₀ with ⟨H₀₁, H₀₂⟩
      icases (ih₁ (F₁.step .snd) (F₂.step .snd) (a.shift v₀.sizeof)).mp $$ H₁ with ⟨H₁₁, H₁₂⟩
      isplitl [H₀₁ H₁₁] <;> iframe
    · iintro ⟨⟨H₀₁, H₁₁⟩, ⟨H₀₂, H₁₂⟩⟩
      isplitl [H₀₁ H₀₂]
      · iapply (ih₀ (F₁.step .fst) (F₂.step .fst) a).mpr; iframe H₀₁ H₀₂
      · iapply (ih₁ (F₁.step .snd) (F₂.step .snd) (a.shift v₀.sizeof)).mpr; iframe H₁₁ H₁₂
  | left v τ₁ ih | right v τ₀ ih =>
    dsimp only [shrValCellsN]; simp only [NFrac.add_here, NFrac.add_step]
    refine ⟨?_, ?_⟩
    · iintro ⟨Htag, Hsub, Hpad⟩
      icases (pointsToCellQnn_add a F₁.here F₂.here _).mp $$ Htag with ⟨Ht₁, Ht₂⟩
      icases (ih (F₁.step _) (F₂.step _) (a.shift 1)).mp $$ Hsub with ⟨Hs₁, Hs₂⟩
      icases (pointsToSizedSliceQnn_add (a.shift (1 + v.sizeof)) F₁.here F₂.here _).mp $$ Hpad
        with ⟨Hp₁, Hp₂⟩
      isplitl [Ht₁ Hs₁ Hp₁] <;> iframe
    · iintro ⟨⟨Ht₁, Hs₁, Hp₁⟩, ⟨Ht₂, Hs₂, Hp₂⟩⟩
      isplitl [Ht₁ Ht₂]
      · iapply (pointsToCellQnn_add a F₁.here F₂.here _).mpr; iframe Ht₁ Ht₂
      isplitl [Hs₁ Hs₂]
      · iapply (ih (F₁.step _) (F₂.step _) (a.shift 1)).mpr; iframe Hs₁ Hs₂
      · iapply (pointsToSizedSliceQnn_add (a.shift (1 + v.sizeof)) F₁.here F₂.here _).mpr
        iframe Hp₁ Hp₂
  | loanMut ℓ _ | loanShr ℓ _ =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]
    have hp1 := F₁.here.property; have hp2 := F₂.here.property
    by_cases h₁ : 0 < F₁.here.val <;> by_cases h₂ : 0 < F₂.here.val
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceIte]
      exact ⟨by iintro #H; isplit <;> iexact H, by iintro ⟨#H, _⟩; iexact H⟩
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceIte]; exact BI.sep_emp.symm
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceIte]; exact BI.emp_sep.symm
    · have hnsum : ¬ 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hnsum, ↓reduceIte]; exact BI.emp_sep.symm
  | loc ℓ v _ =>
    dsimp only [shrValCellsN]; rw [valActive_add]
    cases valActive F₁ (.loc ℓ v) <;> cases valActive F₂ (.loc ℓ v) <;> simp
    · exact BI.emp_sep.symm
    · exact BI.emp_sep.symm
    · exact BI.sep_emp.symm
    · exact ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩
  | ptr _ =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]
    have hp1 := F₁.here.property; have hp2 := F₂.here.property
    by_cases h₁ : 0 < F₁.here.val <;> by_cases h₂ : 0 < F₂.here.val
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceIte]
      exact ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceIte]; exact BI.sep_emp.symm
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceIte]; exact BI.emp_sep.symm
    · have hnsum : ¬ 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hnsum, ↓reduceIte]; exact BI.emp_sep.symm
  | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]
    have hp1 := F₁.here.property; have hp2 := F₂.here.property
    by_cases h₁ : 0 < F₁.here.val <;> by_cases h₂ : 0 < F₂.here.val
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceDIte]
      have hqp : (⟨(F₁.here + F₂.here).val, hsum⟩ : Qp) = ⟨F₁.here.val, h₁⟩ + ⟨F₂.here.val, h₂⟩ :=
        Subtype.ext rfl
      rw [hqp]
      refine ⟨?_, ?_⟩
      · iintro ⟨%a', #Htok, Hc⟩
        icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a')
          ⟨F₁.here.val, h₁⟩ ⟨F₂.here.val, h₂⟩).mp $$ Hc with ⟨H₁, H₂⟩
        isplitl [H₁] <;> (iexists a'; iframe Htok; iframe)
      · iintro ⟨⟨%a₁, #Htok₁, H₁⟩, ⟨%a₂, #Htok₂, H₂⟩⟩
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
        subst heq
        iexists a₁; iframe Htok₁
        iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a₁)
          ⟨F₁.here.val, h₁⟩ ⟨F₂.here.val, h₂⟩).mpr
        iframe H₁ H₂
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceDIte]
      have hqp : (⟨(F₁.here + F₂.here).val, hsum⟩ : Qp) = ⟨F₁.here.val, h₁⟩ :=
        Subtype.ext (by simp; grind)
      rw [hqp]; exact BI.sep_emp.symm
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceDIte]
      have hqp : (⟨(F₁.here + F₂.here).val, hsum⟩ : Qp) = ⟨F₂.here.val, h₂⟩ :=
        Subtype.ext (by simp; grind)
      rw [hqp]; exact BI.emp_sep.symm
    · have hnsum : ¬ 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hnsum, ↓reduceDIte]; exact BI.emp_sep.symm
  | borrowMut ℓ v ih =>
    dsimp only [shrValCellsN]
    rw [valActive_add, NFrac.add_here, NFrac.add_step]
    by_cases ha₁ : valActive F₁ (.borrowMut ℓ v) = Bool.true <;>
      by_cases ha₂ : valActive F₂ (.borrowMut ℓ v) = Bool.true
    · simp only [ha₁, ha₂, Bool.true_or, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · iintro ⟨%a', #Htok, Hptr, Hv⟩
        icases (pointsToCellQnn_add a F₁.here F₂.here (.ptr a')).mp $$ Hptr with ⟨Hp₁, Hp₂⟩
        icases (ih (F₁.step .borrowMut) (F₂.step .borrowMut) a').mp $$ Hv with ⟨Hv₁, Hv₂⟩
        isplitl [Hp₁ Hv₁] <;> (iexists a'; iframe Htok; iframe)
      · iintro ⟨⟨%a₁, #Htok₁, Hp₁, Hv₁⟩, ⟨%a₂, #Htok₂, Hp₂, Hv₂⟩⟩
        icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
        subst heq
        iexists a₁; iframe Htok₁
        isplitl [Hp₁ Hp₂]
        · iapply (pointsToCellQnn_add a F₁.here F₂.here (.ptr a₁)).mpr; iframe Hp₁ Hp₂
        · iapply (ih (F₁.step .borrowMut) (F₂.step .borrowMut) a₁).mpr; iframe Hv₁ Hv₂
    · have hf₂ : valActive F₂ (.borrowMut ℓ v) = Bool.false := Bool.eq_false_iff.mpr ha₂
      simp only [valActive, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf₂
      have h0 : F₂.here = 0 := Qnn.eq_zero_of_not_pos hf₂.1
      have ha₂' : valActive F₂ (.borrowMut ℓ v) = Bool.false := Bool.eq_false_iff.mpr ha₂
      simp only [ha₁, ha₂', Bool.true_or, Bool.false_eq_true, ↓reduceIte, h0, Qnn.add_zero]
      refine BIBase.BiEntails.trans ⟨?_, ?_⟩ BI.sep_emp.symm
      · iintro ⟨%a', #Htok, Hptr, Hv⟩
        icases (ih (F₁.step .borrowMut) (F₂.step .borrowMut) a').mp $$ Hv with ⟨Hv₁, _⟩
        iexists a'; iframe Htok Hptr Hv₁
      · iintro ⟨%a', #Htok, Hptr, Hv₁⟩
        iexists a'; iframe Htok Hptr
        iapply (ih (F₁.step .borrowMut) (F₂.step .borrowMut) a').mpr; iframe Hv₁
        iapply (shrValCellsN_of_valActive_false hf₂.2).mpr; ipureintro; trivial
    · have hf₁ : valActive F₁ (.borrowMut ℓ v) = Bool.false := Bool.eq_false_iff.mpr ha₁
      simp only [valActive, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf₁
      have h0 : F₁.here = 0 := Qnn.eq_zero_of_not_pos hf₁.1
      have ha₁' : valActive F₁ (.borrowMut ℓ v) = Bool.false := Bool.eq_false_iff.mpr ha₁
      simp only [ha₁', ha₂, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h0, Qnn.zero_add]
      refine BIBase.BiEntails.trans ⟨?_, ?_⟩ BI.emp_sep.symm
      · iintro ⟨%a', #Htok, Hptr, Hv⟩
        icases (ih (F₁.step .borrowMut) (F₂.step .borrowMut) a').mp $$ Hv with ⟨_, Hv₂⟩
        iexists a'; iframe Htok Hptr Hv₂
      · iintro ⟨%a', #Htok, Hptr, Hv₂⟩
        iexists a'; iframe Htok Hptr
        iapply (ih (F₁.step .borrowMut) (F₂.step .borrowMut) a').mpr; iframe Hv₂
        iapply (shrValCellsN_of_valActive_false hf₁.2).mpr; ipureintro; trivial
    · have ha₁' : valActive F₁ (.borrowMut ℓ v) = Bool.false := Bool.eq_false_iff.mpr ha₁
      have ha₂' : valActive F₂ (.borrowMut ℓ v) = Bool.false := Bool.eq_false_iff.mpr ha₂
      simp only [ha₁', ha₂', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact BI.emp_sep.symm

theorem shrLoanTokFrac_split {ℓ : LLBC.Loan} {f₁ f₂ : ShrFrac} {v : LLBC.Val} :
    shrLoanTokFrac (GF := GF) ℓ (f₁ + f₂) v ⊣⊢
      shrLoanTokFrac ℓ f₁ v ∗ shrLoanTokFrac ℓ f₂ v := by
  unfold shrLoanTokFrac; rw [ShrFrac.add_val]
  refine ⟨?_, ?_⟩
  · iintro ⟨%a, #Htok, Hv⟩
    icases (shrValCellsN_add f₁.val f₂.val a v).mp $$ Hv with ⟨H₁, H₂⟩
    isplitl [H₁] <;> (iexists a; iframe Htok; iframe)
  · iintro ⟨⟨%a₁, #Htok₁, H₁⟩, ⟨%a₂, #Htok₂, H₂⟩⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
    subst heq
    iexists a₁; iframe Htok₁
    iapply (shrValCellsN_add f₁.val f₂.val a₁ v).mpr; iframe H₁ H₂

theorem shrLoanTokFrac_half {ℓ : LLBC.Loan} {f : ShrFrac} {v : LLBC.Val} :
    shrLoanTokFrac (GF := GF) ℓ f v ⊣⊢
      shrLoanTokFrac ℓ f.half v ∗ shrLoanTokFrac ℓ f.half v := by
  have h := shrLoanTokFrac_split (GF := GF) (ℓ := ℓ) (f₁ := f.half) (f₂ := f.half) (v := v)
  rwa [ShrFrac.half_add_half] at h

theorem shrLoanTokFrac_addr_equiv {ℓ : LLBC.Loan} {f : ShrFrac} {a : PL.Addr} {v : LLBC.Val} :
    (ℓ ↦addr a) ∗ shrLoanTokFrac (GF := GF) ℓ f v ⊣⊢ (ℓ ↦addr a) ∗ shrValCellsN f.val a v := by
  unfold shrLoanTokFrac
  refine ⟨?_, ?_⟩
  · iintro ⟨#Htok, %a', #Htok', Hv⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok Htok' with %heq
    subst heq; iframe Htok Hv
  · iintro ⟨#Htok, Hv⟩
    isplit; · iexact Htok
    iexists a; iframe Htok Hv

theorem shrValCellsN_constQp (q : Qp) (a : PL.Addr) (v : LLBC.Val) :
    shrValCellsN (GF := GF) (NFrac.constQp q) a v ⊣⊢ LLBC.Iris.shrValCells q a v := by
  induction v generalizing a with
  | lit _ | rawPtr _ _ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    rw [NFrac.constQp_here, pointsToCellQnn_ofQp]; exact .rfl
  | bot τ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    rw [NFrac.constQp_here, pointsToSizedSliceQnn_ofQp]; exact .rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    simp only [NFrac.constQp_step]
    exact BI.sep_congr (ih₀ a) (ih₁ (a.shift v₀.sizeof))
  | left v τ₁ ih | right v τ₀ ih =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    simp only [NFrac.constQp_here, NFrac.constQp_step,
      pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp]
    exact BI.sep_congr .rfl (BI.sep_congr (ih (a.shift 1)) .rfl)
  | loanMut ℓ _ | loanShr ℓ _ | ptr _ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    simp [NFrac.constQp_here, q.property]
  | loc ℓ v _ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    have hact : valActive (NFrac.constQp q) (.loc ℓ v) = Bool.true := by
      simp [valActive, NFrac.constQp_here, q.property]
    simp [hact]
  | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    simp [NFrac.constQp_here, q.property]
  | borrowMut ℓ v ih =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    have hact : valActive (NFrac.constQp q) (.borrowMut ℓ v) = Bool.true := by
      simp [valActive, NFrac.constQp_here, q.property]
    simp only [hact, ↓reduceIte, NFrac.constQp_here, NFrac.constQp_step, pointsToCellQnn_ofQp]
    refine ⟨?_, ?_⟩
    · iintro ⟨%a', #Htok, Hptr, Hv⟩
      iexists a'; iframe Htok Hptr; iapply (ih a').mp $$ Hv
    · iintro ⟨%a', #Htok, Hptr, Hv⟩
      iexists a'; iframe Htok Hptr; iapply (ih a').mpr $$ Hv

theorem shrLoanTokFrac_const_equiv (ℓ : LLBC.Loan) (q : Qp) (v : LLBC.Val) :
    shrLoanTokFrac (GF := GF) ℓ (ShrFrac.const q) v ⊣⊢ (ℓ ↦shr{q} v) := by
  unfold shrLoanTokFrac LLBC.Iris.shrLoanTok; rw [ShrFrac.const_val]
  refine ⟨?_, ?_⟩
  · iintro ⟨%a, #Htok, Hv⟩; iexists a; iframe Htok; iapply (shrValCellsN_constQp q a v).mp $$ Hv
  · iintro ⟨%a, #Htok, Hv⟩; iexists a; iframe Htok; iapply (shrValCellsN_constQp q a v).mpr $$ Hv

theorem shrLoanTokFrac_extract_uniform (ℓ : LLBC.Loan) (F : PosFrac) (v : LLBC.Val) :
    shrLoanTokFrac (GF := GF) ℓ F.toShrFrac v ⊢
      ∃ q : Qp, (ℓ ↦shr{q} v) ∗ ((ℓ ↦shr{q} v) -∗ shrLoanTokFrac ℓ F.toShrFrac v) := by
  obtain ⟨m, hm⟩ := F.exists_lb
  let q : Qp := m.half
  have hlt : ∀ p, q.val < (F.val.fn p).val := fun p => by
    have hmp := hm p
    have hpos := m.property
    change m.val / 2 < (F.val.fn p).val
    grind
  let F_rem := F.subConst q hlt
  have hsum : F.toShrFrac = F_rem.toShrFrac + ShrFrac.const q := by
    rw [← PosFrac.const_toShrFrac, ← PosFrac.add_toShrFrac]
    exact congrArg PosFrac.toShrFrac (F.subConst_add q hlt)
  iintro Htok
  rw [hsum]
  icases shrLoanTokFrac_split.mp $$ Htok with ⟨Hrem, Hq⟩
  icases shrLoanTokFrac_const_equiv ℓ q v |>.mp $$ Hq with Hq'
  iexists q
  iframe Hq'
  iintro Hq''
  iapply shrLoanTokFrac_split.mpr
  iframe Hrem
  iapply (shrLoanTokFrac_const_equiv ℓ q v).mpr; iexact Hq''

private theorem shrValCellsN_lookup_self_acc_active {F : NFrac} {a_root : PL.Addr}
    {v_root u : LLBC.Val} (vh : LLBC.ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl)
    (hact : valActive (F.atHole vh) u = Bool.true) :
    shrValCellsN (GF := GF) F a_root v_root ⊢
      ∃ a_sub, LLBC.Iris.HasShrHoleAddr a_root v_root vh a_sub ∗
        shrValCellsN (F.atHole vh) a_sub u ∗
        (shrValCellsN (F.atHole vh) a_sub u -∗ shrValCellsN F a_root v_root) := by
  induction vh generalizing u with
  | here =>
    simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook
    dsimp only [NFrac.atHole]
    iintro Hroot; iexists a_root
    isplit; · iapply LLBC.Iris.HasShrHoleAddr.here
    isplitl [Hroot]; · iexact Hroot
    iintro Hu; iexact Hu
  | step vh δ ih =>
    dsimp only [NFrac.atHole]
    cases δ with
    | fst =>
      simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, Bool.false_or] at hnotShr
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have hact' : valActive (F.atHole vh) (.pair u v₁) = Bool.true := by
        simp [valActive, NFrac.atHole] at hact ⊢; exact Or.inl hact
      have h_ih := ih hmatch hnotShr hact'
      dsimp only [shrValCellsN] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Hu, Hv₁⟩, Hclose⟩
      iexists a₀
      isplit; · iapply LLBC.Iris.HasShrHoleAddr.step_fst $$ Hha₀
      isplitl [Hu]; · iexact Hu
      iintro Hu; iapply Hclose; iframe Hu Hv₁
    | snd =>
      simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, Bool.false_or] at hnotShr
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have hact' : valActive (F.atHole vh) (.pair v₀ u) = Bool.true := by
        simp [valActive, NFrac.atHole] at hact ⊢; exact Or.inr hact
      have h_ih := ih hmatch hnotShr hact'
      dsimp only [shrValCellsN] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Hv₀, Hu⟩, Hclose⟩
      iexists (a₀.shift v₀.sizeof)
      isplit; · iapply (LLBC.Iris.HasShrHoleAddr.step_snd hmatch) $$ Hha₀
      isplitl [Hu]; · iexact Hu
      iintro Hu; iapply Hclose; iframe Hv₀ Hu
    | left =>
      simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, Bool.false_or] at hnotShr
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      have hact' : valActive (F.atHole vh) (.left u τ₁) = Bool.true := by
        simp [valActive, NFrac.atHole] at hact ⊢; exact Or.inr hact
      have h_ih := ih hmatch hnotShr hact'
      dsimp only [shrValCellsN] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Htag, Hu, Hpad⟩, Hclose⟩
      iexists (a₀.shift 1)
      isplit; · iapply LLBC.Iris.HasShrHoleAddr.step_left $$ Hha₀
      isplitl [Hu]; · iexact Hu
      iintro Hu; iapply Hclose; iframe Htag Hu Hpad
    | right =>
      simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, Bool.false_or] at hnotShr
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      have hact' : valActive (F.atHole vh) (.right u τ₀) = Bool.true := by
        simp [valActive, NFrac.atHole] at hact ⊢; exact Or.inr hact
      have h_ih := ih hmatch hnotShr hact'
      dsimp only [shrValCellsN] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Htag, Hu, Hpad⟩, Hclose⟩
      iexists (a₀.shift 1)
      isplit; · iapply LLBC.Iris.HasShrHoleAddr.step_right $$ Hha₀
      isplitl [Hu]; · iexact Hu
      iintro Hu; iapply Hclose; iframe Htag Hu Hpad
    | borrowMut =>
      simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, Bool.false_or] at hnotShr
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have hact' : valActive (F.atHole vh) (.borrowMut ℓ u) = Bool.true := by
        simp [valActive, NFrac.atHole] at hact ⊢; exact Or.inr hact
      have h_ih := ih hmatch hnotShr hact'
      dsimp only [shrValCellsN] at h_ih
      simp only [hact', ↓reduceIte] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #_, ⟨%a', #Htok, Hptr, Hu⟩, Hclose⟩
      iexists a'
      isplit; · iapply (LLBC.Iris.HasShrHoleAddr.step_borrowMut hmatch) $$ Htok
      isplitl [Hu]; · iexact Hu
      iintro Hu; iapply Hclose; iexists a'; iframe Htok Hptr Hu
    | loanShr =>
      simp [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared] at hnotShr
    | loc =>
      simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared, Bool.false_or] at hnotShr
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have hact' : valActive (F.atHole vh) (.loc ℓ u) = Bool.true := by
        simp [valActive, NFrac.atHole] at hact ⊢; exact Or.inr hact
      have h_ih := ih hmatch hnotShr hact'
      dsimp only [shrValCellsN] at h_ih
      simp only [hact', ↓reduceIte] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%_, #_, Hfalse, _⟩
      iexfalso; iexact Hfalse

theorem shrValCellsN_lookup_self_acc_at {F : NFrac} {a_root a_sub : PL.Addr}
    {v_root u : LLBC.Val} (vh : LLBC.ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBC.Iris.HasShrHoleAddr a_root v_root vh a_sub -∗
      shrValCellsN F a_root v_root -∗
      shrValCellsN (F.atHole vh) a_sub u ∗
        (shrValCellsN (F.atHole vh) a_sub u -∗ shrValCellsN F a_root v_root) := by
  by_cases hact : valActive (F.atHole vh) u = Bool.true
  · iintro #Hha Hroot
    icases shrValCellsN_lookup_self_acc_active vh hlook hnotShr hact $$ Hroot with
      ⟨%a', #Hha', Hu, Hclose⟩
    icases LLBC.Iris.hasShrHoleAddr_agree $$ Hha Hha' with %heq
    subst heq; iframe Hu Hclose
  · have hfalse : valActive (F.atHole vh) u = Bool.false := Bool.eq_false_iff.mpr hact
    iintro #_ Hroot
    isplitl []
    · iapply (shrValCellsN_of_valActive_false hfalse).mpr; ipureintro; trivial
    · iintro _; iexact Hroot

theorem shrValCellsN_embedStep_fst (G : NFrac) (a : PL.Addr) (v₀ v₁ : LLBC.Val) :
    shrValCellsN (GF := GF) (NFrac.embedStep .fst G) a (.pair v₀ v₁) ⊣⊢
      shrValCellsN G a v₀ := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_step_self, NFrac.embedStep_step_ne (by decide)]
  exact (BI.sep_congr .rfl (shrValCellsN_zero _ _)).trans BI.sep_emp

theorem shrValCellsN_embedStep_snd (G : NFrac) (a : PL.Addr) (v₀ v₁ : LLBC.Val) :
    shrValCellsN (GF := GF) (NFrac.embedStep .snd G) a (.pair v₀ v₁) ⊣⊢
      shrValCellsN G (a.shift v₀.sizeof) v₁ := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_step_ne (by decide), NFrac.embedStep_step_self]
  exact (BI.sep_congr (shrValCellsN_zero _ _) .rfl).trans BI.emp_sep

theorem shrValCellsN_embedStep_left (G : NFrac) (a : PL.Addr) (v : LLBC.Val) (τ₁ : LLBC.Ty) :
    shrValCellsN (GF := GF) (NFrac.embedStep .left G) a (.left v τ₁) ⊣⊢
      shrValCellsN G (a.shift 1) v := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_here, NFrac.embedStep_step_self]
  simp only [pointsToCellQnn_zero, pointsToSizedSliceQnn_zero]
  exact BI.emp_sep.trans BI.sep_emp

theorem shrValCellsN_embedStep_right (G : NFrac) (a : PL.Addr) (v : LLBC.Val) (τ₀ : LLBC.Ty) :
    shrValCellsN (GF := GF) (NFrac.embedStep .right G) a (.right v τ₀) ⊣⊢
      shrValCellsN G (a.shift 1) v := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_here, NFrac.embedStep_step_self]
  simp only [pointsToCellQnn_zero, pointsToSizedSliceQnn_zero]
  exact BI.emp_sep.trans BI.sep_emp

theorem shrValCellsN_embedStep_borrowMut (G : NFrac) (a a_sub : PL.Addr)
    (ℓ : LLBC.Loan) (v : LLBC.Val) :
    (ℓ ↦addr a_sub) ⊢@{IProp GF}
      (shrValCellsN (NFrac.embedStep .borrowMut G) a (.borrowMut ℓ v) ∗-∗
        shrValCellsN G a_sub v) := by
  have hact : valActive (NFrac.embedStep .borrowMut G) (.borrowMut ℓ v) = valActive G v := by
    simp [valActive]
  dsimp only [shrValCellsN]
  rw [hact]
  by_cases hv : valActive G v = Bool.true
  · simp only [hv, ↓reduceIte, NFrac.embedStep_here, NFrac.embedStep_step_self, pointsToCellQnn_zero]
    iintro #Hsub
    isplit
    · iintro ⟨%a', #Htok, _, Hv⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok Hsub with %heq
      subst heq; iexact Hv
    · iintro Hv
      iexists a_sub; iframe Hsub Hv
  · have hfalse : valActive G v = Bool.false := Bool.eq_false_iff.mpr hv
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    iintro _
    isplit
    · iintro _; iapply (shrValCellsN_of_valActive_false hfalse).mpr; ipureintro; trivial
    · iintro _; ipureintro; trivial

private theorem shrValCellsN_embedHole_elim {a_root : PL.Addr}
    {v_root u₀ : LLBC.Val} (vh : LLBC.ValHole) (G : NFrac) (P : IProp GF)
    (hlook : v_root.lookup vh = some u₀)
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hP : ∀ a₀ : PL.Addr, shrValCellsN (GF := GF) G a₀ u₀ ⊢ P) :
    shrValCellsN (GF := GF) (NFrac.embedHole vh G) a_root v_root ⊢ P := by
  induction vh generalizing G u₀ with
  | here =>
    simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook
    exact hP a_root
  | step vh δ ih =>
    dsimp only [NFrac.embedHole]
    simp only [LLBC.ValHole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    cases δ with
    | fst =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      exact ih (NFrac.embedStep .fst G) hmatch hnotShr.2 fun a₀ =>
        (shrValCellsN_embedStep_fst G a₀ _ _).mp.trans (hP a₀)
    | snd =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      exact ih (NFrac.embedStep .snd G) hmatch hnotShr.2 fun a₀ =>
        (shrValCellsN_embedStep_snd G a₀ v₀ u₀).mp.trans (hP (a₀.shift v₀.sizeof))
    | left =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      exact ih (NFrac.embedStep .left G) hmatch hnotShr.2 fun a₀ =>
        (shrValCellsN_embedStep_left G a₀ _ _).mp.trans (hP (a₀.shift 1))
    | right =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      exact ih (NFrac.embedStep .right G) hmatch hnotShr.2 fun a₀ =>
        (shrValCellsN_embedStep_right G a₀ _ _).mp.trans (hP (a₀.shift 1))
    | borrowMut =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      refine ih (NFrac.embedStep .borrowMut G) hmatch hnotShr.2 fun a₀ => ?_
      dsimp only [shrValCellsN]
      have hact : valActive (NFrac.embedStep .borrowMut G) (.borrowMut ℓ u₀) = valActive G u₀ := by
        simp [valActive]
      rw [hact]
      by_cases hv : valActive G u₀ = Bool.true
      · simp only [hv, ↓reduceIte, NFrac.embedStep_step_self]
        iintro ⟨%a', _, _, Hu⟩; iapply (hP a') $$ Hu
      · have hfalse : valActive G u₀ = Bool.false := Bool.eq_false_iff.mpr hv
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        iintro _; iapply (hP a₀); iapply (shrValCellsN_of_valActive_false hfalse).mpr; ipureintro; trivial
    | loanShr => simp [LLBC.ValStep.isShared] at hnotShr
    | loc =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      refine ih (NFrac.embedStep .loc G) hmatch hnotShr.2 fun a₀ => ?_
      dsimp only [shrValCellsN]
      have hact : valActive (NFrac.embedStep .loc G) (.loc ℓ u₀) = valActive G u₀ := by
        simp [valActive]
      rw [hact]
      by_cases hv : valActive G u₀ = Bool.true
      · simp only [hv, ↓reduceIte]; iintro H; iexfalso; iexact H
      · have hfalse : valActive G u₀ = Bool.false := Bool.eq_false_iff.mpr hv
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        iintro _; iapply (hP a₀); iapply (shrValCellsN_of_valActive_false hfalse).mpr; ipureintro; trivial

theorem shrValCellsN_embedHole_mp {a_root a_sub : PL.Addr}
    {v_root u : LLBC.Val} (vh : LLBC.ValHole) (G : NFrac)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBC.Iris.HasShrHoleAddr (GF := GF) a_root v_root vh a_sub ⊢
      (shrValCellsN (NFrac.embedHole vh G) a_root v_root -∗ shrValCellsN G a_sub u) := by
  induction vh generalizing G u a_sub with
  | here =>
    simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook
    dsimp only [LLBC.Iris.HasShrHoleAddr, NFrac.embedHole]
    iintro %heq H; subst heq; iexact H
  | step vh δ ih =>
    dsimp only [NFrac.embedHole]
    simp only [LLBC.ValHole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    cases δ with
    | fst =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      dsimp only [LLBC.Iris.HasShrHoleAddr]
      iintro #Hha Hroot
      icases ih (NFrac.embedStep .fst G) hmatch hnotShr.2 $$ Hha Hroot with Hp
      iapply (shrValCellsN_embedStep_fst G a_sub u v₁).mp $$ Hp
    | snd =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      dsimp only [LLBC.Iris.HasShrHoleAddr]; rw [hmatch]
      iintro ⟨%a₀, #Hha, %heq⟩ Hroot; subst heq
      icases ih (NFrac.embedStep .snd G) hmatch hnotShr.2 $$ Hha Hroot with Hp
      iapply (shrValCellsN_embedStep_snd G a₀ v₀ u).mp $$ Hp
    | left =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      dsimp only [LLBC.Iris.HasShrHoleAddr]
      iintro ⟨%a₀, #Hha, %heq⟩ Hroot; subst heq
      icases ih (NFrac.embedStep .left G) hmatch hnotShr.2 $$ Hha Hroot with Hp
      iapply (shrValCellsN_embedStep_left G a₀ u τ₁).mp $$ Hp
    | right =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      dsimp only [LLBC.Iris.HasShrHoleAddr]
      iintro ⟨%a₀, #Hha, %heq⟩ Hroot; subst heq
      icases ih (NFrac.embedStep .right G) hmatch hnotShr.2 $$ Hha Hroot with Hp
      iapply (shrValCellsN_embedStep_right G a₀ u τ₀).mp $$ Hp
    | borrowMut =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      dsimp only [LLBC.Iris.HasShrHoleAddr]; rw [hmatch]
      iintro #Htok Hroot
      have hlem : shrValCellsN (GF := GF) (NFrac.embedHole vh (NFrac.embedStep .borrowMut G)) a_root v_root ⊢
          iprop((ℓ ↦addr a_sub) -∗ shrValCellsN G a_sub u) := by
        refine shrValCellsN_embedHole_elim vh (NFrac.embedStep .borrowMut G)
          iprop((ℓ ↦addr a_sub) -∗ shrValCellsN G a_sub u) hmatch hnotShr.2 ?_
        intro a₀; iintro Hu #Hsub
        icases shrValCellsN_embedStep_borrowMut G a₀ a_sub ℓ u $$ Hsub with ⟨Hmp, _⟩
        iapply Hmp $$ Hu
      iapply hlem $$ Hroot Htok
    | loanShr => simp [LLBC.ValStep.isShared] at hnotShr
    | loc =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      iintro _ Hroot
      iapply (shrValCellsN_embedHole_elim vh (NFrac.embedStep .loc G) (shrValCellsN G a_sub u)
        hmatch hnotShr.2 ?_) $$ Hroot
      intro a₀
      dsimp only [shrValCellsN]
      have hact : valActive (NFrac.embedStep .loc G) (.loc ℓ u) = valActive G u := by simp [valActive]
      rw [hact]
      by_cases hv : valActive G u = Bool.true
      · simp only [hv, ↓reduceIte]; iintro H; iexfalso; iexact H
      · have hfalse : valActive G u = Bool.false := Bool.eq_false_iff.mpr hv
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        iintro _; iapply (shrValCellsN_of_valActive_false hfalse).mpr; ipureintro; trivial

/-- Strengthened `HasShrHoleAddr` retaining outer `.borrowMut` address tokens. -/
def HasShrHoleAddrs (a_root : PL.Addr) (v_root : LLBC.Val) : LLBC.ValHole → PL.Addr → IProp GF
  | .here, a => iprop(⌜a = a_root⌝)
  | .step vh .fst, a => HasShrHoleAddrs a_root v_root vh a
  | .step vh .snd, a =>
    match v_root.lookup vh with
    | some (.pair v₀ _) => iprop(∃ a₀, HasShrHoleAddrs a_root v_root vh a₀ ∗ ⌜a = a₀.shift v₀.sizeof⌝)
    | _ => iprop(False)
  | .step vh .left, a | .step vh .right, a =>
    iprop(∃ a₀, HasShrHoleAddrs a_root v_root vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .borrowMut, a =>
    match v_root.lookup vh with
    | some (.borrowMut ℓ _) => iprop(∃ a₀, HasShrHoleAddrs a_root v_root vh a₀ ∗ (ℓ ↦addr a))
    | _ => iprop(False)
  | .step vh .loanShr, a | .step vh .loc, a => HasShrHoleAddrs a_root v_root vh a

instance instPersistentHasShrHoleAddrs (a_root : PL.Addr) (v_root : LLBC.Val) :
    (vh : LLBC.ValHole) → (a : PL.Addr) →
      BI.Persistent (PROP := IProp GF) (HasShrHoleAddrs a_root v_root vh a)
  | .here, _ => by unfold HasShrHoleAddrs; infer_instance
  | .step vh .fst, a | .step vh .loanShr, a | .step vh .loc, a =>
    instPersistentHasShrHoleAddrs a_root v_root vh a
  | .step vh .snd, _ => by
    dsimp only [HasShrHoleAddrs]
    haveI := fun a₀ => instPersistentHasShrHoleAddrs a_root v_root vh a₀
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasShrHoleAddrs]
    haveI := fun a₀ => instPersistentHasShrHoleAddrs a_root v_root vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasShrHoleAddrs]
    haveI := fun a₀ => instPersistentHasShrHoleAddrs a_root v_root vh a₀
    split <;> infer_instance

private theorem llbc_val_lookup_isLLBC {v u : LLBC.Val} {vh : LLBC.ValHole}
    (hllbc : v.isLLBC = Bool.true) (hlook : v.lookup vh = some u) :
    u.isLLBC = Bool.true := by
  induction vh generalizing u with
  | here => simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hllbc
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      have hsub := ih hmatch
      simp [LLBC.Val.isLLBC] at hsub
      try exact hsub.1
      try exact hsub.2
      try exact hsub

theorem shrValCellsN_embedHole {a_root a_sub : PL.Addr}
    {v_root u : LLBC.Val} (vh : LLBC.ValHole) (G : NFrac)
    (hlook : v_root.lookup vh = some u)
    (hisLLBC : v_root.isLLBC = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasShrHoleAddrs (GF := GF) a_root v_root vh a_sub ⊢
      (shrValCellsN (NFrac.embedHole vh G) a_root v_root ∗-∗ shrValCellsN G a_sub u) := by
  induction vh generalizing G u a_sub with
  | here =>
    simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook
    dsimp only [HasShrHoleAddrs, NFrac.embedHole]
    iintro %heq; subst heq; iapply BI.equiv_wandIff; exact .rfl
  | step vh δ ih =>
    dsimp only [NFrac.embedHole]
    simp only [LLBC.ValHole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    cases δ with
    | fst =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      dsimp only [HasShrHoleAddrs]
      iintro #Hha
      icases ih (NFrac.embedStep .fst G) hmatch hnotShr.2 $$ Hha with ⟨Hmp, Hmpr⟩
      have hs := shrValCellsN_embedStep_fst (GF := GF) G a_sub u v₁
      isplit
      · iintro Hroot; iapply hs.mp; iapply Hmp $$ Hroot
      · iintro Hu; iapply Hmpr; iapply hs.mpr $$ Hu
    | snd =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      dsimp only [HasShrHoleAddrs]; rw [hmatch]
      iintro ⟨%a₀, #Hha, %heq⟩; subst heq
      icases ih (NFrac.embedStep .snd G) hmatch hnotShr.2 $$ Hha with ⟨Hmp, Hmpr⟩
      have hs := shrValCellsN_embedStep_snd (GF := GF) G a₀ v₀ u
      isplit
      · iintro Hroot; iapply hs.mp; iapply Hmp $$ Hroot
      · iintro Hu; iapply Hmpr; iapply hs.mpr $$ Hu
    | left =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      dsimp only [HasShrHoleAddrs]
      iintro ⟨%a₀, #Hha, %heq⟩; subst heq
      icases ih (NFrac.embedStep .left G) hmatch hnotShr.2 $$ Hha with ⟨Hmp, Hmpr⟩
      have hs := shrValCellsN_embedStep_left (GF := GF) G a₀ u τ₁
      isplit
      · iintro Hroot; iapply hs.mp; iapply Hmp $$ Hroot
      · iintro Hu; iapply Hmpr; iapply hs.mpr $$ Hu
    | right =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      dsimp only [HasShrHoleAddrs]
      iintro ⟨%a₀, #Hha, %heq⟩; subst heq
      icases ih (NFrac.embedStep .right G) hmatch hnotShr.2 $$ Hha with ⟨Hmp, Hmpr⟩
      have hs := shrValCellsN_embedStep_right (GF := GF) G a₀ u τ₀
      isplit
      · iintro Hroot; iapply hs.mp; iapply Hmp $$ Hroot
      · iintro Hu; iapply Hmpr; iapply hs.mpr $$ Hu
    | borrowMut =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      dsimp only [HasShrHoleAddrs]; rw [hmatch]
      iintro ⟨%a₀, #Hha, #Htok⟩
      icases ih (NFrac.embedStep .borrowMut G) hmatch hnotShr.2 $$ Hha with ⟨Hmp, Hmpr⟩
      icases shrValCellsN_embedStep_borrowMut G a₀ a_sub ℓ u $$ Htok with ⟨Hs1, Hs2⟩
      isplit
      · iintro Hroot; iapply Hs1; iapply Hmp $$ Hroot
      · iintro Hu; iapply Hmpr; iapply Hs2 $$ Hu
    | loanShr => simp [LLBC.ValStep.isShared] at hnotShr
    | loc =>
      simp only [LLBC.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch
      have hbad := llbc_val_lookup_isLLBC hisLLBC hmatch
      simp [LLBC.Val.isLLBC] at hbad

theorem HasShrHoleAddrs.to_hasShrHoleAddr {a_root : PL.Addr} {v_root : LLBC.Val}
    {vh : LLBC.ValHole} {a : PL.Addr} :
    HasShrHoleAddrs (GF := GF) a_root v_root vh a ⊢
      LLBC.Iris.HasShrHoleAddr a_root v_root vh a := by
  induction vh generalizing a with
  | here => exact .rfl
  | step vh δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [HasShrHoleAddrs, LLBC.Iris.HasShrHoleAddr]
      cases v_root.lookup vh with
      | none => exact .rfl
      | some u =>
        cases u with
        | pair _ _ =>
          iintro ⟨%a₀, H₀, %ha⟩; iexists a₀
          isplitl [H₀]; · iapply ih $$ H₀
          · ipureintro; exact ha
        | _ => exact .rfl
    | left | right =>
      dsimp only [HasShrHoleAddrs, LLBC.Iris.HasShrHoleAddr]
      iintro ⟨%a₀, H₀, %ha⟩; iexists a₀
      isplitl [H₀]; · iapply ih $$ H₀
      · ipureintro; exact ha
    | borrowMut =>
      dsimp only [HasShrHoleAddrs, LLBC.Iris.HasShrHoleAddr]
      cases v_root.lookup vh with
      | none => exact .rfl
      | some u =>
        cases u with
        | borrowMut _ _ => iintro ⟨%_, _, Htok⟩; iexact Htok
        | _ => exact .rfl

@[simp] theorem valActive_of_posFrac (F : PosFrac) (v : LLBC.Val) :
    valActive F.val v = Bool.true := by
  induction v generalizing F with
  | lit _ | rawPtr _ _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | ptr _ =>
    simp [valActive]; exact F.property []
  | pair v₀ v₁ ih₀ _ =>
    simp [valActive]; exact Or.inl (ih₀ (F.step .fst))
  | left v _ _ | right v _ _ | borrowMut _ v _ | loc _ v _ =>
    simp [valActive]; exact Or.inl (F.property [])

end ShrValCellsN

section ShrTokBag

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Optional fractional shared-borrow token for a single loan `ℓ`. -/
def optShrTok (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ℓ : LLBCSharp.Loan) :
    Option ShrFrac → IProp GF
  | none => iprop(emp)
  | some q => iprop(∃ a_pl u_pl hv_s, ⌜S ℓ = some (u_pl, hv_s)⌝ ∗
      shrLoanTokFrac (L ℓ) q u_pl ∗ (L ℓ ↦addr a_pl))

instance instTimelessOptShrTok (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ℓ : LLBCSharp.Loan) :
    (oq : Option ShrFrac) → BI.Timeless (PROP := IProp GF) (optShrTok L S ℓ oq)
  | none => by unfold optShrTok; infer_instance
  | some _ => by unfold optShrTok; infer_instance

theorem optShrTok_cells_equiv (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ℓ : LLBCSharp.Loan)
    (a_pl : PL.Addr) (u_pl : LLBC.Val) (hv_s : HLLC.Val) (oq : Option ShrFrac) :
    (L ℓ ↦addr a_pl) -∗
    ⌜S ℓ = some (u_pl, hv_s)⌝ -∗
    (optShrTok (GF := GF) L S ℓ oq ∗-∗ shrValCellsN (optToNFrac oq) a_pl u_pl) := by
  cases oq with
  | none =>
    dsimp only [optShrTok, optToNFrac]
    iintro _ _
    have hz := shrValCellsN_zero (GF := GF) a_pl u_pl
    isplit
    · iintro _; iapply hz.mpr; ipureintro; trivial
    · iintro _; ipureintro; trivial
  | some q =>
    dsimp only [optShrTok, optToNFrac]
    iintro #Haddr %hS
    isplit
    · iintro ⟨%a', %u', %hv', %hS', Hshr, _⟩
      rw [hS] at hS'; cases hS'
      icases shrLoanTokFrac_addr_equiv.mp $$ [Hshr] with ⟨_, Hcells⟩
      · iframe Haddr Hshr
      iexact Hcells
    · iintro Hcells
      icases shrLoanTokFrac_addr_equiv.mpr $$ [Hcells] with ⟨_, Hshr⟩
      · iframe Haddr Hcells
      iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hS

theorem optShrTok_split (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ℓ : LLBCSharp.Loan)
    (oq₁ oq₂ : Option ShrFrac) :
    optShrTok (GF := GF) L S ℓ (optQpAdd oq₁ oq₂) ⊣⊢
      optShrTok L S ℓ oq₁ ∗ optShrTok L S ℓ oq₂ := by
  cases oq₁ with
  | none =>
    dsimp only [optShrTok, optQpAdd]
    exact BI.emp_sep.symm
  | some q₁ =>
    cases oq₂ with
    | none =>
      dsimp only [optShrTok, optQpAdd]
      exact BI.sep_emp.symm
    | some q₂ =>
      dsimp only [optShrTok, optQpAdd]
      refine ⟨?_, ?_⟩
      · iintro ⟨%a_pl, %u_pl, %hv_s, %hS, Hshr, #Haddr⟩
        icases (shrLoanTokFrac_split (GF := GF) (ℓ := L ℓ) (f₁ := q₁) (f₂ := q₂) (v := u_pl)).mp $$ Hshr
          with ⟨H₁, H₂⟩
        isplitl [H₁]
        · iexists a_pl, u_pl, hv_s; iframe H₁ Haddr; ipureintro; exact hS
        · iexists a_pl, u_pl, hv_s; iframe H₂ Haddr; ipureintro; exact hS
      · iintro ⟨⟨%a₁, %u₁, %hv₁, %hS₁, H₁, #Haddr₁⟩, ⟨%a₂, %u₂, %hv₂, %hS₂, H₂, #Haddr₂⟩⟩
        rw [hS₁] at hS₂; cases hS₂
        icases (shrLoanTokFrac_split (GF := GF) (ℓ := L ℓ) (f₁ := q₁) (f₂ := q₂) (v := u₁)).mpr $$ [H₁ H₂]
          with Hsum
        · iframe H₁ H₂
        iexists a₁, u₁, hv₁; iframe Hsum Haddr₁; ipureintro; exact hS₁

/-- Separating conjunction of `optShrTok` across a duplicate-free loan list `ls`. -/
def shrTokBag (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap) :
    List LLBCSharp.Loan → IProp GF
  | [] => iprop(emp)
  | ℓ :: ls => iprop(optShrTok L S ℓ (f ℓ) ∗ shrTokBag L S f ls)

theorem shrTokBag_empty (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ls : List LLBCSharp.Loan) :
    ⊢@{IProp GF} shrTokBag L S FracMap.empty ls := by
  induction ls with
  | nil => dsimp only [shrTokBag]; ipureintro; trivial
  | cons ℓ ls ih =>
    dsimp only [shrTokBag, optShrTok, FracMap.empty]
    isplitl; · ipureintro; trivial
    · exact ih

theorem shrTokBag_eq_emp_of_none (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap)
    {ls : List LLBCSharp.Loan} (hnone : ∀ ℓ ∈ ls, f ℓ = none) :
    shrTokBag (GF := GF) L S f ls ⊣⊢ iprop(emp) := by
  induction ls with
  | nil => exact .rfl
  | cons ℓ ls ih =>
    dsimp only [shrTokBag]
    rw [hnone ℓ List.mem_cons_self]
    dsimp only [optShrTok]
    have htl := ih (fun ℓ' hmem => hnone ℓ' (List.mem_cons_of_mem _ hmem))
    refine ⟨?_, ?_⟩
    · iintro ⟨H₁, H₂⟩
      icases htl.mp $$ H₂ with _
      iexact H₁
    · iintro _
      isplitl
      · ipureintro; trivial
      · iapply htl.mpr; ipureintro; trivial

theorem shrTokBag_add (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (f g : FracMap)
    (ls : List LLBCSharp.Loan) :
    shrTokBag (GF := GF) L S (FracMap.add f g) ls ⊣⊢
      shrTokBag L S f ls ∗ shrTokBag L S g ls := by
  induction ls with
  | nil =>
    dsimp only [shrTokBag]
    exact BI.emp_sep.symm
  | cons ℓ ls ih =>
    dsimp only [shrTokBag, FracMap.add_apply]
    refine ⟨?_, ?_⟩
    · iintro ⟨Hhd, Htl⟩
      icases (optShrTok_split L S ℓ (f ℓ) (g ℓ)).mp $$ Hhd with ⟨Hhd₁, Hhd₂⟩
      icases ih.mp $$ Htl with ⟨Htl₁, Htl₂⟩
      isplitl [Hhd₁ Htl₁]
      · iframe Hhd₁ Htl₁
      · iframe Hhd₂ Htl₂
    · iintro ⟨⟨Hhd₁, Htl₁⟩, ⟨Hhd₂, Htl₂⟩⟩
      isplitl [Hhd₁ Hhd₂]
      · iapply (optShrTok_split L S ℓ (f ℓ) (g ℓ)).mpr
        iframe Hhd₁ Hhd₂
      · iapply ih.mpr
        iframe Htl₁ Htl₂

theorem shrTokBag_single {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ℓ : LLBCSharp.Loan}
    {q : ShrFrac} {ls : List LLBCSharp.Loan} (hmem : ℓ ∈ ls) (hnodup : ls.Nodup) :
    shrTokBag (GF := GF) L S (FracMap.single ℓ q) ls ⊣⊢ optShrTok L S ℓ (some q) := by
  induction ls with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · dsimp only [shrTokBag]
      simp only [FracMap.single_apply, beq_self_eq_true, ↓reduceIte]
      have htl_none : ∀ ℓ' ∈ tl, FracMap.single ℓ q ℓ' = none := fun ℓ' h' => by
        have hne : ℓ' ≠ ℓ := fun heq => hnodup.1 (heq ▸ h')
        simp [FracMap.single_apply, hne]
      have hbag := shrTokBag_eq_emp_of_none (GF := GF) L S _ htl_none
      refine ⟨?_, ?_⟩
      · iintro ⟨H₁, H₂⟩; icases hbag.mp $$ H₂ with _; iexact H₁
      · iintro H₁; iframe H₁; iapply hbag.mpr; ipureintro; trivial
    · dsimp only [shrTokBag]
      have hne : hd ≠ ℓ := fun heq => hnodup.1 (heq ▸ htl)
      simp only [FracMap.single_apply, beq_iff_eq, hne, ↓reduceIte]
      dsimp only [optShrTok]
      exact BI.emp_sep.trans (ih htl hnodup.2)

theorem shrTokBag_split_le (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f r : FracMap} (h : ∀ ℓ, optQpLe (r ℓ) (f ℓ)) (ls : List LLBCSharp.Loan) :
    shrTokBag (GF := GF) L S f ls ⊣⊢
      shrTokBag L S r ls ∗ shrTokBag L S (FracMap.sub f r) ls := by
  have heq : FracMap.add r (FracMap.sub f r) = f := FracMap.add_sub_cancel h
  simpa [heq] using shrTokBag_add (GF := GF) L S r (FracMap.sub f r) ls

end ShrTokBag

/-! ## Section 3: Value-Level Ownership (`OwnShrPayload`, `OwnValLoanFrac`, `OwnValFrac`, `OwnVal`) -/

section OwnVal

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Retained-fraction in-place shared-loan payload ownership at physical address `a` with ambient
    positive fraction tree `q_amb : PosFrac`, tracking outgoing shared-borrow permissions
    `f_bor : FracMap` and issued shared-loan fractions `f_loan : FracMap`. -/
def OwnShrPayload (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (q_amb : PosFrac) (a : PL.Addr) (f_bor f_loan : FracMap) :
    LLBCSharp.Val → LLBC.Val → HLLC.Val → IProp GF
  | .lit l, v_llbc, hv =>
      iprop(⌜v_llbc = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l) ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN q_amb.val a v_llbc)
  | .rawPtr bi off _, v_llbc, hv =>
      iprop(⌜v_llbc = .rawPtr bi off ∧ hv = .rawPtr bi off ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN q_amb.val a v_llbc)
  | .pair v₀ v₁, v_llbc, hv =>
      iprop(∃ v_llbc₀ v_llbc₁ hv₀ hv₁ fb₀ fb₁ fl₀ fl₁,
        ⌜v_llbc = .pair v_llbc₀ v_llbc₁ ∧ hv = .pair hv₀ hv₁ ∧
          f_bor = FracMap.add fb₀ fb₁ ∧ f_loan = FracMap.add fl₀ fl₁⌝ ∗
        OwnShrPayload L S ρ (q_amb.step .fst) a fb₀ fl₀ v₀ v_llbc₀ hv₀ ∗
        OwnShrPayload L S ρ (q_amb.step .snd) (a.shift v_llbc₀.sizeof) fb₁ fl₁ v₁ v_llbc₁ hv₁)
  | .left v τ₁, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₁_llbc hv₀,
        ⌜v_llbc = .left v_llbc₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ hv = .inl hv₀⌝ ∗
        (a ↦cell{.own q_amb.here} .false) ∗
        OwnShrPayload L S ρ (q_amb.step .left) (a.shift 1) f_bor f_loan v v_llbc₀ hv₀ ∗
        (∃ pad, ⌜pad.length = τ₁_llbc.sizeof - v_llbc₀.sizeof⌝ ∗
          (a.shift (1 + v_llbc₀.sizeof) ↦slice{.own q_amb.here} pad)))
  | .right v τ₀, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₀_llbc hv₀,
        ⌜v_llbc = .right v_llbc₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ hv = .inr hv₀⌝ ∗
        (a ↦cell{.own q_amb.here} .true) ∗
        OwnShrPayload L S ρ (q_amb.step .right) (a.shift 1) f_bor f_loan v v_llbc₀ hv₀ ∗
        (∃ pad, ⌜pad.length = τ₀_llbc.sizeof - v_llbc₀.sizeof⌝ ∗
          (a.shift (1 + v_llbc₀.sizeof) ↦slice{.own q_amb.here} pad)))
  | .bot τ, v_llbc, _ =>
      iprop(∃ τ_llbc,
        ⌜v_llbc = .bot τ_llbc ∧ τ_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN q_amb.val a v_llbc)
  | .loanMut ℓ τ, v_llbc, _ =>
      iprop(∃ τ_llbc,
        ⌜v_llbc = .loanMut (L ℓ) τ_llbc ∧ τ_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        (L ℓ ↦addr a))
  | .borrowMut ℓ v, v_llbc, hv =>
      iprop(∃ a' v_in_llbc,
        ⌜v_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗
        (L ℓ ↦addr a') ∗
        (a ↦cell{.own q_amb.here} .ptr a') ∗
        OwnShrPayload L S ρ (q_amb.step .borrowMut) a' f_bor f_loan v v_in_llbc hv)
  | .loanShr ℓ v, v_llbc, hv =>
      iprop(∃ (q_keep q_out : PosFrac) (v_in_llbc : LLBC.Val) (f_loan_in : FracMap),
        ⌜q_amb = q_keep + q_out ∧
          v_llbc = .loanShr (L ℓ) v_in_llbc ∧
          S ℓ = some (v_in_llbc.stripShrLoans, hv) ∧
          f_loan = FracMap.add (FracMap.single ℓ q_out.toShrFrac) f_loan_in⌝ ∗
        (L ℓ ↦addr a) ∗
        OwnShrPayload L S ρ q_keep a f_bor f_loan_in v v_in_llbc hv)
  | .borrowShr ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl) ∗
        shrValCellsN q_amb.val a v_llbc)
  | .borrowRes ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl) ∗
        shrValCellsN q_amb.val a v_llbc)
  | .sym σ τ, v_llbc, hv =>
      iprop(⌜ρ.lookup? (symVar σ) = some hv ∧
        OwnPlainValTy τ v_llbc hv ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN q_amb.val a v_llbc)
  | .ignored τ, v_llbc, _ =>
      iprop(⌜v_llbc.isLLBC = Bool.true ∧ v_llbc.hasOuterLoan = Bool.false ∧
        v_llbc.hasNoLoanShr = Bool.true ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN q_amb.val a v_llbc)

/-- Value-level ownership with explicit shared-borrow fraction map `f_bor : FracMap` and
    issued shared-loan fraction map `f_loan : FracMap`, bridging `v : LLBCSharp.Val`,
    `v_llbc : LLBC.Val`, and `hv : HLLC.Val`. -/
def OwnValLoanFrac (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (f_bor f_loan : FracMap) : LLBCSharp.Val → LLBC.Val → HLLC.Val → IProp GF
  | .lit l, v_llbc, hv =>
      iprop(⌜v_llbc = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l) ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)
  | .rawPtr bi off _, v_llbc, hv =>
      iprop(⌜v_llbc = .rawPtr bi off ∧ hv = .rawPtr bi off ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)
  | .pair v₀ v₁, v_llbc, hv =>
      iprop(∃ v_llbc₀ v_llbc₁ hv₀ hv₁ fb₀ fb₁ fl₀ fl₁,
        ⌜v_llbc = .pair v_llbc₀ v_llbc₁ ∧ hv = .pair hv₀ hv₁ ∧
          f_bor = FracMap.add fb₀ fb₁ ∧ f_loan = FracMap.add fl₀ fl₁⌝ ∗
        OwnValLoanFrac L S ρ fb₀ fl₀ v₀ v_llbc₀ hv₀ ∗
        OwnValLoanFrac L S ρ fb₁ fl₁ v₁ v_llbc₁ hv₁)
  | .left v τ₁, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₁_llbc hv₀,
        ⌜v_llbc = .left v_llbc₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ hv = .inl hv₀⌝ ∗
        OwnValLoanFrac L S ρ f_bor f_loan v v_llbc₀ hv₀)
  | .right v τ₀, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₀_llbc hv₀,
        ⌜v_llbc = .right v_llbc₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ hv = .inr hv₀⌝ ∗
        OwnValLoanFrac L S ρ f_bor f_loan v v_llbc₀ hv₀)
  | .bot τ, v_llbc, _ =>
      iprop(∃ τ_llbc,
        ⌜v_llbc = .bot τ_llbc ∧ τ_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)
  | .loanMut ℓ τ, v_llbc, _ =>
      iprop(∃ τ_llbc,
        ⌜v_llbc = .loanMut (L ℓ) τ_llbc ∧ τ_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)
  | .borrowMut ℓ v, v_llbc, hv =>
      iprop(∃ v_in_llbc, ⌜v_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗
        OwnValLoanFrac L S ρ f_bor f_loan v v_in_llbc hv)
  | .loanShr ℓ v, v_llbc, hv =>
      iprop(∃ (q_keep q_out : PosFrac) (a : PL.Addr) (v_in_llbc : LLBC.Val) (f_loan_in : FracMap),
        ⌜(1 : PosFrac) = q_keep + q_out ∧
          v_llbc = .loanShr (L ℓ) v_in_llbc ∧
          S ℓ = some (v_in_llbc.stripShrLoans, hv) ∧
          f_loan = FracMap.add (FracMap.single ℓ q_out.toShrFrac) f_loan_in⌝ ∗
        (L ℓ ↦addr a) ∗
        OwnShrPayload L S ρ q_keep a f_bor f_loan_in v v_in_llbc hv)
  | .borrowShr ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl))
  | .borrowRes ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl))
  | .sym σ τ, v_llbc, hv =>
      iprop(⌜ρ.lookup? (symVar σ) = some hv ∧
        OwnPlainValTy τ v_llbc hv ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)
  | .ignored τ, v_llbc, _ =>
      iprop(⌜v_llbc.isLLBC = Bool.true ∧ v_llbc.hasOuterLoan = Bool.false ∧
        v_llbc.hasNoLoanShr = Bool.true ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)

/-- Value-level ownership with explicit fractional shared-borrow accounting `f : FracMap`
    (existentially quantifying the issued shared-loan fraction map `f_loan`). -/
def OwnValFrac (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (f : FracMap) (v : LLBCSharp.Val) (v_llbc : LLBC.Val) (hv : HLLC.Val) : IProp GF :=
  iprop(∃ f_loan, OwnValLoanFrac L S ρ f f_loan v v_llbc hv)

/-- Existential value-level ownership abstracting away the fractional accounting map `f`. -/
def OwnVal (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (v : LLBCSharp.Val) (v_llbc : LLBC.Val) (hv : HLLC.Val) : IProp GF :=
  iprop(∃ f, OwnValFrac L S ρ f v v_llbc hv)

instance instTimelessOwnShrPayload (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv) :
    (q_amb : PosFrac) → (a : PL.Addr) → (f_bor f_loan : FracMap) →
    (v : LLBCSharp.Val) → (v_llbc : LLBC.Val) → (hv : HLLC.Val) →
      BI.Timeless (PROP := IProp GF) (OwnShrPayload L S ρ q_amb a f_bor f_loan v v_llbc hv)
  | _, _, _, _, .lit _, _, _ | _, _, _, _, .rawPtr _ _ _, _, _ | _, _, _, _, .bot _, _, _ | _, _, _, _, .loanMut _ _, _, _
  | _, _, _, _, .borrowShr _ _, _, _ | _, _, _, _, .borrowRes _ _, _, _
  | _, _, _, _, .sym _ _, _, _ | _, _, _, _, .ignored _, _, _ => by
    unfold OwnShrPayload; infer_instance
  | q, a, _, _, .pair v₀ v₁, _, _ => by
    dsimp only [OwnShrPayload]
    haveI := fun fb₀ fl₀ u₀ h₀ => instTimelessOwnShrPayload L S ρ (q.step .fst) a fb₀ fl₀ v₀ u₀ h₀
    haveI := fun (u₀ : LLBC.Val) fb₁ fl₁ u₁ h₁ =>
      instTimelessOwnShrPayload L S ρ (q.step .snd) (a.shift u₀.sizeof) fb₁ fl₁ v₁ u₁ h₁
    infer_instance
  | q, a, fb, fl, .left v _, _, _ => by
    dsimp only [OwnShrPayload]
    haveI := fun u h => instTimelessOwnShrPayload L S ρ (q.step .left) (a.shift 1) fb fl v u h
    infer_instance
  | q, a, fb, fl, .right v _, _, _ => by
    dsimp only [OwnShrPayload]
    haveI := fun u h => instTimelessOwnShrPayload L S ρ (q.step .right) (a.shift 1) fb fl v u h
    infer_instance
  | q, _, fb, fl, .borrowMut _ v, _, hv => by
    dsimp only [OwnShrPayload]
    haveI := fun a' u => instTimelessOwnShrPayload L S ρ (q.step .borrowMut) a' fb fl v u hv
    infer_instance
  | _, a, fb, _, .loanShr _ v, _, hv => by
    dsimp only [OwnShrPayload]
    haveI := fun q_k u fl_in => instTimelessOwnShrPayload L S ρ q_k a fb fl_in v u hv
    infer_instance

instance instTimelessOwnValLoanFrac (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv) :
    (f_bor f_loan : FracMap) → (v : LLBCSharp.Val) → (v_llbc : LLBC.Val) → (hv : HLLC.Val) →
      BI.Timeless (PROP := IProp GF) (OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv)
  | _, _, .lit _, _, _ | _, _, .rawPtr _ _ _, _, _ | _, _, .bot _, _, _ | _, _, .loanMut _ _, _, _
  | _, _, .borrowShr _ _, _, _ | _, _, .borrowRes _ _, _, _
  | _, _, .sym _ _, _, _ | _, _, .ignored _, _, _ => by
    unfold OwnValLoanFrac; infer_instance
  | _, _, .pair v₀ v₁, _, _ => by
    dsimp only [OwnValLoanFrac]
    haveI := fun fb₀ fl₀ u₀ h₀ => instTimelessOwnValLoanFrac L S ρ fb₀ fl₀ v₀ u₀ h₀
    haveI := fun fb₁ fl₁ u₁ h₁ => instTimelessOwnValLoanFrac L S ρ fb₁ fl₁ v₁ u₁ h₁
    infer_instance
  | fb, fl, .left v _, _, _ | fb, fl, .right v _, _, _ | fb, fl, .borrowMut _ v, _, _ => by
    dsimp only [OwnValLoanFrac]
    haveI := fun u h => instTimelessOwnValLoanFrac L S ρ fb fl v u h
    infer_instance
  | fb, _, .loanShr _ v, _, hv => by
    dsimp only [OwnValLoanFrac]; infer_instance

instance instTimelessOwnValFrac (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (f : FracMap) (v : LLBCSharp.Val) (v_llbc : LLBC.Val) (hv : HLLC.Val) :
    BI.Timeless (PROP := IProp GF) (OwnValFrac L S ρ f v v_llbc hv) := by
  unfold OwnValFrac; infer_instance

instance instTimelessOwnVal (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (v : LLBCSharp.Val) (v_llbc : LLBC.Val) (hv : HLLC.Val) :
    BI.Timeless (PROP := IProp GF) (OwnVal L S ρ v v_llbc hv) := by
  unfold OwnVal; infer_instance

private theorem shrValCells_split (q₁ q₂ : Qp) (a : PL.Addr) (v : LLBC.Val) :
    LLBC.Iris.shrValCells (GF := GF) (q₁ + q₂) a v ⊣⊢
      LLBC.Iris.shrValCells q₁ a v ∗ LLBC.Iris.shrValCells q₂ a v :=
  Fractional.fractional (PROP := IProp GF) (Φ := fun q => LLBC.Iris.shrValCells q a v) q₁ q₂

private theorem pointsToCell_split (q₁ q₂ : Qp) (a : PL.Addr) (c : PL.Cell) :
    (a ↦cell{.own (q₁ + q₂)} c) ⊣⊢@{IProp GF}
      (a ↦cell{.own q₁} c) ∗ (a ↦cell{.own q₂} c) :=
  Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} c) q₁ q₂

private theorem sized_slice_split (q₁ q₂ : Qp) (a : PL.Addr) (k : Nat) :
    iprop(∃ pad : PL.PLVal, ⌜pad.length = k⌝ ∗ (a ↦slice{.own (q₁ + q₂)} pad)) ⊣⊢@{IProp GF}
      iprop((∃ pad : PL.PLVal, ⌜pad.length = k⌝ ∗ (a ↦slice{.own q₁} pad)) ∗
        (∃ pad : PL.PLVal, ⌜pad.length = k⌝ ∗ (a ↦slice{.own q₂} pad))) :=
  (LLBC.Iris.fractional_sized_slice (GF := GF) a k).fractional q₁ q₂

/-- Equivalence at `q_amb = 1`: `OwnShrPayload 1` splits cleanly into `OwnValLoanFrac` and
    `LLBC.Iris.shrValCells 1`. -/
theorem OwnShrPayload.one_equiv {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ 1 a f_bor f_loan v v_llbc hv ⊣⊢
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv ∗ LLBC.Iris.shrValCells 1 a v_llbc := by
  induction v generalizing a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | sym _ _ | ignored _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    refine ⟨?_, ?_⟩
    · iintro ⟨%hp, Hc⟩; isplitr [Hc]; · ipureintro; exact hp
      · iapply (shrValCellsN_constQp 1 a _).mp; iexact Hc
    · iintro ⟨%hp, Hc⟩; isplitl []; · ipureintro; exact hp
      · iapply (shrValCellsN_constQp 1 a _).mpr; iexact Hc
  | bot _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    refine ⟨?_, ?_⟩
    · iintro ⟨%τ_llbc, %hp, Hc⟩
      isplitr [Hc]; · iexists τ_llbc; ipureintro; exact hp
      · iapply (shrValCellsN_constQp 1 a _).mp; iexact Hc
    · iintro ⟨⟨%τ_llbc, %hp⟩, Hc⟩
      iexists τ_llbc; isplitl []; · ipureintro; exact hp
      · iapply (shrValCellsN_constQp 1 a _).mpr; iexact Hc
  | loanMut ℓ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    refine ⟨?_, ?_⟩
    · iintro ⟨%τ_llbc, %hp, #Haddr⟩
      rcases hp with ⟨rfl, hsz, hfb, hfl⟩
      isplitr []
      · iexists τ_llbc; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
      · dsimp only [LLBC.Iris.shrValCells]; iexact Haddr
    · iintro ⟨⟨%τ_llbc, %hp⟩, Hc⟩
      rcases hp with ⟨rfl, hsz, hfb, hfl⟩
      dsimp only [LLBC.Iris.shrValCells]
      iexists τ_llbc; iframe Hc; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    refine ⟨?_, ?_⟩
    · iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr, Hc⟩
      isplitr [Hc]
      · iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hp
      · iapply (shrValCellsN_constQp 1 a _).mp; iexact Hc
    · iintro ⟨⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩, Hc⟩
      iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr
      isplitl []; · ipureintro; exact hp
      · iapply (shrValCellsN_constQp 1 a _).mpr; iexact Hc
  | borrowMut ℓ _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    refine ⟨?_, ?_⟩
    · iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
      subst heq
      icases ih.mp $$ Hsub with ⟨Hv, Hc⟩
      isplitl [Hv]
      · iexists v_in; iframe Hv; ipureintro; rfl
      · dsimp only [LLBC.Iris.shrValCells]; iexists a'; iframe Haddr Hptr Hc
    · iintro ⟨⟨%v_in, %heq, Hv⟩, Hc⟩
      subst heq
      dsimp only [LLBC.Iris.shrValCells]
      icases Hc with ⟨%a', #Haddr, Hptr, Hc_in⟩
      iexists a', v_in
      isplitl []; · ipureintro; rfl
      iframe Haddr Hptr
      iapply ih.mpr; iframe Hv Hc_in
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_step, PosFrac.one_step]
    refine ⟨?_, ?_⟩
    · iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      rcases hp with ⟨rfl, rfl, rfl, rfl⟩
      icases ih₀.mp $$ H₀ with ⟨Hv₀, Hc₀⟩
      icases ih₁.mp $$ H₁ with ⟨Hv₁, Hc₁⟩
      isplitl [Hv₀ Hv₁]
      · iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
        iframe Hv₀ Hv₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      · dsimp only [LLBC.Iris.shrValCells]; iframe Hc₀ Hc₁
    · iintro ⟨⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, Hv₀, Hv₁⟩, Hc⟩
      rcases hp with ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [LLBC.Iris.shrValCells]
      icases Hc with ⟨Hc₀, Hc₁⟩
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      isplitl [Hv₀ Hc₀]
      · iapply ih₀.mpr; iframe Hv₀ Hc₀
      · iapply ih₁.mpr; iframe Hv₁ Hc₁
  | left _ _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    refine ⟨?_, ?_⟩
    · iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      rcases hp with ⟨rfl, hsz, rfl⟩
      icases ih.mp $$ Hsub with ⟨Hv, Hc⟩
      isplitl [Hv]
      · iexists u₀, τ', h₀; iframe Hv; ipureintro; exact ⟨rfl, hsz, rfl⟩
      · dsimp only [LLBC.Iris.shrValCells]; iframe Htag Hc Hpad
    · iintro ⟨⟨%u₀, %τ', %h₀, %hp, Hv⟩, Hc⟩
      rcases hp with ⟨rfl, hsz, rfl⟩
      dsimp only [LLBC.Iris.shrValCells]
      icases Hc with ⟨Htag, Hc, Hpad⟩
      iexists u₀, τ', h₀
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      iframe Htag Hpad
      iapply ih.mpr; iframe Hv Hc
  | right _ _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    refine ⟨?_, ?_⟩
    · iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      rcases hp with ⟨rfl, hsz, rfl⟩
      icases ih.mp $$ Hsub with ⟨Hv, Hc⟩
      isplitl [Hv]
      · iexists u₀, τ', h₀; iframe Hv; ipureintro; exact ⟨rfl, hsz, rfl⟩
      · dsimp only [LLBC.Iris.shrValCells]; iframe Htag Hc Hpad
    · iintro ⟨⟨%u₀, %τ', %h₀, %hp, Hv⟩, Hc⟩
      rcases hp with ⟨rfl, hsz, rfl⟩
      dsimp only [LLBC.Iris.shrValCells]
      icases Hc with ⟨Htag, Hc, Hpad⟩
      iexists u₀, τ', h₀
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      iframe Htag Hpad
      iapply ih.mpr; iframe Hv Hc
  | loanShr ℓ _ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    refine ⟨?_, ?_⟩
    · iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      rcases hp with ⟨hq, rfl, hS, hfl⟩
      isplitl [Hsub]
      · iexists q_k, q_o, a, v_in, fl_in; iframe Haddr Hsub
        ipureintro; exact ⟨hq, rfl, hS, hfl⟩
      · dsimp only [LLBC.Iris.shrValCells]; iexact Haddr
    · iintro ⟨⟨%q_k, %q_o, %a', %v_in, %fl_in, %hp, #Haddr', Hsub⟩, Hc⟩
      rcases hp with ⟨hq, rfl, hS, hfl⟩
      dsimp only [LLBC.Iris.shrValCells]
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr' Hc with %ha_eq
      subst ha_eq
      iexists q_k, q_o, v_in, fl_in
      iframe Haddr' Hsub
      ipureintro; exact ⟨hq, rfl, hS, hfl⟩

/-- Fractional absorption: `OwnShrPayload q_keep` absorbs `shrValCellsN q_out.val` of the
    loan-stripped `v_llbc.stripShrLoans` to produce `OwnShrPayload (q_keep + q_out)` with `f_loan`
    unchanged. -/
theorem OwnShrPayload.absorb {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_keep q_out : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_keep a f_bor f_loan v v_llbc hv ∗
      shrValCellsN q_out.val a v_llbc.stripShrLoans ⊢
      OwnShrPayload L S ρ (q_keep + q_out) a f_bor f_loan v v_llbc hv := by
  induction v generalizing q_keep q_out a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, hhv, hfb, hfl⟩
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl []; · ipureintro; exact ⟨rfl, hhv, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | bot _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%τ_llbc, %hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    dsimp only [LLBC.Val.stripShrLoans]
    iexists τ_llbc
    isplitl []; · ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | sym _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨hlook, hplain, hsz, hfb, hfl⟩
    rw [hplain.to_ownPlainVal.stripShrLoans]
    isplitl []; · ipureintro; exact ⟨hlook, hplain, hsz, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | ignored _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨hl, ho, hns, hsz, hfb, hfl⟩
    rw [LLBC.Val.stripShrLoans_eq_self hns]
    isplitl []; · ipureintro; exact ⟨hl, ho, hns, hsz, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | loanMut ℓ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%τ_llbc, %hp, #Haddr⟩, _⟩
    iexists τ_llbc; iframe Haddr; ipureintro; exact hp
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, hS, hhv, hfb, hfl⟩
    dsimp only [LLBC.Val.stripShrLoans]
    iexists q, a_pl, u_pl, hv_s
    isplitl []; · ipureintro; exact ⟨rfl, hS, hhv, hfb, hfl⟩
    iframe Hshr Haddr
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | borrowMut ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%a', %v_in, %heq, #Haddr, Hptr₁, Hsub⟩, Hc₂⟩
    subst heq
    dsimp only [LLBC.Val.stripShrLoans, shrValCellsN]
    simp only [valActive_of_posFrac q_out, ↓reduceIte]
    icases Hc₂ with ⟨%a'', #Haddr'', Hptr₂, Hc_in⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr'' with %ha_eq
    subst ha_eq
    iexists a', v_in
    isplitl []; · ipureintro; rfl
    iframe Haddr
    isplitl [Hptr₁ Hptr₂]
    · rw [PosFrac.add_here]
      iapply (pointsToCell_split q_keep.here q_out.here a (.ptr a')).mpr
      iframe Hptr₁
      rw [show q_out.val.here = Qnn.ofQp q_out.here from rfl, pointsToCellQnn_ofQp]
      iexact Hptr₂
    · rw [PosFrac.add_step, show NFrac.step .borrowMut q_out.val = (q_out.step .borrowMut).val from rfl]
      iapply ih; iframe Hsub Hc_in
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [LLBC.Val.stripShrLoans, shrValCellsN]
    rw [LLBC.Val.sizeof_stripShrLoans u₀]
    icases Hc₂ with ⟨Hc₀, Hc₁⟩
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    isplitl [H₀ Hc₀]
    · rw [PosFrac.add_step, show NFrac.step .fst q_out.val = (q_out.step .fst).val from rfl]
      iapply ih₀; iframe H₀ Hc₀
    · rw [PosFrac.add_step, show NFrac.step .snd q_out.val = (q_out.step .snd).val from rfl]
      iapply ih₁; iframe H₁ Hc₁
  | left _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%u₀, %τ₁', %h₀, %hp, Htag₁, Hsub, Hpad₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    dsimp only [LLBC.Val.stripShrLoans, shrValCellsN]
    rw [LLBC.Val.sizeof_stripShrLoans u₀]
    icases Hc₂ with ⟨Htag₂, Hc_sub, Hpad₂⟩
    iexists u₀, τ₁', h₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    isplitl [Htag₁ Htag₂]
    · rw [PosFrac.add_here]
      iapply (pointsToCell_split q_keep.here q_out.here a .false).mpr
      iframe Htag₁
      rw [show q_out.val.here = Qnn.ofQp q_out.here from rfl, pointsToCellQnn_ofQp]
      iexact Htag₂
    isplitl [Hsub Hc_sub]
    · rw [PosFrac.add_step, show NFrac.step .left q_out.val = (q_out.step .left).val from rfl]
      iapply ih; iframe Hsub Hc_sub
    · rw [PosFrac.add_here]
      iapply (sized_slice_split q_keep.here q_out.here (a.shift (1 + u₀.sizeof)) (τ₁'.sizeof - u₀.sizeof)).mpr
      iframe Hpad₁
      rw [show q_out.val.here = Qnn.ofQp q_out.here from rfl, pointsToSizedSliceQnn_ofQp]
      iexact Hpad₂
  | right _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%u₀, %τ₀', %h₀, %hp, Htag₁, Hsub, Hpad₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    dsimp only [LLBC.Val.stripShrLoans, shrValCellsN]
    rw [LLBC.Val.sizeof_stripShrLoans u₀]
    icases Hc₂ with ⟨Htag₂, Hc_sub, Hpad₂⟩
    iexists u₀, τ₀', h₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    isplitl [Htag₁ Htag₂]
    · rw [PosFrac.add_here]
      iapply (pointsToCell_split q_keep.here q_out.here a .true).mpr
      iframe Htag₁
      rw [show q_out.val.here = Qnn.ofQp q_out.here from rfl, pointsToCellQnn_ofQp]
      iexact Htag₂
    isplitl [Hsub Hc_sub]
    · rw [PosFrac.add_step, show NFrac.step .right q_out.val = (q_out.step .right).val from rfl]
      iapply ih; iframe Hsub Hc_sub
    · rw [PosFrac.add_here]
      iapply (sized_slice_split q_keep.here q_out.here (a.shift (1 + u₀.sizeof)) (τ₀'.sizeof - u₀.sizeof)).mpr
      iframe Hpad₁
      rw [show q_out.val.here = Qnn.ofQp q_out.here from rfl, pointsToSizedSliceQnn_ofQp]
      iexact Hpad₂
  | loanShr ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩, Hc₂⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    dsimp only [LLBC.Val.stripShrLoans]
    iexists (q_k + q_out), q_o, v_in, fl_in
    isplitl []
    · ipureintro
      refine ⟨?_, rfl, hS, hfl⟩
      rw [hq, PosFrac.add_assoc, PosFrac.add_comm q_o q_out, ← PosFrac.add_assoc]
    iframe Haddr
    iapply ih; iframe Hsub Hc₂

/-- Uniform absorption corollary: `OwnShrPayload q_keep` absorbs `LLBC.Iris.shrValCells q_out`. -/
theorem OwnShrPayload.absorb_const {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_keep : PosFrac} {q_out : Qp} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_keep a f_bor f_loan v v_llbc hv ∗
      LLBC.Iris.shrValCells q_out a v_llbc.stripShrLoans ⊢
      OwnShrPayload L S ρ (q_keep + PosFrac.const q_out) a f_bor f_loan v v_llbc hv := by
  iintro ⟨H₁, H₂⟩
  iapply OwnShrPayload.absorb; iframe H₁
  rw [show (PosFrac.const q_out).val = NFrac.constQp q_out from rfl]
  iapply (shrValCellsN_constQp q_out a v_llbc.stripShrLoans).mpr; iexact H₂

/-- Bounded uniform carving: inside `OwnShrPayload q_amb`, there exists a positive upper bound
    `δ_max` pointwise `≤ q_amb` such that any positive `δ < δ_max` can be uniformly carved out as
    `shrValCells δ a v_llbc.stripShrLoans`. -/
theorem OwnShrPayload.carve_bound {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ∃ (δ_max : Qp), ⌜∀ p, δ_max.val ≤ (q_amb.val.fn p).val⌝ ∗
        ∀ (δ : Qp), ⌜δ.val < δ_max.val⌝ -∗
          ∃ (q_keep : PosFrac), ⌜q_amb = q_keep + PosFrac.const δ⌝ ∗
            OwnShrPayload L S ρ q_keep a f_bor f_loan v v_llbc hv ∗
            LLBC.Iris.shrValCells δ a v_llbc.stripShrLoans := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨rfl, hhv, hfb, hfl⟩
    obtain ⟨δ_max, hm⟩ := q_amb.exists_lb
    iexists δ_max
    isplitl []; · ipureintro; exact hm
    iintro %δ %hδ
    have hlt : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by have := hm p; grind
    let q_keep : PosFrac := q_amb.subConst δ hlt
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt
    rw [hsum, show (q_keep + PosFrac.const δ).val = q_keep.val + NFrac.constQp δ from rfl]
    icases (shrValCellsN_add q_keep.val (NFrac.constQp δ) a _).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl [Hc₁]
    · isplitl []; · ipureintro; exact ⟨rfl, hhv, hfb, hfl⟩
      · iexact Hc₁
    · iapply (shrValCellsN_constQp δ a _).mp; iexact Hc₂
  | bot _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%τ_llbc, %hp, Hc⟩
    rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    obtain ⟨δ_max, hm⟩ := q_amb.exists_lb
    iexists δ_max
    isplitl []; · ipureintro; exact hm
    iintro %δ %hδ
    have hlt : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by have := hm p; grind
    let q_keep : PosFrac := q_amb.subConst δ hlt
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt
    rw [hsum, show (q_keep + PosFrac.const δ).val = q_keep.val + NFrac.constQp δ from rfl]
    icases (shrValCellsN_add q_keep.val (NFrac.constQp δ) a _).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl [Hc₁]
    · iexists τ_llbc; iframe Hc₁; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
    · iapply (shrValCellsN_constQp δ a _).mp; iexact Hc₂
  | sym _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hlook, hplain, hsz, hfb, hfl⟩
    obtain ⟨δ_max, hm⟩ := q_amb.exists_lb
    iexists δ_max
    isplitl []; · ipureintro; exact hm
    iintro %δ %hδ
    have hlt : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by have := hm p; grind
    let q_keep : PosFrac := q_amb.subConst δ hlt
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt
    rw [hsum, show (q_keep + PosFrac.const δ).val = q_keep.val + NFrac.constQp δ from rfl]
    icases (shrValCellsN_add q_keep.val (NFrac.constQp δ) a v_llbc).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    rw [hplain.to_ownPlainVal.stripShrLoans]
    isplitl [Hc₁]
    · isplitl []; · ipureintro; exact ⟨hlook, hplain, hsz, hfb, hfl⟩
      · iexact Hc₁
    · iapply (shrValCellsN_constQp δ a _).mp; iexact Hc₂
  | ignored _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hl, ho, hns, hsz, hfb, hfl⟩
    obtain ⟨δ_max, hm⟩ := q_amb.exists_lb
    iexists δ_max
    isplitl []; · ipureintro; exact hm
    iintro %δ %hδ
    have hlt : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by have := hm p; grind
    let q_keep : PosFrac := q_amb.subConst δ hlt
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt
    rw [hsum, show (q_keep + PosFrac.const δ).val = q_keep.val + NFrac.constQp δ from rfl]
    icases (shrValCellsN_add q_keep.val (NFrac.constQp δ) a v_llbc).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    rw [LLBC.Val.stripShrLoans_eq_self hns]
    isplitl [Hc₁]
    · isplitl []; · ipureintro; exact ⟨hl, ho, hns, hsz, hfb, hfl⟩
      · iexact Hc₁
    · iapply (shrValCellsN_constQp δ a _).mp; iexact Hc₂
  | loanMut ℓ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%τ_llbc, %hp, #Haddr⟩
    rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    obtain ⟨δ_max, hm⟩ := q_amb.exists_lb
    iexists δ_max
    isplitl []; · ipureintro; exact hm
    iintro %δ %hδ
    have hlt : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by have := hm p; grind
    let q_keep : PosFrac := q_amb.subConst δ hlt
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt
    iexists q_keep
    isplitl []; · ipureintro; exact hsum
    dsimp only [LLBC.Val.stripShrLoans, LLBC.Iris.shrValCells]
    isplitr []
    · iexists τ_llbc; iframe Haddr; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
    · iexact Haddr
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr, Hc⟩
    rcases hp with ⟨rfl, hS, hhv, hfb, hfl⟩
    obtain ⟨δ_max, hm⟩ := q_amb.exists_lb
    iexists δ_max
    isplitl []; · ipureintro; exact hm
    iintro %δ %hδ
    have hlt : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by have := hm p; grind
    let q_keep : PosFrac := q_amb.subConst δ hlt
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt
    rw [hsum, show (q_keep + PosFrac.const δ).val = q_keep.val + NFrac.constQp δ from rfl]
    icases (shrValCellsN_add q_keep.val (NFrac.constQp δ) a _).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl [Hshr Hc₁]
    · iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr Hc₁
      ipureintro; exact ⟨rfl, hS, hhv, hfb, hfl⟩
    · iapply (shrValCellsN_constQp δ a _).mp; iexact Hc₂
  | borrowMut ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
    subst heq
    icases ih $$ Hsub with ⟨%δ₀, %hle₀, Hwand⟩
    obtain ⟨m, hm⟩ := q_amb.exists_lb
    let δ_max : Qp := if δ₀.val ≤ m.val then δ₀ else m
    iexists δ_max
    isplitl []; · ipureintro; intro p; have := hm p; dsimp only [δ_max]; split <;> grind
    iintro %δ %hδ
    have hlt₀ : δ.val < δ₀.val := by dsimp only [δ_max] at hδ; split at hδ <;> grind
    have hlt_m : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by
      have := hm p; dsimp only [δ_max] at hδ; split at hδ <;> grind
    icases Hwand $$ %δ %hlt₀ with ⟨%qk_sub, %hsum_sub, Hsub', Hc_in⟩
    let q_keep : PosFrac := q_amb.subConst δ hlt_m
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt_m
    have hqk_eq : qk_sub = q_keep.step .borrowMut := by
      apply PosFrac.add_right_cancel
      rw [← hsum_sub]
      have e := congrArg (PosFrac.step .borrowMut) hsum
      rw [PosFrac.add_step, PosFrac.const_step] at e; exact e
    rw [hqk_eq]
    have hhere : q_amb.here = q_keep.here + δ := by
      have e := congrArg PosFrac.here hsum
      rw [PosFrac.add_here, PosFrac.const_here] at e; exact e
    rw [hhere]
    icases (pointsToCell_split q_keep.here δ a (.ptr a')).mp $$ Hptr with ⟨Hptr₁, Hptr₂⟩
    iexists q_keep
    isplitl []; · ipureintro; exact hsum
    isplitl [Hptr₁ Hsub']
    · iexists a', v_in; iframe Haddr Hptr₁ Hsub'; ipureintro; rfl
    · dsimp only [LLBC.Val.stripShrLoans, LLBC.Iris.shrValCells]
      iexists a'; iframe Haddr Hptr₂ Hc_in
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ $$ H₀ with ⟨%δ₀, %hle₀, Hwand₀⟩
    icases ih₁ $$ H₁ with ⟨%δ₁, %hle₁, Hwand₁⟩
    obtain ⟨m, hm⟩ := q_amb.exists_lb
    let δ₀₁ : Qp := if δ₀.val ≤ δ₁.val then δ₀ else δ₁
    let δ_max : Qp := if δ₀₁.val ≤ m.val then δ₀₁ else m
    iexists δ_max
    isplitl []
    · ipureintro; intro p; have := hm p; dsimp only [δ_max, δ₀₁]; split <;> split at * <;> grind
    iintro %δ %hδ
    have hlt₀ : δ.val < δ₀.val := by dsimp only [δ_max, δ₀₁] at hδ; split at hδ <;> split at * <;> grind
    have hlt₁ : δ.val < δ₁.val := by dsimp only [δ_max, δ₀₁] at hδ; split at hδ <;> split at * <;> grind
    have hlt_m : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by
      have := hm p; dsimp only [δ_max, δ₀₁] at hδ; split at hδ <;> split at * <;> grind
    icases Hwand₀ $$ %δ %hlt₀ with ⟨%qk₀, %hsum₀, H₀', Hc₀⟩
    icases Hwand₁ $$ %δ %hlt₁ with ⟨%qk₁, %hsum₁, H₁', Hc₁⟩
    let q_keep : PosFrac := q_amb.subConst δ hlt_m
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt_m
    have hqk₀_eq : qk₀ = q_keep.step .fst := by
      apply PosFrac.add_right_cancel
      rw [← hsum₀]
      have e := congrArg (PosFrac.step .fst) hsum
      rw [PosFrac.add_step, PosFrac.const_step] at e; exact e
    have hqk₁_eq : qk₁ = q_keep.step .snd := by
      apply PosFrac.add_right_cancel
      rw [← hsum₁]
      have e := congrArg (PosFrac.step .snd) hsum
      rw [PosFrac.add_step, PosFrac.const_step] at e; exact e
    rw [hqk₀_eq, hqk₁_eq]
    iexists q_keep
    isplitl []; · ipureintro; exact hsum
    isplitl [H₀' H₁']
    · iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      iframe H₀' H₁'; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · dsimp only [LLBC.Val.stripShrLoans, LLBC.Iris.shrValCells]
      rw [LLBC.Val.sizeof_stripShrLoans u₀]; iframe Hc₀ Hc₁
  | left _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨%δ₀, %hle₀, Hwand⟩
    obtain ⟨m, hm⟩ := q_amb.exists_lb
    let δ_max : Qp := if δ₀.val ≤ m.val then δ₀ else m
    iexists δ_max
    isplitl []; · ipureintro; intro p; have := hm p; dsimp only [δ_max]; split <;> grind
    iintro %δ %hδ
    have hlt₀ : δ.val < δ₀.val := by dsimp only [δ_max] at hδ; split at hδ <;> grind
    have hlt_m : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by
      have := hm p; dsimp only [δ_max] at hδ; split at hδ <;> grind
    icases Hwand $$ %δ %hlt₀ with ⟨%qk_sub, %hsum_sub, Hsub', Hc_sub⟩
    let q_keep : PosFrac := q_amb.subConst δ hlt_m
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt_m
    have hqk_eq : qk_sub = q_keep.step .left := by
      apply PosFrac.add_right_cancel
      rw [← hsum_sub]
      have e := congrArg (PosFrac.step .left) hsum
      rw [PosFrac.add_step, PosFrac.const_step] at e; exact e
    rw [hqk_eq]
    have hhere : q_amb.here = q_keep.here + δ := by
      have e := congrArg PosFrac.here hsum
      rw [PosFrac.add_here, PosFrac.const_here] at e; exact e
    rw [hhere]
    icases (pointsToCell_split q_keep.here δ a .false).mp $$ Htag with ⟨Htag₁, Htag₂⟩
    icases (sized_slice_split q_keep.here δ (a.shift (1 + u₀.sizeof)) (τ₁'.sizeof - u₀.sizeof)).mp $$ Hpad
      with ⟨Hpad₁, Hpad₂⟩
    iexists q_keep
    isplitl []; · ipureintro; exact hsum
    isplitl [Htag₁ Hsub' Hpad₁]
    · iexists u₀, τ₁', h₀; iframe Htag₁ Hsub' Hpad₁; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · dsimp only [LLBC.Val.stripShrLoans, LLBC.Iris.shrValCells]
      rw [LLBC.Val.sizeof_stripShrLoans u₀]; iframe Htag₂ Hc_sub Hpad₂
  | right _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨%δ₀, %hle₀, Hwand⟩
    obtain ⟨m, hm⟩ := q_amb.exists_lb
    let δ_max : Qp := if δ₀.val ≤ m.val then δ₀ else m
    iexists δ_max
    isplitl []; · ipureintro; intro p; have := hm p; dsimp only [δ_max]; split <;> grind
    iintro %δ %hδ
    have hlt₀ : δ.val < δ₀.val := by dsimp only [δ_max] at hδ; split at hδ <;> grind
    have hlt_m : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by
      have := hm p; dsimp only [δ_max] at hδ; split at hδ <;> grind
    icases Hwand $$ %δ %hlt₀ with ⟨%qk_sub, %hsum_sub, Hsub', Hc_sub⟩
    let q_keep : PosFrac := q_amb.subConst δ hlt_m
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt_m
    have hqk_eq : qk_sub = q_keep.step .right := by
      apply PosFrac.add_right_cancel
      rw [← hsum_sub]
      have e := congrArg (PosFrac.step .right) hsum
      rw [PosFrac.add_step, PosFrac.const_step] at e; exact e
    rw [hqk_eq]
    have hhere : q_amb.here = q_keep.here + δ := by
      have e := congrArg PosFrac.here hsum
      rw [PosFrac.add_here, PosFrac.const_here] at e; exact e
    rw [hhere]
    icases (pointsToCell_split q_keep.here δ a .true).mp $$ Htag with ⟨Htag₁, Htag₂⟩
    icases (sized_slice_split q_keep.here δ (a.shift (1 + u₀.sizeof)) (τ₀'.sizeof - u₀.sizeof)).mp $$ Hpad
      with ⟨Hpad₁, Hpad₂⟩
    iexists q_keep
    isplitl []; · ipureintro; exact hsum
    isplitl [Htag₁ Hsub' Hpad₁]
    · iexists u₀, τ₀', h₀; iframe Htag₁ Hsub' Hpad₁; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · dsimp only [LLBC.Val.stripShrLoans, LLBC.Iris.shrValCells]
      rw [LLBC.Val.sizeof_stripShrLoans u₀]; iframe Htag₂ Hc_sub Hpad₂
  | loanShr ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    icases ih $$ Hsub with ⟨%δ_max, %hle, Hwand⟩
    iexists δ_max
    isplitl []
    · ipureintro
      intro p
      have hpos : 0 ≤ (q_o.val.fn p).val := (q_o.val.fn p).property
      have heq_val : (q_amb.val.fn p).val = (q_k.val.fn p).val + (q_o.val.fn p).val := by rw [hq]; rfl
      have := hle p
      grind
    iintro %δ %hδ
    icases Hwand $$ %δ %hδ with ⟨%q_k', %hsum_k, Hsub', Hc⟩
    iexists (q_k' + q_o)
    isplitl []
    · ipureintro
      rw [hq, hsum_k, PosFrac.add_assoc, PosFrac.add_comm (PosFrac.const δ) q_o, ← PosFrac.add_assoc]
    dsimp only [LLBC.Val.stripShrLoans]
    iframe Hc
    iexists q_k', q_o, v_in, fl_in
    iframe Haddr Hsub'
    ipureintro; exact ⟨rfl, rfl, hS, hfl⟩

/-- Uniform carving: carves a positive fraction `δ` of the loan-free `v_llbc.stripShrLoans`
    from `OwnShrPayload q_amb`, retaining `q_keep` (`q_amb = q_keep + PosFrac.const δ`) in
    `OwnShrPayload`. -/
theorem OwnShrPayload.carve {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ∃ (δ : Qp) (q_keep : PosFrac), ⌜q_amb = q_keep + PosFrac.const δ⌝ ∗
        OwnShrPayload L S ρ q_keep a f_bor f_loan v v_llbc hv ∗
        LLBC.Iris.shrValCells δ a v_llbc.stripShrLoans := by
  iintro H
  icases OwnShrPayload.carve_bound $$ H with ⟨%δ_max, %_, Hwand⟩
  have hlt : δ_max.half.val < δ_max.val := by
    have hpos := δ_max.property
    change δ_max.val / 2 < δ_max.val
    grind
  icases Hwand $$ %δ_max.half %hlt with ⟨%q_keep, %hsum, Hkeep, Hc⟩
  iexists δ_max.half, q_keep
  isplitl []; · ipureintro; exact hsum
  iframe Hkeep Hc

end OwnVal

/-! ## Section 4: Pure Structural & Typed Value-to-LLBC Matching (`ValMatchesLLBC`) -/

/-- Agreement between `ShrCtx` and `(Ω, ρ)` for `EvalVal`. -/
def ShrCtxEvalAgree (Ω : State) (ρ : HLLCEnv) (S : ShrCtx) : Prop :=
  ∀ ℓ u_pl hv_s, S ℓ = some (u_pl, hv_s) →
    ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧ LLBCSharp.EvalVal Ω ρ w (some hv_s)

/-- Agreement between `ShrCtx` and `(Ω, ρ)` for `EvalValDefault`. -/
def ShrCtxEvalDefaultAgree (Ω : State) (ρ : HLLCEnv) (S : ShrCtx) : Prop :=
  ∀ ℓ u_pl hv_s, S ℓ = some (u_pl, hv_s) →
    ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧ LLBCSharp.EvalValDefault Ω ρ w (some hv_s)

theorem ShrCtxEvalAgree.toDefault {Ω : State} {ρ : HLLCEnv} {S : ShrCtx}
    (h : ShrCtxEvalAgree Ω ρ S) : ShrCtxEvalDefaultAgree Ω ρ S := fun ℓ u_pl hv_s hS => by
  obtain ⟨w, hfind, heval⟩ := h ℓ u_pl hv_s hS
  exact ⟨w, hfind, EvalVal.toEvalValDefault heval⟩

/-- Whether `v` contains no `.bot`, `.loanMut`, or `.ignored` (so `EvalVal` evaluates it to `some`). -/
def valIsEvaluable : LLBCSharp.Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valIsEvaluable v
  | .pair v₀ v₁ => valIsEvaluable v₀ && valIsEvaluable v₁
  | .bot _ | .loanMut _ _ | .ignored _ => Bool.false

theorem valIsEvaluable_of_canTakeMutBor {v : LLBCSharp.Val} (h : v.canTakeMutBor = Bool.true) :
    valIsEvaluable v = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.canTakeMutBor, valIsEvaluable]

theorem valIsEvaluable_of_canTakeImmBor {v : LLBCSharp.Val} (h : v.canTakeImmBor = Bool.true) :
    valIsEvaluable v = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.canTakeImmBor, valIsEvaluable]

theorem ValLiveAgree.eq_of_valIsEvaluable {v : LLBCSharp.Val} {hv₀ hv₁ : HLLC.Val}
    (heval : valIsEvaluable v = Bool.true) (h : LLBCSharp.ValLiveAgree v hv₀ hv₁) :
    hv₀ = hv₁ := by
  induction h with
  | lit _ _ | rawPtr _ _ _ _ | sym _ _ _ | borrowShr _ _ _ | borrowRes _ _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [valIsEvaluable, Bool.and_eq_true] at heval
    rw [ih₀ heval.1, ih₁ heval.2]
  | left _ _ ih => simp only [valIsEvaluable] at heval; rw [ih heval]
  | right _ _ ih => simp only [valIsEvaluable] at heval; rw [ih heval]
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih heval
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ => simp [valIsEvaluable] at heval

/-- Pure structural/typed correspondence between `v : LLBCSharp.Val`, loan-free `u_pl : LLBC.Val`
    (`u_pl = v_llbc.stripShrLoans`), and `hv : HLLC.Val`, tracking `(L ℓ, S ℓ)` at
    `.loanShr`/`.borrowShr`/`.borrowRes` nodes without holding linear `↦shr` tokens. -/
def ValMatchesLLBC (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv) :
    LLBCSharp.Val → LLBC.Val → HLLC.Val → Prop
  | .lit l, u_pl, hv =>
      u_pl = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l)
  | .rawPtr bi off _, u_pl, hv =>
      u_pl = .rawPtr bi off ∧ hv = .rawPtr bi off
  | .pair v₀ v₁, u_pl, hv =>
      ∃ v_llbc₀ v_llbc₁ hv₀ hv₁,
        u_pl = .pair v_llbc₀ v_llbc₁ ∧ hv = .pair hv₀ hv₁ ∧
        ValMatchesLLBC L S ρ v₀ v_llbc₀ hv₀ ∧ ValMatchesLLBC L S ρ v₁ v_llbc₁ hv₁
  | .left v τ₁, u_pl, hv =>
      ∃ v_llbc₀ τ₁_llbc hv₀,
        u_pl = .left v_llbc₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ hv = .inl hv₀ ∧
        ValMatchesLLBC L S ρ v v_llbc₀ hv₀
  | .right v τ₀, u_pl, hv =>
      ∃ v_llbc₀ τ₀_llbc hv₀,
        u_pl = .right v_llbc₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ hv = .inr hv₀ ∧
        ValMatchesLLBC L S ρ v v_llbc₀ hv₀
  | .bot τ, u_pl, _ =>
      ∃ τ_llbc, u_pl = .bot τ_llbc ∧ τ_llbc.sizeof = τ.sizeof
  | .loanMut ℓ τ, u_pl, _ =>
      ∃ τ_llbc, u_pl = .loanMut (L ℓ) τ_llbc ∧ τ_llbc.sizeof = τ.sizeof
  | .borrowMut ℓ v, u_pl, hv =>
      ∃ v_in_llbc, u_pl = .borrowMut (L ℓ) v_in_llbc ∧ ValMatchesLLBC L S ρ v v_in_llbc hv
  | .loanShr ℓ v, u_pl, hv =>
      S ℓ = some (u_pl, hv) ∧ ValMatchesLLBC L S ρ v u_pl hv
  | .borrowShr ℓ _, u_pl, hv =>
      ∃ u_s, u_pl = .borrowShr (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .borrowRes ℓ _, u_pl, hv =>
      ∃ u_s, u_pl = .borrowRes (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .sym σ τ, u_pl, hv =>
      ρ.lookup? (symVar σ) = some hv ∧ OwnPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof
  | .ignored τ, u_pl, _ =>
      u_pl.isLLBC = Bool.true ∧ u_pl.hasOuterLoan = Bool.false ∧
        u_pl.hasNoLoanShr = Bool.true ∧ u_pl.sizeof = τ.sizeof

namespace ValMatchesLLBC

theorem sizeof_eq {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : ValMatchesLLBC L S ρ v u_pl hv) : u_pl.sizeof = v.sizeof := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => rcases h with ⟨rfl, _⟩; rfl
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨_, _, _, _, rfl, _, h₀, h₁⟩
    simp [LLBC.Val.sizeof, LLBCSharp.Val.sizeof, ih₀ h₀, ih₁ h₁]
  | left _ _ ih | right _ _ ih =>
    rcases h with ⟨_, _, _, rfl, hsz, _, h₀⟩
    simp [LLBC.Val.sizeof, LLBCSharp.Val.sizeof, ih h₀, hsz]
  | bot _ | loanMut _ _ => rcases h with ⟨_, rfl, hsz⟩; exact hsz
  | borrowMut _ _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | loanShr _ _ ih => exact ih h.2
  | borrowShr _ _ | borrowRes _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | sym _ _ => rcases h with ⟨_, _, hsz⟩; exact hsz
  | ignored _ => rcases h with ⟨_, _, _, hsz⟩; exact hsz

theorem isLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : ValMatchesLLBC L S ρ v u_pl hv) : u_pl.isLLBC = Bool.true := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => rcases h with ⟨rfl, _⟩; rfl
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨_, _, _, _, rfl, _, h₀, h₁⟩
    simp [LLBC.Val.isLLBC, ih₀ h₀, ih₁ h₁]
  | left _ _ ih | right _ _ ih =>
    rcases h with ⟨_, _, _, rfl, _, _, h₀⟩; simpa [LLBC.Val.isLLBC] using ih h₀
  | bot _ | loanMut _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | borrowMut _ _ ih => rcases h with ⟨_, rfl, h₀⟩; simpa [LLBC.Val.isLLBC] using ih h₀
  | loanShr _ _ ih => exact ih h.2
  | borrowShr _ _ | borrowRes _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | sym _ _ => rcases h with ⟨_, hp, _⟩; exact hp.to_ownPlainVal.isLLBC
  | ignored _ => rcases h with ⟨hl, _⟩; exact hl

theorem hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : ValMatchesLLBC L S ρ v u_pl hv) : u_pl.hasNoLoanShr = Bool.true := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => rcases h with ⟨rfl, _⟩; rfl
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨_, _, _, _, rfl, _, h₀, h₁⟩
    simp [LLBC.Val.hasNoLoanShr, ih₀ h₀, ih₁ h₁]
  | left _ _ ih | right _ _ ih =>
    rcases h with ⟨_, _, _, rfl, _, _, h₀⟩; simpa [LLBC.Val.hasNoLoanShr] using ih h₀
  | bot _ | loanMut _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | borrowMut _ _ ih => rcases h with ⟨_, rfl, h₀⟩; simpa [LLBC.Val.hasNoLoanShr] using ih h₀
  | loanShr _ _ ih => exact ih h.2
  | borrowShr _ _ | borrowRes _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | sym _ _ => rcases h with ⟨_, hp, _⟩; exact hp.to_ownPlainVal.hasNoLoanShr
  | ignored _ => rcases h with ⟨_, _, hns, _⟩; exact hns

theorem congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (h : ValMatchesLLBC L S ρ₀ v u_pl hv) : ValMatchesLLBC L S ρ₁ v u_pl hv := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact h
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ (fun σ hc => hsym σ (by simp [LLBCSharp.Val.containsSym, hc])) hm₀,
      ih₁ (fun σ hc => hsym σ (by simp [LLBCSharp.Val.containsSym, hc])) hm₁⟩
  | left _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) hm₀⟩
  | right _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) hm₀⟩
  | borrowMut _ _ ih =>
    rcases h with ⟨u₀, rfl, hm₀⟩; exact ⟨u₀, rfl, ih hsym hm₀⟩
  | loanShr _ _ ih =>
    exact ⟨h.1, ih hsym h.2⟩
  | sym σ _ =>
    rcases h with ⟨hlook, hp, hsz⟩
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hp, hsz⟩

theorem congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (h : ValMatchesLLBC L₀ S ρ v u_pl hv) : ValMatchesLLBC L₁ S ρ v u_pl hv := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => exact h
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ (fun ℓ hc => hL ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) hm₀,
      ih₁ (fun ℓ hc => hL ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) hm₁⟩
  | left _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun ℓ hc => hL ℓ (by simpa [LLBCSharp.Val.containsLoan] using hc)) hm₀⟩
  | right _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun ℓ hc => hL ℓ (by simpa [LLBCSharp.Val.containsLoan] using hc)) hm₀⟩
  | loanMut ℓ _ =>
    rcases h with ⟨τ', rfl, hsz⟩
    exact ⟨τ', by rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])], hsz⟩
  | borrowMut ℓ _ ih =>
    rcases h with ⟨u₀, rfl, hm₀⟩
    exact ⟨u₀, by rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])],
      ih (fun ℓ' hc => hL ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) hm₀⟩
  | loanShr _ _ ih =>
    exact ⟨h.1, ih (fun ℓ' hc => hL ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) h.2⟩
  | borrowShr ℓ _ =>
    rcases h with ⟨u_s, rfl, hS⟩
    exact ⟨u_s, by rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])], hS⟩
  | borrowRes ℓ _ =>
    rcases h with ⟨u_s, rfl, hS⟩
    exact ⟨u_s, by rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])], hS⟩

theorem congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBC L S₀ ρ v u_pl hv) : ValMatchesLLBC L S₁ ρ v u_pl hv := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => exact h
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ (fun ℓ hc => hS ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) hm₀,
      ih₁ (fun ℓ hc => hS ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) hm₁⟩
  | left _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun ℓ hc => hS ℓ (by simpa [LLBCSharp.Val.containsLoan] using hc)) hm₀⟩
  | right _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun ℓ hc => hS ℓ (by simpa [LLBCSharp.Val.containsLoan] using hc)) hm₀⟩
  | borrowMut _ _ ih =>
    rcases h with ⟨u₀, rfl, hm₀⟩
    exact ⟨u₀, rfl, ih (fun ℓ' hc => hS ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) hm₀⟩
  | loanShr ℓ _ ih =>
    exact ⟨by rw [← hS ℓ (by simp [LLBCSharp.Val.containsLoan]), h.1],
      ih (fun ℓ' hc => hS ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) h.2⟩
  | borrowShr ℓ _ =>
    rcases h with ⟨u_s, rfl, hS₀⟩
    exact ⟨u_s, rfl, by rw [← hS ℓ (by simp [LLBCSharp.Val.containsLoan]), hS₀]⟩
  | borrowRes ℓ _ =>
    rcases h with ⟨u_s, rfl, hS₀⟩
    exact ⟨u_s, rfl, by rw [← hS ℓ (by simp [LLBCSharp.Val.containsLoan]), hS₀]⟩

theorem congr_LS {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBC L₀ S₀ ρ v u_pl hv) : ValMatchesLLBC L₁ S₁ ρ v u_pl hv :=
  congr_shrCtx hS (congr_loanMap hL h)

theorem evalVal?_det {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val} {hv? : Option HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : LLBCSharp.EvalVal Ω ρ v hv?)
    (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    ∀ hv', hv? = some hv' → hv = hv' := by
  induction heval generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => rcases hm with ⟨_, rfl⟩; intro _ heq; cases heq; rfl
  | sym _ _ => rcases hm with ⟨hlook, _⟩; intro _ heq; rw [hlook] at heq; exact Option.some.inj heq
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    intro _ heq
    cases hv₀? with
    | none => simp [LLBCSharp.pairHLLCOpt] at heq
    | some a =>
      cases hv₁? with
      | none => simp [LLBCSharp.pairHLLCOpt] at heq
      | some b =>
        simp only [LLBCSharp.pairHLLCOpt_some_some, Option.some.injEq] at heq
        subst heq; rw [ih₀ hm₀ a rfl, ih₁ hm₁ b rfl]
  | @left _ _ hv? _ ih =>
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    intro _ heq
    cases hv? with
    | none => simp at heq
    | some a => simp only [Option.map_some, Option.some.injEq] at heq; subst heq; rw [ih hm₀ a rfl]
  | @right _ _ hv? _ ih =>
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    intro _ heq
    cases hv? with
    | none => simp at heq
    | some a => simp only [Option.map_some, Option.some.injEq] at heq; subst heq; rw [ih hm₀ a rfl]
  | borrowMut _ _ ih => rcases hm with ⟨_, _, hm₀⟩; exact ih hm₀
  | loanShr _ _ ih => exact ih hm.2
  | @borrowShr ℓ _ w _ hfind hew | @borrowRes ℓ _ w _ hfind hew =>
    rcases hm with ⟨u_s, _, hSℓ⟩
    intro _ heq
    obtain ⟨w', hfind', hew'⟩ := hS ℓ u_s hv hSℓ
    rw [hfind] at hfind'; cases hfind'
    have hdet := hew'.det hew
    rw [heq] at hdet; exact Option.some.inj hdet
  | bot _ | loanMut _ _ | ignored _ => intro _ heq; cases heq

theorem evalVal_det {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv hv' : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : LLBCSharp.EvalVal Ω ρ v (some hv'))
    (hm : ValMatchesLLBC L S ρ v u_pl hv) : hv = hv' :=
  evalVal?_det hS heval hm hv' rfl

theorem evalVal_exists {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : valIsEvaluable v = Bool.true)
    (hm : ValMatchesLLBC L S ρ v u_pl hv) : LLBCSharp.EvalVal Ω ρ v (some hv) := by
  induction v generalizing u_pl hv with
  | lit l => rcases hm with ⟨_, rfl⟩; exact .lit l
  | rawPtr bi off τ => rcases hm with ⟨_, rfl⟩; exact .rawPtr bi off τ
  | sym σ τ => rcases hm with ⟨hlook, _⟩; rw [← hlook]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    simp only [valIsEvaluable, Bool.and_eq_true] at heval
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    exact .pair (ih₀ heval.1 hm₀) (ih₁ heval.2 hm₁)
  | left _ τ₁ ih =>
    simp only [valIsEvaluable] at heval
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .left τ₁ (ih heval hm₀)
  | right _ τ₀ ih =>
    simp only [valIsEvaluable] at heval
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .right τ₀ (ih heval hm₀)
  | borrowMut ℓ _ ih =>
    simp only [valIsEvaluable] at heval
    rcases hm with ⟨_, _, hm₀⟩
    exact .borrowMut ℓ (ih heval hm₀)
  | loanShr ℓ _ ih =>
    simp only [valIsEvaluable] at heval
    exact .loanShr ℓ (ih heval hm.2)
  | borrowShr ℓ τ =>
    rcases hm with ⟨u_s, _, hSℓ⟩
    obtain ⟨w, hfind, hew⟩ := hS ℓ u_s hv hSℓ
    exact .borrowShr τ hfind hew
  | borrowRes ℓ τ =>
    rcases hm with ⟨u_s, _, hSℓ⟩
    obtain ⟨w, hfind, hew⟩ := hS ℓ u_s hv hSℓ
    exact .borrowRes τ hfind hew
  | bot _ | loanMut _ _ | ignored _ => simp [valIsEvaluable] at heval

theorem evalValDefault?_valLiveAgree {Ω : State} {ρ : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val} {hv? : Option HLLC.Val}
    (hS : ShrCtxEvalDefaultAgree Ω ρ S) (heval : LLBCSharp.EvalValDefault Ω ρ v hv?)
    (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    ∀ hv_def, hv? = some hv_def → LLBCSharp.ValLiveAgree v hv hv_def := by
  induction heval generalizing u_pl hv with
  | lit l => rcases hm with ⟨_, rfl⟩; intro _ heq; cases heq; exact .lit l _
  | rawPtr bi off τ => rcases hm with ⟨_, rfl⟩; intro _ heq; cases heq; exact .rawPtr bi off τ _
  | sym σ τ => rcases hm with ⟨hlook, _⟩; intro _ heq; rw [hlook] at heq; cases heq; exact .sym σ τ _
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    intro _ heq
    cases hv₀? with
    | none => simp [LLBCSharp.pairHLLCOpt] at heq
    | some a =>
      cases hv₁? with
      | none => simp [LLBCSharp.pairHLLCOpt] at heq
      | some b =>
        simp only [LLBCSharp.pairHLLCOpt_some_some, Option.some.injEq] at heq
        subst heq; exact .pair (ih₀ hm₀ a rfl) (ih₁ hm₁ b rfl)
  | @left _ τ₁ hv? _ ih =>
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    intro _ heq
    cases hv? with
    | none => simp at heq
    | some a => simp only [Option.map_some, Option.some.injEq] at heq; subst heq; exact .left τ₁ (ih hm₀ a rfl)
  | @right _ τ₀ hv? _ ih =>
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    intro _ heq
    cases hv? with
    | none => simp at heq
    | some a => simp only [Option.map_some, Option.some.injEq] at heq; subst heq; exact .right τ₀ (ih hm₀ a rfl)
  | borrowMut ℓ _ ih =>
    rcases hm with ⟨_, _, hm₀⟩
    intro hd heq; exact .borrowMut ℓ (ih hm₀ hd heq)
  | loanShr ℓ _ ih =>
    intro hd heq; exact .loanShr ℓ (ih hm.2 hd heq)
  | @borrowShr ℓ τ w _ hfind hew =>
    rcases hm with ⟨u_s, _, hSℓ⟩
    intro _ heq
    obtain ⟨w', hfind', hew'⟩ := hS ℓ u_s hv hSℓ
    rw [hfind] at hfind'; cases hfind'
    have hdet := hew'.det hew; rw [heq] at hdet; cases hdet; exact .borrowShr ℓ τ _
  | @borrowRes ℓ τ w _ hfind hew =>
    rcases hm with ⟨u_s, _, hSℓ⟩
    intro _ heq
    obtain ⟨w', hfind', hew'⟩ := hS ℓ u_s hv hSℓ
    rw [hfind] at hfind'; cases hfind'
    have hdet := hew'.det hew; rw [heq] at hdet; cases hdet; exact .borrowRes ℓ τ _
  | bot τ => intro _ _; exact .bot τ _ _
  | loanMut ℓ τ => intro _ _; exact .loanMut ℓ τ _ _
  | ignored τ => intro _ _; exact .ignored τ _ _

theorem evalValDefault_valLiveAgree {Ω : State} {ρ : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv hv_def : HLLC.Val}
    (hS : ShrCtxEvalDefaultAgree Ω ρ S) (heval : LLBCSharp.EvalValDefault Ω ρ v (some hv_def))
    (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    LLBCSharp.ValLiveAgree v hv hv_def :=
  evalValDefault?_valLiveAgree hS heval hm hv_def rfl

theorem lookup {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v u : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val} {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u) (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    ∃ u_sub hu,
      u_pl.lookup (stripShrValHole vh) = some u_sub ∧
      hllcValLookup? hv vh = some hu ∧
      ValMatchesLLBC L S ρ u u_sub hu := by
  induction vh generalizing u with
  | here =>
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook
    exact ⟨u_pl, hv, rfl, rfl, hm⟩
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i u₀ v₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hp
      rcases hpm with ⟨u₀_llbc, _, hu₀, _, rfl, rfl, hm₀, _⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [hllcValLookup?, hhl], hm₀⟩
    · rename_i v₀ u₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hp
      rcases hpm with ⟨_, u₁_llbc, _, hu₁, rfl, rfl, _, hm₁⟩
      exact ⟨u₁_llbc, hu₁,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [hllcValLookup?, hhl], hm₁⟩
    · rename_i u₀ τ₁ hl; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hl
      rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [hllcValLookup?, hhl], hm₀⟩
    · rename_i u₀ τ₀ hr; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hr
      rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [hllcValLookup?, hhl], hm₀⟩
    · rename_i ℓ u₀ hb; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hb
      rcases hpm with ⟨u₀_llbc, rfl, hm₀⟩
      exact ⟨u₀_llbc, hp_hv,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [hllcValLookup?, hhl], hm₀⟩
    · rename_i ℓ u₀ hs; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hs
      exact ⟨p_llbc, hp_hv, by simpa [stripShrValHole] using hpl,
        by simp [hllcValLookup?, hhl], hpm.2⟩

theorem update {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v u w v' : LLBCSharp.Val} {u_pl w_llbc : LLBC.Val} {hv hw : HLLC.Val}
    {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hm : ValMatchesLLBC L S ρ v u_pl hv) (hmw : ValMatchesLLBC L S ρ w w_llbc hw) :
    ∃ u_pl' hv',
      u_pl.update (toLLBCValHole vh) w_llbc = some u_pl' ∧
      hllcValUpdate? hv vh hw = some hv' ∧
      ValMatchesLLBC L S ρ v' u_pl' hv' := by
  induction vh generalizing u w w_llbc hw v' with
  | here =>
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd
    exact ⟨w_llbc, hw, rfl, rfl, hmw⟩
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.ValHole.insideSharedValue] at hnotShr
    · have hns₀ : vh.insideSharedValue = Bool.false := by
        simpa [LLBCSharp.ValStep.isShared] using hnotShr
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ v₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hp hm
      rw [stripShrValHole_eq_toLLBCValHole_of_not_insideSharedValue hns₀] at hpl
      rcases hpm with ⟨u₀_llbc, v₁_llbc, hu₀, hv₁, rfl, rfl, _, hm₁⟩
      simp only [LLBCSharp.Val.update, hp] at hupd
      obtain ⟨u_pl', hv', hvu, hhu, hm'⟩ :=
        ih hp hupd hns₀ ⟨w_llbc, v₁_llbc, hw, hv₁, rfl, rfl, hmw, hm₁⟩
      exact ⟨u_pl', hv', by simp [LLBC.Val.update, toLLBCValStep, hpl, hvu],
        by simpa [hllcValUpdate?, hhl] using hhu, hm'⟩
    · have hns₀ : vh.insideSharedValue = Bool.false := by
        simpa [LLBCSharp.ValStep.isShared] using hnotShr
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ u₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hp hm
      rw [stripShrValHole_eq_toLLBCValHole_of_not_insideSharedValue hns₀] at hpl
      rcases hpm with ⟨v₀_llbc, u₁_llbc, hv₀, hu₁, rfl, rfl, hm₀, _⟩
      simp only [LLBCSharp.Val.update, hp] at hupd
      obtain ⟨u_pl', hv', hvu, hhu, hm'⟩ :=
        ih hp hupd hns₀ ⟨v₀_llbc, w_llbc, hv₀, hw, rfl, rfl, hm₀, hmw⟩
      exact ⟨u_pl', hv', by simp [LLBC.Val.update, toLLBCValStep, hpl, hvu],
        by simpa [hllcValUpdate?, hhl] using hhu, hm'⟩
    · have hns₀ : vh.insideSharedValue = Bool.false := by
        simpa [LLBCSharp.ValStep.isShared] using hnotShr
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₁ hl; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hl hm
      rw [stripShrValHole_eq_toLLBCValHole_of_not_insideSharedValue hns₀] at hpl
      rcases hpm with ⟨u₀_llbc, τ₁', hu₀, rfl, hsz, rfl, _⟩
      simp only [LLBCSharp.Val.update, hl] at hupd
      obtain ⟨u_pl', hv', hvu, hhu, hm'⟩ :=
        ih hl hupd hns₀ ⟨w_llbc, τ₁', hw, rfl, hsz, rfl, hmw⟩
      exact ⟨u_pl', hv', by simp [LLBC.Val.update, toLLBCValStep, hpl, hvu],
        by simpa [hllcValUpdate?, hhl] using hhu, hm'⟩
    · have hns₀ : vh.insideSharedValue = Bool.false := by
        simpa [LLBCSharp.ValStep.isShared] using hnotShr
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₀ hr; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hr hm
      rw [stripShrValHole_eq_toLLBCValHole_of_not_insideSharedValue hns₀] at hpl
      rcases hpm with ⟨u₀_llbc, τ₀', hu₀, rfl, hsz, rfl, _⟩
      simp only [LLBCSharp.Val.update, hr] at hupd
      obtain ⟨u_pl', hv', hvu, hhu, hm'⟩ :=
        ih hr hupd hns₀ ⟨w_llbc, τ₀', hw, rfl, hsz, rfl, hmw⟩
      exact ⟨u_pl', hv', by simp [LLBC.Val.update, toLLBCValStep, hpl, hvu],
        by simpa [hllcValUpdate?, hhl] using hhu, hm'⟩
    · have hns₀ : vh.insideSharedValue = Bool.false := by
        simpa [LLBCSharp.ValStep.isShared] using hnotShr
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ u₀ hb; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hb hm
      rw [stripShrValHole_eq_toLLBCValHole_of_not_insideSharedValue hns₀] at hpl
      rcases hpm with ⟨u₀_llbc, rfl, _⟩
      simp only [LLBCSharp.Val.update, hb] at hupd
      obtain ⟨u_pl', hv', hvu, hhu, hm'⟩ :=
        ih hb hupd hns₀ ⟨w_llbc, rfl, hmw⟩
      exact ⟨u_pl', hv', by simp [LLBC.Val.update, toLLBCValStep, hpl, hvu],
        by simpa [hllcValUpdate?, hhl] using hhu, hm'⟩
    · simp [LLBCSharp.ValStep.isShared] at hnotShr

/-- Pure hole replacement preserving `(u_pl, hv)` across arbitrary `vh` (even inside `.loanShr`!),
    used for wrapping or unwrapping `.loanShr` in-place. -/
theorem update_preserve {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v u w v' : LLBCSharp.Val} {u_pl u_sub : LLBC.Val} {hv hu : HLLC.Val}
    {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hpl_look : u_pl.lookup (stripShrValHole vh) = some u_sub)
    (hh_look : hllcValLookup? hv vh = some hu)
    (hm : ValMatchesLLBC L S ρ v u_pl hv) (hmw : ValMatchesLLBC L S ρ w u_sub hu) :
    ValMatchesLLBC L S ρ v' u_pl hv := by
  induction vh generalizing u w u_sub hu v' with
  | here =>
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd
    simp only [stripShrValHole, LLBC.Val.lookup, Option.some.injEq] at hpl_look; subst hpl_look
    simp only [hllcValLookup?, Option.some.injEq] at hh_look; subst hh_look
    exact hmw
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i u₀ v₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hp hm
      rcases hpm with ⟨u₀_llbc, v₁_llbc, hu₀, hv₁, rfl, rfl, _, hm₁⟩
      simp only [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl, Option.some.injEq] at hpl_look
      subst hpl_look
      simp only [hllcValLookup?, hhl, Option.some.injEq] at hh_look; subst hh_look
      simp only [LLBCSharp.Val.update, hp] at hupd
      exact ih hp hupd hpl hhl ⟨u₀_llbc, v₁_llbc, hu₀, hv₁, rfl, rfl, hmw, hm₁⟩
    · rename_i v₀ u₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hp hm
      rcases hpm with ⟨v₀_llbc, u₁_llbc, hv₀, hu₁, rfl, rfl, hm₀, _⟩
      simp only [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl, Option.some.injEq] at hpl_look
      subst hpl_look
      simp only [hllcValLookup?, hhl, Option.some.injEq] at hh_look; subst hh_look
      simp only [LLBCSharp.Val.update, hp] at hupd
      exact ih hp hupd hpl hhl ⟨v₀_llbc, u₁_llbc, hv₀, hu₁, rfl, rfl, hm₀, hmw⟩
    · rename_i u₀ τ₁ hl; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hl hm
      rcases hpm with ⟨u₀_llbc, τ₁', hu₀, rfl, hsz, rfl, _⟩
      simp only [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl, Option.some.injEq] at hpl_look
      subst hpl_look
      simp only [hllcValLookup?, hhl, Option.some.injEq] at hh_look; subst hh_look
      simp only [LLBCSharp.Val.update, hl] at hupd
      exact ih hl hupd hpl hhl ⟨u₀_llbc, τ₁', hu₀, rfl, hsz, rfl, hmw⟩
    · rename_i u₀ τ₀ hr; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hr hm
      rcases hpm with ⟨u₀_llbc, τ₀', hu₀, rfl, hsz, rfl, _⟩
      simp only [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl, Option.some.injEq] at hpl_look
      subst hpl_look
      simp only [hllcValLookup?, hhl, Option.some.injEq] at hh_look; subst hh_look
      simp only [LLBCSharp.Val.update, hr] at hupd
      exact ih hr hupd hpl hhl ⟨u₀_llbc, τ₀', hu₀, rfl, hsz, rfl, hmw⟩
    · rename_i ℓ u₀ hb; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hb hm
      rcases hpm with ⟨u₀_llbc, rfl, _⟩
      simp only [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl, Option.some.injEq] at hpl_look
      subst hpl_look
      simp only [hllcValLookup?] at hh_look; rw [hhl] at hh_look; cases hh_look
      simp only [LLBCSharp.Val.update, hb] at hupd
      exact ih hb hupd hpl hhl ⟨u₀_llbc, rfl, hmw⟩
    · rename_i ℓ u₀ hs; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := lookup hs hm
      simp only [stripShrValHole] at hpl_look; rw [hpl] at hpl_look; cases hpl_look
      simp only [hllcValLookup?] at hh_look; rw [hhl] at hh_look; cases hh_look
      simp only [LLBCSharp.Val.update, hs] at hupd
      exact ih hs hupd hpl hhl ⟨hpm.1, hmw⟩

/-- Wrapping any sub-value `u` at `vh` into `.loanShr ℓ_new u` preserves `ValMatchesLLBC` at the
    same `(u_pl, hv)` once `S' ℓ_new = some (u_sub, hu)`. -/
theorem update_wrap_loanShr {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : HLLCEnv}
    {v u v' : LLBCSharp.Val} {u_pl u_sub : LLBC.Val} {hv hu : HLLC.Val}
    {vh : LLBCSharp.ValHole} {ℓ_new : LLBCSharp.Loan}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_new u) = some v')
    (hpl_look : u_pl.lookup (stripShrValHole vh) = some u_sub)
    (hh_look : hllcValLookup? hv vh = some hu)
    (hS_new : S' ℓ_new = some (u_sub, hu))
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ = L' ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S ℓ = S' ℓ)
    (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    ValMatchesLLBC L' S' ρ v' u_pl hv := by
  have hm' : ValMatchesLLBC L' S' ρ v u_pl hv := congr_LS hL hS hm
  obtain ⟨u_sub', hu', hpl', hhl', hmu⟩ := lookup hlook hm'
  rw [hpl_look] at hpl'; cases hpl'
  rw [hh_look] at hhl'; cases hhl'
  exact update_preserve hlook hupd hpl_look hh_look hm' ⟨hS_new, hmu⟩

/-- Unwrapping any `.loanShr ℓ_in w` at `vh` to `w` preserves `ValMatchesLLBC` at `(u_pl, hv)`. -/
theorem update_unwrap_loanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v w v' : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} {ℓ_in : LLBCSharp.Loan}
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (hm : ValMatchesLLBC L S ρ v u_pl hv) :
    ValMatchesLLBC L S ρ v' u_pl hv := by
  obtain ⟨u_sub, hu, hpl_look, hh_look, hmu⟩ := lookup hlook hm
  exact update_preserve hlook hupd hpl_look hh_look hm hmu.2

/-- Looking up `v.findSharedLoan? ℓ = some v_shr` inside `ValMatchesLLBC L S ρ v u_pl hv`
    extracts `S ℓ = some (u_shr, hv_shr)` with `u_shr.hasNoLoanShr = Bool.true` and
    `ValMatchesLLBC L S ρ v_shr u_shr hv_shr`. -/
theorem findSharedLoan? {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v v_shr : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val} {ℓ : LLBCSharp.Loan}
    (hm : ValMatchesLLBC L S ρ v u_pl hv) (hfind : v.findSharedLoan? ℓ = some v_shr) :
    ∃ u_shr hv_shr, S ℓ = some (u_shr, hv_shr) ∧
      u_shr.hasNoLoanShr = Bool.true ∧ ValMatchesLLBC L S ρ v_shr u_shr hv_shr := by
  induction v generalizing u_pl hv with
  | loanShr ℓ₀ w ih =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hfind
    split at hfind
    · rename_i hbeq
      simp only [beq_iff_eq] at hbeq; subst hbeq
      cases hfind
      exact ⟨u_pl, hv, hm.1, hm.2.hasNoLoanShr, hm.2⟩
    · exact ih hm.2 hfind
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    simp only [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfind
    cases hf₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [hf₀] at hfind; cases hfind; exact ih₀ hm₀ hf₀
    | none => rw [hf₀] at hfind; exact ih₁ hm₁ hfind
  | left _ _ ih | right _ _ ih =>
    rcases hm with ⟨u₀, _, h₀, rfl, _, rfl, hm₀⟩
    exact ih hm₀ (by simpa [LLBCSharp.Val.findSharedLoan?] using hfind)
  | borrowMut _ _ ih =>
    rcases hm with ⟨u₀, rfl, hm₀⟩
    exact ih hm₀ (by simpa [LLBCSharp.Val.findSharedLoan?] using hfind)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [LLBCSharp.Val.findSharedLoan?] at hfind

theorem to_ownValLoanFrac_of_noBorrowShrRes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : ValMatchesLLBC L S ρ v u_pl hv)
    (hnoShr : valHasNoLoanShr v = Bool.true)
    (hno : ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) :
    ⊢@{IProp GF} OwnValLoanFrac L S ρ FracMap.empty FracMap.empty v u_pl hv := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ =>
    rcases h with ⟨rfl, rfl⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [valHasNoLoanShr, Bool.and_eq_true] at hnoShr
    rcases h with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    have hno₀ : ∀ ℓ, valContainsBorrowShrRes ℓ _ = Bool.false := fun ℓ => by
      have := hno ℓ; simp only [valContainsBorrowShrRes, Bool.or_eq_false_iff] at this; exact this.1
    have hno₁ : ∀ ℓ, valContainsBorrowShrRes ℓ _ = Bool.false := fun ℓ => by
      have := hno ℓ; simp only [valContainsBorrowShrRes, Bool.or_eq_false_iff] at this; exact this.2
    dsimp only [OwnValLoanFrac]
    iexists u₀, u₁, h₀, h₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
    isplit; · ipureintro; exact ⟨rfl, rfl, by simp, by simp⟩
    isplitl []; · iapply (ih₀ hm₀ hnoShr.1 hno₀)
    · iapply (ih₁ hm₁ hnoShr.2 hno₁)
  | left _ _ ih | right _ _ ih =>
    simp only [valHasNoLoanShr] at hnoShr
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    dsimp only [OwnValLoanFrac]; iexists u₀, τ', h₀
    isplit; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    · iapply (ih hm₀ hnoShr (fun ℓ => by simpa [valContainsBorrowShrRes] using hno ℓ))
  | bot _ | loanMut _ _ =>
    rcases h with ⟨τ', rfl, hsz⟩
    dsimp only [OwnValLoanFrac]; iexists τ'; ipureintro; exact ⟨rfl, hsz, rfl, rfl⟩
  | borrowMut _ _ ih =>
    simp only [valHasNoLoanShr] at hnoShr
    rcases h with ⟨u₀, rfl, hm₀⟩
    dsimp only [OwnValLoanFrac]; iexists u₀
    isplit; · ipureintro; rfl
    · iapply (ih hm₀ hnoShr (fun ℓ => by simpa [valContainsBorrowShrRes] using hno ℓ))
  | loanShr _ _ _ => simp [valHasNoLoanShr] at hnoShr
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    have := hno ℓ; simp [valContainsBorrowShrRes] at this
  | sym _ _ =>
    rcases h with ⟨hlook, hp, hsz⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨hlook, hp, hsz, rfl, rfl⟩
  | ignored _ =>
    rcases h with ⟨hl, ho, hns, hsz⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨hl, ho, hns, hsz, rfl, rfl⟩

theorem to_ownValFrac_of_noBorrowShrRes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (h : ValMatchesLLBC L S ρ v u_pl hv)
    (hnoShr : valHasNoLoanShr v = Bool.true)
    (hno : ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) :
    ⊢@{IProp GF} OwnValFrac L S ρ FracMap.empty v u_pl hv := by
  unfold OwnValFrac; iexists FracMap.empty
  exact to_ownValLoanFrac_of_noBorrowShrRes h hnoShr hno

end ValMatchesLLBC

/-! ## Section 5: Structural, Congruence, Evaluation, Copy, and Hole-Carving Lemmas -/

@[simp] theorem toLLBCValHole_insideSharedValue (vh : LLBCSharp.ValHole) :
    (toLLBCValHole vh).insideSharedValue = vh.insideSharedValue := by
  induction vh with
  | here => rfl
  | step vh δ ih =>
    cases δ <;> simp [toLLBCValHole, toLLBCValStep,
      LLBC.ValHole.insideSharedValue, LLBCSharp.ValHole.insideSharedValue,
      LLBC.ValStep.isShared, LLBCSharp.ValStep.isShared, ih]

theorem valHole_split_first_loanShr {vh : LLBCSharp.ValHole}
    (hin : vh.insideSharedValue = Bool.true) :
    ∃ (vh_top vh_sub : LLBCSharp.ValHole),
      vh_top.insideSharedValue = Bool.false ∧
      vh = (LLBCSharp.ValHole.step vh_top .loanShr).append vh_sub := by
  induction vh with
  | here => simp [LLBCSharp.ValHole.insideSharedValue] at hin
  | step vh₀ δ ih =>
    cases h₀ : vh₀.insideSharedValue with
    | true =>
      obtain ⟨vh_top, vh_sub₀, hns, heq⟩ := ih h₀
      exact ⟨vh_top, LLBCSharp.ValHole.step vh_sub₀ δ, hns, by rw [heq, LLBCSharp.ValHole.append]⟩
    | false =>
      simp only [LLBCSharp.ValHole.insideSharedValue, h₀, Bool.or_false] at hin
      cases δ <;> simp [LLBCSharp.ValStep.isShared] at hin
      exact ⟨vh₀, LLBCSharp.ValHole.here, h₀, rfl⟩

theorem val_lookup_append {v u : LLBCSharp.Val} {vh₁ : LLBCSharp.ValHole}
    (hlook : v.lookup vh₁ = some u) (vh₂ : LLBCSharp.ValHole) :
    v.lookup (vh₁.append vh₂) = u.lookup vh₂ := by
  induction vh₂ with
  | here => exact hlook
  | step vh₂ δ ih =>
    cases δ <;> simp [LLBCSharp.ValHole.append, LLBCSharp.Val.lookup, ih]

theorem val_lookup_append_none {v : LLBCSharp.Val} {vh₁ : LLBCSharp.ValHole}
    (hlook : v.lookup vh₁ = none) (vh₂ : LLBCSharp.ValHole) :
    v.lookup (vh₁.append vh₂) = none := by
  induction vh₂ with
  | here => exact hlook
  | step vh₂ δ ih =>
    cases δ <;> simp [LLBCSharp.ValHole.append, LLBCSharp.Val.lookup, ih]

theorem val_update_append {v u u' w : LLBCSharp.Val} {vh₁ vh₂ : LLBCSharp.ValHole}
    (hlook : v.lookup vh₁ = some u) (hupd_sub : u.update vh₂ w = some u') :
    v.update (vh₁.append vh₂) w = v.update vh₁ u' := by
  induction vh₂ generalizing w u' with
  | here =>
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd_sub; subst hupd_sub; rfl
  | step vh₂ δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.update] at hupd_sub <;>
      simp only [LLBCSharp.ValHole.append, LLBCSharp.Val.update, val_lookup_append hlook vh₂] <;>
      split at hupd_sub <;> try contradiction
    all_goals exact ih hupd_sub

theorem val_update_append_inv {v v' u w : LLBCSharp.Val} {vh₁ vh₂ : LLBCSharp.ValHole}
    (hlook : v.lookup vh₁ = some u) (hupd : v.update (vh₁.append vh₂) w = some v') :
    ∃ u', u.update vh₂ w = some u' ∧ v.update vh₁ u' = some v' := by
  induction vh₂ generalizing w v' with
  | here => exact ⟨w, rfl, hupd⟩
  | step vh₂ δ ih =>
    cases δ <;>
      simp only [LLBCSharp.ValHole.append, LLBCSharp.Val.update, val_lookup_append hlook vh₂] at hupd <;>
      simp only [LLBCSharp.Val.update] <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem val_update_self_of_lookup {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u) :
    v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; rfl
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> simp only [LLBCSharp.Val.update] <;>
      split at hlook <;> try contradiction
    all_goals rename_i hm; cases hlook; exact ih hm

theorem llbc_lookup_append {v u : LLBC.Val} {vh₁ : LLBC.ValHole}
    (hlook : v.lookup vh₁ = some u) (vh₂ : LLBC.ValHole) :
    v.lookup (vh₁.append vh₂) = u.lookup vh₂ := by
  induction vh₂ with
  | here => exact hlook
  | step vh₂ δ ih =>
    cases δ <;> simp [LLBC.ValHole.append, LLBC.Val.lookup, ih]

theorem llbc_update_append {v u u' w : LLBC.Val} {vh₁ vh₂ : LLBC.ValHole}
    (hlook : v.lookup vh₁ = some u) (hupd_sub : u.update vh₂ w = some u') :
    v.update (vh₁.append vh₂) w = v.update vh₁ u' := by
  induction vh₂ generalizing w u' with
  | here =>
    simp only [LLBC.Val.update, Option.some.injEq] at hupd_sub; subst hupd_sub; rfl
  | step vh₂ δ ih =>
    cases δ <;> simp only [LLBC.Val.update] at hupd_sub <;>
      simp only [LLBC.ValHole.append, LLBC.Val.update, llbc_lookup_append hlook vh₂] <;>
      split at hupd_sub <;> try contradiction
    all_goals exact ih hupd_sub

theorem llbc_update_self_of_lookup {v u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v.lookup vh = some u) :
    v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook; rfl
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> simp only [LLBC.Val.update] <;>
      split at hlook <;> try contradiction
    all_goals rename_i hm; cases hlook; exact ih hm

theorem llbc_update_sizeof_eq {v u w v' : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hsz : w.sizeof = u.sizeof) :
    v'.sizeof = v.sizeof := by
  induction vh generalizing u w v' with
  | here =>
    simp only [LLBC.Val.lookup, Option.some.injEq] at hlook; subst hlook
    simp only [LLBC.Val.update, Option.some.injEq] at hupd; subst hupd
    exact hsz
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> simp only [LLBC.Val.update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hm; cases hlook; rw [hm] at hupd
      exact ih hm hupd (by simp [LLBC.Val.sizeof, hsz])

theorem hllcValLookup?_append {hv hu : HLLC.Val} {vh₁ : LLBCSharp.ValHole}
    (hlook : hllcValLookup? hv vh₁ = some hu) (vh₂ : LLBCSharp.ValHole) :
    hllcValLookup? hv (vh₁.append vh₂) = hllcValLookup? hu vh₂ := by
  induction vh₂ with
  | here => exact hlook
  | step vh₂ δ ih =>
    cases δ <;> simp [LLBCSharp.ValHole.append, hllcValLookup?, ih]

theorem val_lookup_containsLoan {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {ℓ : LLBCSharp.Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i hp; cases hlook; exact ih hp (by simp [LLBCSharp.Val.containsLoan, hc])
    · rename_i hp; cases hlook; exact ih hp (by simp [LLBCSharp.Val.containsLoan, hc])
    · rename_i hl; cases hlook; exact ih hl (by simpa [LLBCSharp.Val.containsLoan] using hc)
    · rename_i hr; cases hlook; exact ih hr (by simpa [LLBCSharp.Val.containsLoan] using hc)
    · rename_i hb; cases hlook; exact ih hb (by simp [LLBCSharp.Val.containsLoan, hc])
    · rename_i hs; cases hlook; exact ih hs (by simp [LLBCSharp.Val.containsLoan, hc])

theorem val_lookup_containsSym {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {σ : SymId}
    (hlook : v.lookup vh = some u) (hc : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i hp; cases hlook; exact ih hp (by simp [LLBCSharp.Val.containsSym, hc])
    · rename_i hp; cases hlook; exact ih hp (by simp [LLBCSharp.Val.containsSym, hc])
    · rename_i hl; cases hlook; exact ih hl (by simpa [LLBCSharp.Val.containsSym] using hc)
    · rename_i hr; cases hlook; exact ih hr (by simpa [LLBCSharp.Val.containsSym] using hc)
    · rename_i hb; cases hlook; exact ih hb (by simpa [LLBCSharp.Val.containsSym] using hc)
    · rename_i hs; cases hlook; exact ih hs (by simpa [LLBCSharp.Val.containsSym] using hc)

/-- Number of occurrences of `loan^s ℓ _` anywhere in `v`. -/
abbrev valCountLoanShr : LLBCSharp.Loan → LLBCSharp.Val → Nat :=
  LLBCSharp.Val.countLoanShr

theorem val_countLoanShr_pos_iff {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} :
    v.containsLoanShr ℓ = Bool.true ↔ 1 ≤ v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' w ih =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true]
    by_cases hEq : (ℓ == ℓ') = Bool.true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq
      simp [hEq, ih]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true, ih₀, ih₁]
    omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr]

theorem val_lookup_countLoanShr_le {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {ℓ : LLBCSharp.Loan}
    (hlook : v.lookup vh = some u) :
    u.countLoanShr ℓ ≤ v.countLoanShr ℓ := by
  induction vh generalizing u with
  | here => simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact Nat.le_refl _
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i hp; cases hlook; have := ih hp; simp only [LLBCSharp.Val.countLoanShr] at this ⊢; omega
    · rename_i hp; cases hlook; have := ih hp; simp only [LLBCSharp.Val.countLoanShr] at this ⊢; omega
    · rename_i hl; cases hlook; simpa only [LLBCSharp.Val.countLoanShr] using ih hl
    · rename_i hr; cases hlook; simpa only [LLBCSharp.Val.countLoanShr] using ih hr
    · rename_i hb; cases hlook; simpa only [LLBCSharp.Val.countLoanShr] using ih hb
    · rename_i hs; cases hlook; have := ih hs; simp only [LLBCSharp.Val.countLoanShr] at this ⊢; omega

section OwnValLemmas

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-! ### `ValMatchesLLBC` Extraction -/

theorem OwnShrPayload.valMatchesLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜ValMatchesLLBC L S ρ v v_llbc.stripShrLoans hv⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%hp, _⟩; rcases hp with ⟨rfl, rfl, _⟩; ipureintro; exact ⟨rfl, rfl⟩
  | bot _ | loanMut _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%τ', %hp, _⟩; rcases hp with ⟨rfl, hsz, _⟩; ipureintro; exact ⟨τ', rfl, hsz⟩
  | sym _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hlook, %hp, %hsz, _⟩, _⟩
    ipureintro; rw [hp.to_ownPlainVal.stripShrLoans]; exact ⟨hlook, hp, hsz⟩
  | ignored _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hl, %ho, %hns, %hsz, _⟩, _⟩
    ipureintro; rw [LLBC.Val.stripShrLoans_eq_self hns]; exact ⟨hl, ho, hns, hsz⟩
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, _⟩
    rcases hp with ⟨rfl, hS, rfl, _⟩; ipureintro; exact ⟨u_pl, rfl, hS⟩
  | borrowMut ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %v_in, %heq, _, _, Hsub⟩; subst heq
    icases ih $$ Hsub with %hm
    ipureintro; exact ⟨v_in.stripShrLoans, rfl, hm⟩
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, _⟩
    icases ih₀ $$ H₀ with %hm₀
    icases ih₁ $$ H₁ with %hm₁
    ipureintro; exact ⟨u₀.stripShrLoans, u₁.stripShrLoans, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
  | left _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, _, Hsub, _⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with %hm₀
    ipureintro; exact ⟨u₀.stripShrLoans, τ₁', h₀, rfl, hsz, rfl, hm₀⟩
  | right _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, _, Hsub, _⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with %hm₀
    ipureintro; exact ⟨u₀.stripShrLoans, τ₀', h₀, rfl, hsz, rfl, hm₀⟩
  | loanShr ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, _, Hsub⟩
    rcases hp with ⟨_, rfl, hS, _⟩
    icases ih $$ Hsub with %hm
    ipureintro; exact ⟨hS, hm⟩

theorem OwnValLoanFrac.valMatchesLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜ValMatchesLLBC L S ρ v v_llbc.stripShrLoans hv⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, rfl, _⟩; ipureintro; exact ⟨rfl, rfl⟩
  | bot _ | loanMut _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%τ', %heq, %hsz, _⟩; subst heq; ipureintro; exact ⟨τ', rfl, hsz⟩
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hlook, %hp, %hsz, _⟩
    ipureintro; rw [hp.to_ownPlainVal.stripShrLoans]; exact ⟨hlook, hp, hsz⟩
  | ignored _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hl, %ho, %hns, %hsz, _⟩
    ipureintro; rw [LLBC.Val.stripShrLoans_eq_self hns]; exact ⟨hl, ho, hns, hsz⟩
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, _⟩
    rcases hp with ⟨rfl, hS, rfl, _⟩; ipureintro; exact ⟨u_pl, rfl, hS⟩
  | borrowMut ℓ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %heq, Hsub⟩; subst heq
    icases ih $$ Hsub with %hm
    ipureintro; exact ⟨v_in.stripShrLoans, rfl, hm⟩
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, _⟩
    icases ih₀ $$ H₀ with %hm₀
    icases ih₁ $$ H₁ with %hm₁
    ipureintro; exact ⟨u₀.stripShrLoans, u₁.stripShrLoans, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
  | left _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with %hm₀
    ipureintro; exact ⟨u₀.stripShrLoans, τ₁', h₀, rfl, hsz, rfl, hm₀⟩
  | right _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with %hm₀
    ipureintro; exact ⟨u₀.stripShrLoans, τ₀', h₀, rfl, hsz, rfl, hm₀⟩
  | loanShr ℓ _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, _, Hsub⟩
    rcases hp with ⟨_, rfl, hS, _⟩
    icases OwnShrPayload.valMatchesLLBC $$ Hsub with %hm
    ipureintro; exact ⟨hS, hm⟩

theorem OwnValFrac.valMatchesLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜ValMatchesLLBC L S ρ v v_llbc.stripShrLoans hv⌝ := by
  unfold OwnValFrac
  iintro ⟨%f_loan, H⟩
  iapply OwnValLoanFrac.valMatchesLLBC $$ H

theorem OwnVal.valMatchesLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢
      ⌜ValMatchesLLBC L S ρ v v_llbc.stripShrLoans hv⌝ := by
  unfold OwnVal
  iintro ⟨%f, H⟩
  iapply OwnValFrac.valMatchesLLBC $$ H

theorem OwnValLoanFrac.findSharedLoan?_valMatchesLLBC
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v v_shr : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ℓ : LLBCSharp.Loan} (hfind : v.findSharedLoan? ℓ = some v_shr) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBC L S ρ v_shr u_pl hv_s⌝ := by
  iintro H
  icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro; exact hm.findSharedLoan? hfind

theorem OwnValFrac.findSharedLoan?_valMatchesLLBC
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v v_shr : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ℓ : LLBCSharp.Loan} (hfind : v.findSharedLoan? ℓ = some v_shr) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBC L S ρ v_shr u_pl hv_s⌝ := by
  unfold OwnValFrac; iintro ⟨%f_loan, H⟩
  iapply (OwnValLoanFrac.findSharedLoan?_valMatchesLLBC hfind) $$ H

/-! ### Pure `LLBC.Val` Structural & Size Lemmas -/

theorem OwnShrPayload.sizeof_eq {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.sizeof = v.sizeof⌝ := by
  iintro H
  icases OwnShrPayload.valMatchesLLBC $$ H with %hm
  ipureintro
  have h := hm.sizeof_eq
  rwa [LLBC.Val.sizeof_stripShrLoans] at h

theorem OwnValLoanFrac.sizeof_eq {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.sizeof = v.sizeof⌝ := by
  iintro H
  icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro
  have h := hm.sizeof_eq
  rwa [LLBC.Val.sizeof_stripShrLoans] at h

theorem OwnValFrac.sizeof_eq {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.sizeof = v.sizeof⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply OwnValLoanFrac.sizeof_eq $$ H

theorem OwnVal.sizeof_eq {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.sizeof = v.sizeof⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply OwnValFrac.sizeof_eq $$ H

theorem OwnShrPayload.isLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.isLLBC = Bool.true⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnShrPayload]; iintro ⟨⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | bot _ | loanMut _ _ => dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, %hp, _⟩, _⟩; ipureintro; exact hp.to_ownPlainVal.isLLBC
  | ignored _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨%hl, _⟩, _⟩; ipureintro; exact hl
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %v_in, %heq, _, _, H⟩; subst heq
    icases ih $$ H with %h; ipureintro; exact h
  | loanShr _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %v_in, %_, ⟨_, %heq, _⟩, _, H⟩; subst heq
    icases ih $$ H with %h; ipureintro; exact h
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; simp [LLBC.Val.isLLBC, h₀, h₁]
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, _, H, _⟩; subst heq
    icases ih $$ H with %h; ipureintro; exact h

theorem OwnValLoanFrac.isLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.isLLBC = Bool.true⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | bot _ | loanMut _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.isLLBC
  | ignored _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%hl, _⟩; ipureintro; exact hl
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %heq, H⟩; subst heq
    icases ih $$ H with %h; ipureintro; exact h
  | loanShr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %v_in, %_, ⟨_, %heq, _⟩, _, H⟩; subst heq
    icases OwnShrPayload.isLLBC $$ H with %h; ipureintro; exact h
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; simp [LLBC.Val.isLLBC, h₀, h₁]
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih $$ H with %h; ipureintro; exact h

theorem OwnValFrac.isLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.isLLBC = Bool.true⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply OwnValLoanFrac.isLLBC $$ H

theorem OwnVal.isLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.isLLBC = Bool.true⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply OwnValFrac.isLLBC $$ H

theorem OwnValLoanFrac.hasOuterLoan_false {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : v.hasOuterLoan = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.hasOuterLoan = Bool.false⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | bot _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | loanMut _ _ | loanShr _ _ => simp [LLBCSharp.Val.hasOuterLoan] at hno
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowMut _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.hasOuterLoan_false
  | ignored _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %ho, _⟩; ipureintro; exact ho
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ hno.1 $$ H₀ with %g₀; icases ih₁ hno.2 $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.hasOuterLoan, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.hasOuterLoan] at hno
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih hno $$ H with %g; ipureintro; simpa [LLBC.Val.hasOuterLoan] using g

theorem OwnValFrac.hasOuterLoan_false {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : v.hasOuterLoan = Bool.false) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.hasOuterLoan = Bool.false⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.hasOuterLoan_false hno) $$ H

theorem OwnVal.hasOuterLoan_false {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : v.hasOuterLoan = Bool.false) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.hasOuterLoan = Bool.false⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.hasOuterLoan_false hno) $$ H

theorem OwnShrPayload.canEndMutBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canEndMutBor = Bool.true) :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.canEndMutBor = Bool.true⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnShrPayload]; iintro ⟨⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | bot _ => dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowMut _ _ ih =>
    simp only [LLBCSharp.Val.canEndMutBor] at hcan
    dsimp only [OwnShrPayload]; iintro ⟨%_, %v_in, %heq, _, _, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canEndMutBor] using g
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, %hp, _⟩, _⟩; ipureintro; exact hp.to_ownPlainVal.canEndMutBor
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.canEndMutBor, Bool.and_eq_true] at hcan
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ hcan.1 $$ H₀ with %g₀; icases ih₁ hcan.2 $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.canEndMutBor, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.canEndMutBor] at hcan
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, _, H, _⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canEndMutBor] using g
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.canEndMutBor] at hcan

theorem OwnValLoanFrac.canEndMutBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canEndMutBor = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.canEndMutBor = Bool.true⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | bot _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowMut _ _ ih =>
    simp only [LLBCSharp.Val.canEndMutBor] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %heq, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canEndMutBor] using g
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.canEndMutBor
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.canEndMutBor, Bool.and_eq_true] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ hcan.1 $$ H₀ with %g₀; icases ih₁ hcan.2 $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.canEndMutBor, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.canEndMutBor] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canEndMutBor] using g
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.canEndMutBor] at hcan

theorem OwnValFrac.canEndMutBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canEndMutBor = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.canEndMutBor = Bool.true⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.canEndMutBor hcan) $$ H

theorem OwnVal.canEndMutBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canEndMutBor = Bool.true) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.canEndMutBor = Bool.true⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.canEndMutBor hcan) $$ H

theorem OwnValLoanFrac.canTakeMutBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canTakeMutBor = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.canTakeMutBor = Bool.true⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowMut _ _ ih =>
    simp only [LLBCSharp.Val.canTakeMutBor] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %heq, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeMutBor] using g
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.canTakeMutBor
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.canTakeMutBor, Bool.and_eq_true] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ hcan.1 $$ H₀ with %g₀; icases ih₁ hcan.2 $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.canTakeMutBor, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.canTakeMutBor] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeMutBor] using g
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.canTakeMutBor] at hcan

theorem OwnValFrac.canTakeMutBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canTakeMutBor = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.canTakeMutBor = Bool.true⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.canTakeMutBor hcan) $$ H

theorem OwnVal.canTakeMutBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canTakeMutBor = Bool.true) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.canTakeMutBor = Bool.true⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.canTakeMutBor hcan) $$ H

theorem OwnShrPayload.canTakeImmBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canTakeImmBor = Bool.true) :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.canTakeImmBor = Bool.true⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnShrPayload]; iintro ⟨⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowMut _ _ ih =>
    simp only [LLBCSharp.Val.canTakeImmBor] at hcan
    dsimp only [OwnShrPayload]; iintro ⟨%_, %v_in, %heq, _, _, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeImmBor] using g
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, %hp, _⟩, _⟩; ipureintro; exact hp.to_ownPlainVal.canTakeImmBor
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.canTakeImmBor, Bool.and_eq_true] at hcan
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ hcan.1 $$ H₀ with %g₀; icases ih₁ hcan.2 $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.canTakeImmBor, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.canTakeImmBor] at hcan
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, _, H, _⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeImmBor] using g
  | loanShr _ _ ih =>
    simp only [LLBCSharp.Val.canTakeImmBor] at hcan
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %v_in, %_, ⟨_, %heq, _⟩, _, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeImmBor] using g
  | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.canTakeImmBor] at hcan

theorem OwnValLoanFrac.canTakeImmBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canTakeImmBor = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.canTakeImmBor = Bool.true⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowMut _ _ ih =>
    simp only [LLBCSharp.Val.canTakeImmBor] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %heq, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeImmBor] using g
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.canTakeImmBor
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.canTakeImmBor, Bool.and_eq_true] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ hcan.1 $$ H₀ with %g₀; icases ih₁ hcan.2 $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.canTakeImmBor, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.canTakeImmBor] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih hcan $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeImmBor] using g
  | loanShr _ _ _ =>
    simp only [LLBCSharp.Val.canTakeImmBor] at hcan
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %v_in, %_, ⟨_, %heq, _⟩, _, H⟩; subst heq
    icases (OwnShrPayload.canTakeImmBor hcan) $$ H with %g; ipureintro; simpa [LLBC.Val.canTakeImmBor] using g
  | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.canTakeImmBor] at hcan

theorem OwnValFrac.canTakeImmBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canTakeImmBor = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.canTakeImmBor = Bool.true⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.canTakeImmBor hcan) $$ H

theorem OwnVal.canTakeImmBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcan : v.canTakeImmBor = Bool.true) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.canTakeImmBor = Bool.true⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.canTakeImmBor hcan) $$ H

theorem OwnValLoanFrac.hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : valHasNoLoanShr v = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.hasNoLoanShr = Bool.true⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | bot _ | loanMut _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.hasNoLoanShr
  | ignored _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, _, %hns, _⟩; ipureintro; exact hns
  | borrowMut _ _ ih =>
    simp only [valHasNoLoanShr] at hno
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %heq, H⟩; subst heq
    icases ih hno $$ H with %g; ipureintro; simpa [LLBC.Val.hasNoLoanShr] using g
  | pair _ _ ih₀ ih₁ =>
    simp only [valHasNoLoanShr, Bool.and_eq_true] at hno
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ hno.1 $$ H₀ with %g₀; icases ih₁ hno.2 $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.hasNoLoanShr, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [valHasNoLoanShr] at hno
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih hno $$ H with %g; ipureintro; simpa [LLBC.Val.hasNoLoanShr] using g
  | loanShr _ _ _ => simp [valHasNoLoanShr] at hno

theorem OwnValFrac.hasNoLoanShr_of_valHasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hno : valHasNoLoanShr v = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.hasNoLoanShr = Bool.true⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.hasNoLoanShr hno) $$ H

theorem OwnValFrac.hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : valHasNoLoanShr v = Bool.true) (_henv : v.isEnvVal = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.hasNoLoanShr = Bool.true⌝ :=
  OwnValFrac.hasNoLoanShr_of_valHasNoLoanShr hno

theorem OwnVal.hasNoLoanShr_of_valHasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : valHasNoLoanShr v = Bool.true) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.hasNoLoanShr = Bool.true⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.hasNoLoanShr_of_valHasNoLoanShr hno) $$ H

theorem OwnVal.hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hno : valHasNoLoanShr v = Bool.true) (_henv : v.isEnvVal = Bool.true) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.hasNoLoanShr = Bool.true⌝ :=
  OwnVal.hasNoLoanShr_of_valHasNoLoanShr hno

theorem OwnShrPayload.containsLoan_llbc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {ℓ_pl : LLBC.Loan}
    (henv : v.isEnvVal = Bool.true)
    (hdisj : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ ≠ ℓ_pl) :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.containsLoan ℓ_pl = Bool.false⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnShrPayload]; iintro ⟨⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | bot _ => dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, %hp, _⟩, _⟩
    ipureintro; exact hp.to_ownPlainVal.containsLoan_false ℓ_pl
  | ignored _ => simp [LLBCSharp.Val.isEnvVal] at henv
  | loanMut ℓ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨%heq, _⟩, _⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm]
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm]
  | borrowMut ℓ _ ih =>
    simp only [LLBCSharp.Val.isEnvVal] at henv
    dsimp only [OwnShrPayload]; iintro ⟨%_, %v_in, %heq, _, _, H⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    icases (ih henv fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H with %g
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm, g]
  | loanShr ℓ _ ih =>
    simp only [LLBCSharp.Val.isEnvVal] at henv
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %v_in, %_, ⟨_, %heq, _⟩, _, H⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    icases (ih henv fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H with %g
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm, g]
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.isEnvVal, Bool.and_eq_true] at henv
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases (ih₀ henv.1 fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₀ with %g₀
    icases (ih₁ henv.2 fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.containsLoan, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.isEnvVal] at henv
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, _, H, _⟩; subst heq
    icases (ih henv fun ℓ' hc => hdisj ℓ' (by simpa [LLBCSharp.Val.containsLoan] using hc)) $$ H with %g
    ipureintro; simpa [LLBC.Val.containsLoan] using g

theorem OwnValLoanFrac.containsLoan_llbc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {ℓ_pl : LLBC.Loan}
    (henv : v.isEnvVal = Bool.true)
    (hdisj : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ ≠ ℓ_pl) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜v_llbc.containsLoan ℓ_pl = Bool.false⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | bot _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩
    ipureintro; exact hp.to_ownPlainVal.containsLoan_false ℓ_pl
  | ignored _ => simp [LLBCSharp.Val.isEnvVal] at henv
  | loanMut ℓ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm]
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm]
  | borrowMut ℓ _ ih =>
    simp only [LLBCSharp.Val.isEnvVal] at henv
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %heq, H⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    icases (ih henv fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H with %g
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm, g]
  | loanShr ℓ _ _ =>
    simp only [LLBCSharp.Val.isEnvVal] at henv
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %v_in, %_, ⟨_, %heq, _⟩, _, H⟩; subst heq
    have hne : L ℓ ≠ ℓ_pl := hdisj ℓ (by simp [LLBCSharp.Val.containsLoan])
    icases (OwnShrPayload.containsLoan_llbc henv fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H with %g
    ipureintro; simp [LLBC.Val.containsLoan, hne.symm, g]
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.isEnvVal, Bool.and_eq_true] at henv
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases (ih₀ henv.1 fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₀ with %g₀
    icases (ih₁ henv.2 fun ℓ' hc => hdisj ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₁ with %g₁
    ipureintro; simp [LLBC.Val.containsLoan, g₀, g₁]
  | left _ _ ih | right _ _ ih =>
    simp only [LLBCSharp.Val.isEnvVal] at henv
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases (ih henv fun ℓ' hc => hdisj ℓ' (by simpa [LLBCSharp.Val.containsLoan] using hc)) $$ H with %g
    ipureintro; simpa [LLBC.Val.containsLoan] using g

theorem OwnValFrac.containsLoan_llbc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {ℓ_pl : LLBC.Loan}
    (henv : v.isEnvVal = Bool.true)
    (hdisj : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ ≠ ℓ_pl) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜v_llbc.containsLoan ℓ_pl = Bool.false⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.containsLoan_llbc henv hdisj) $$ H

theorem OwnVal.containsLoan_llbc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {ℓ_pl : LLBC.Loan}
    (henv : v.isEnvVal = Bool.true)
    (hdisj : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ ≠ ℓ_pl) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜v_llbc.containsLoan ℓ_pl = Bool.false⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.containsLoan_llbc henv hdisj) $$ H

/-! ### Fractional Domain Characterizations & `OwnValFrac_eq_ownValLoanFrac_empty` -/

theorem OwnShrPayload.frac_bor_isSome_iff {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜∀ ℓ, (f_bor ℓ).isSome = valContainsBorrowShrRes ℓ v⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | ignored _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q, %_, %_, %_, ⟨_, _, _, %heq, _⟩, _⟩; subst heq
    ipureintro; intro ℓ; rw [FracMap.isSome_single, valContainsBorrowShrRes, BEq.comm]
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, _, _, _, H⟩
    icases ih $$ H with %g; ipureintro; exact g
  | loanShr _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, _, _, H⟩
    icases ih $$ H with %g; ipureintro; exact g
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, %fb₀, %fb₁, %_, %_, ⟨_, _, %heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %g₀; icases ih₁ $$ H₁ with %g₁
    ipureintro; intro ℓ; rw [FracMap.isSome_add, g₀ ℓ, g₁ ℓ]; rfl
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, _, _, H, _⟩
    icases ih $$ H with %g; ipureintro; exact g

theorem OwnValLoanFrac.frac_bor_isSome_iff {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜∀ ℓ, (f_bor ℓ).isSome = valContainsBorrowShrRes ℓ v⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | ignored _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%q, %_, %_, %_, ⟨_, _, _, %heq, _⟩, _⟩; subst heq
    ipureintro; intro ℓ; rw [FracMap.isSome_single, valContainsBorrowShrRes, BEq.comm]
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, H⟩; icases ih $$ H with %g; ipureintro; exact g
  | loanShr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, %_, _, _, H⟩
    icases OwnShrPayload.frac_bor_isSome_iff $$ H with %g; ipureintro; exact g
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, %fb₀, %fb₁, %_, %_, ⟨_, _, %heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %g₀; icases ih₁ $$ H₁ with %g₁
    ipureintro; intro ℓ; rw [FracMap.isSome_add, g₀ ℓ, g₁ ℓ]; rfl
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, _, H⟩; icases ih $$ H with %g; ipureintro; exact g

theorem OwnValFrac.frac_isSome_iff {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜∀ ℓ, (f ℓ).isSome = valContainsBorrowShrRes ℓ v⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply OwnValLoanFrac.frac_bor_isSome_iff $$ H

theorem OwnShrPayload.frac_loan_isSome_iff {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜∀ ℓ, (f_loan ℓ).isSome = v.containsLoanShr ℓ⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | ignored _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, ⟨_, _, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, _, _, _, H⟩
    icases ih $$ H with %g; ipureintro; exact g
  | loanShr ℓ₀ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%_, %q_o, %_, %fl_in, ⟨_, _, _, %heq⟩, _, H⟩; subst heq
    icases ih $$ H with %g
    ipureintro; intro ℓ
    rw [FracMap.isSome_add, FracMap.isSome_single, g ℓ]
    simp [LLBCSharp.Val.containsLoanShr]
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, %_, %_, %fl₀, %fl₁, ⟨_, _, _, %heq⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %g₀; icases ih₁ $$ H₁ with %g₁
    ipureintro; intro ℓ; rw [FracMap.isSome_add, g₀ ℓ, g₁ ℓ]; rfl
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, _, _, H, _⟩
    icases ih $$ H with %g; ipureintro; exact g

theorem OwnValLoanFrac.frac_loan_isSome_iff {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜∀ ℓ, (f_loan ℓ).isSome = v.containsLoanShr ℓ⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
  | ignored _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨_, _, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, H⟩; icases ih $$ H with %g; ipureintro; exact g
  | loanShr ℓ₀ _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %q_o, %_, %_, %fl_in, ⟨_, _, _, %heq⟩, _, H⟩; subst heq
    icases OwnShrPayload.frac_loan_isSome_iff $$ H with %g
    ipureintro; intro ℓ
    rw [FracMap.isSome_add, FracMap.isSome_single, g ℓ]
    simp [LLBCSharp.Val.containsLoanShr]
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, %_, %_, %fl₀, %fl₁, ⟨_, _, _, %heq⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %g₀; icases ih₁ $$ H₁ with %g₁
    ipureintro; intro ℓ; rw [FracMap.isSome_add, g₀ ℓ, g₁ ℓ]; rfl
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, _, H⟩; icases ih $$ H with %g; ipureintro; exact g

theorem OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ℓ : LLBCSharp.Loan} (hnot : valContainsBorrowShrRes ℓ v = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ ⌜f_bor ℓ = none⌝ := by
  iintro H
  icases OwnValLoanFrac.frac_bor_isSome_iff $$ H with %hiff
  ipureintro
  have hs := hiff ℓ; rw [hnot] at hs
  cases hf : f_bor ℓ <;> simp_all

theorem OwnValFrac.frac_eq_none_of_not_containsBorrowShrRes
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ℓ : LLBCSharp.Loan} (hnot : valContainsBorrowShrRes ℓ v = Bool.false) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜f ℓ = none⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩
  iapply (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hnot) $$ H

theorem OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ℓ : LLBCSharp.Loan} (hnot : v.containsLoanShr ℓ = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ ⌜f_loan ℓ = none⌝ := by
  iintro H
  icases OwnValLoanFrac.frac_loan_isSome_iff $$ H with %hiff
  ipureintro
  have hs := hiff ℓ; rw [hnot] at hs
  cases hf : f_loan ℓ <;> simp_all

private theorem valContainsBorrowShrRes_false_of_hasNoBorrows
    {v : LLBCSharp.Val} (hno : v.hasNoBorrows = Bool.true) (ℓ : LLBCSharp.Loan) :
    valContainsBorrowShrRes ℓ v = Bool.false := by
  induction v <;> simp_all [LLBCSharp.Val.hasNoBorrows, valContainsBorrowShrRes]

private theorem containsLoanShr_false_of_valHasNoLoanShr
    {v : LLBCSharp.Val} (hno : valHasNoLoanShr v = Bool.true) (ℓ : LLBCSharp.Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [valHasNoLoanShr, LLBCSharp.Val.containsLoanShr]

theorem OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hno : v.hasNoBorrows = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ ⌜f_bor = FracMap.empty⌝ := by
  iintro H
  icases OwnValLoanFrac.frac_bor_isSome_iff $$ H with %hiff
  ipureintro; funext ℓ
  have hs := hiff ℓ
  rw [valContainsBorrowShrRes_false_of_hasNoBorrows hno ℓ] at hs
  cases hf : f_bor ℓ <;> simp_all

theorem OwnValFrac.frac_eq_empty_of_hasNoBorrows {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hno : v.hasNoBorrows = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜f = FracMap.empty⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩
  iapply (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hno) $$ H

theorem OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hno : valHasNoLoanShr v = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ ⌜f_loan = FracMap.empty⌝ := by
  iintro H
  icases OwnValLoanFrac.frac_loan_isSome_iff $$ H with %hiff
  ipureintro; funext ℓ
  have hs := hiff ℓ
  rw [containsLoanShr_false_of_valHasNoLoanShr hno ℓ] at hs
  cases hf : f_loan ℓ <;> simp_all

theorem OwnValFrac_eq_ownValLoanFrac_empty {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hno : valHasNoLoanShr v = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊣⊢
      OwnValLoanFrac L S ρ f FracMap.empty v v_llbc hv := by
  refine ⟨?_, ?_⟩
  · unfold OwnValFrac
    iintro ⟨%f_loan, H⟩
    icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hno) $$ H with %heq
    subst heq; iexact H
  · unfold OwnValFrac
    iintro H; iexists FracMap.empty; iexact H

/-! ### Constructors & Plain-Value Lemmas -/

theorem OwnValLoanFrac.of_bot {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    (τ : LLBCSharp.Ty) (hv : HLLC.Val) :
    ⊢@{IProp GF} OwnValLoanFrac L S ρ FracMap.empty FracMap.empty (.bot τ) (.bot (toLLBCTy τ)) hv := by
  dsimp only [OwnValLoanFrac]; iexists (toLLBCTy τ)
  ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ, rfl, rfl⟩

theorem OwnValFrac.of_bot {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    (τ : LLBCSharp.Ty) (hv : HLLC.Val) :
    ⊢@{IProp GF} OwnValFrac L S ρ FracMap.empty (.bot τ) (.bot (toLLBCTy τ)) hv := by
  unfold OwnValFrac; iexists FracMap.empty; exact OwnValLoanFrac.of_bot τ hv

theorem OwnValLoanFrac.of_lit {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    (l : LLBCSharp.Lit) :
    ⊢@{IProp GF} OwnValLoanFrac L S ρ FracMap.empty FracMap.empty (.lit l)
      (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) := by
  dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩

theorem OwnValFrac.of_lit {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    (l : LLBCSharp.Lit) :
    ⊢@{IProp GF} OwnValFrac L S ρ FracMap.empty (.lit l) (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) := by
  unfold OwnValFrac; iexists FracMap.empty; exact OwnValLoanFrac.of_lit l

theorem OwnValLoanFrac.of_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {σ : SymId} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hlook : ρ.lookup? (symVar σ) = some hv)
    (hplain : OwnPlainValTy τ v_llbc hv) :
    ⊢@{IProp GF} OwnValLoanFrac L S ρ FracMap.empty FracMap.empty (.sym σ τ) v_llbc hv := by
  dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨hlook, hplain, hplain.sizeof_eq, rfl, rfl⟩

theorem OwnValFrac.of_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {σ : SymId} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hlook : ρ.lookup? (symVar σ) = some hv)
    (hplain : OwnPlainValTy τ v_llbc hv) :
    ⊢@{IProp GF} OwnValFrac L S ρ FracMap.empty (.sym σ τ) v_llbc hv := by
  unfold OwnValFrac; iexists FracMap.empty; exact OwnValLoanFrac.of_sym hlook hplain

theorem OwnValLoanFrac.ownPlainValTy_of_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f_bor f_loan : FracMap} {σ : SymId} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan (.sym σ τ) v_llbc hv ⊢
      ⌜ρ.lookup? (symVar σ) = some hv ∧ OwnPlainValTy τ v_llbc hv ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%hlook, %hp, _, %hfb, %hfl⟩; ipureintro; exact ⟨hlook, hp, hfb, hfl⟩

theorem OwnValFrac.ownPlainValTy_of_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f : FracMap} {σ : SymId} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.sym σ τ) v_llbc hv ⊢
      ⌜ρ.lookup? (symVar σ) = some hv ∧ OwnPlainValTy τ v_llbc hv ∧ f = FracMap.empty⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩
  icases OwnValLoanFrac.ownPlainValTy_of_sym $$ H with ⟨%hlook, %hp, %hfb, _⟩
  ipureintro; exact ⟨hlook, hp, hfb⟩

theorem OwnValLoanFrac.ownPlainVal_of_isPlainVal {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hp : v.isPlainVal = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜OwnPlainVal v_llbc hv ∧ f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ =>
    dsimp only [OwnValLoanFrac]
    iintro %hq; rcases hq with ⟨rfl, rfl, hfb, hfl⟩; ipureintro; exact ⟨.lit _, hfb, hfl⟩
  | rawPtr bi off _ =>
    dsimp only [OwnValLoanFrac]
    iintro %hq; rcases hq with ⟨rfl, rfl, hfb, hfl⟩; ipureintro; exact ⟨.rawPtr bi off, hfb, hfl⟩
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨_, %hpt, _, %hfb, %hfl⟩; ipureintro; exact ⟨hpt.to_ownPlainVal, hfb, hfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at hp
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hq, H₀, H₁⟩
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ hp.1 $$ H₀ with %hq₀; rcases hq₀ with ⟨p₀, rfl, rfl⟩
    icases ih₁ hp.2 $$ H₁ with %hq₁; rcases hq₁ with ⟨p₁, rfl, rfl⟩
    ipureintro; exact ⟨.pair p₀ p₁, by simp, by simp⟩
  | left _ _ ih =>
    simp only [LLBCSharp.Val.isPlainVal] at hp
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %h₀, %hq, H⟩
    rcases hq with ⟨rfl, _, rfl⟩
    icases ih hp $$ H with ⟨%p₀, %hfb, %hfl⟩
    ipureintro; exact ⟨.left p₀, hfb, hfl⟩
  | right _ _ ih =>
    simp only [LLBCSharp.Val.isPlainVal] at hp
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %h₀, %hq, H⟩
    rcases hq with ⟨rfl, _, rfl⟩
    icases ih hp $$ H with ⟨%p₀, %hfb, %hfl⟩
    ipureintro; exact ⟨.right p₀, hfb, hfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.isPlainVal] at hp

theorem OwnValFrac.ownPlainVal_of_isPlainVal {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hp : v.isPlainVal = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜OwnPlainVal v_llbc hv ∧ f = FracMap.empty⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩
  icases (OwnValLoanFrac.ownPlainVal_of_isPlainVal hp) $$ H with ⟨%p, %hfb, _⟩
  ipureintro; exact ⟨p, hfb⟩

theorem OwnVal.ownPlainVal_of_isPlainVal {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hp : v.isPlainVal = Bool.true) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜OwnPlainVal v_llbc hv⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩
  icases (OwnValFrac.ownPlainVal_of_isPlainVal hp) $$ H with ⟨%p, _⟩
  ipureintro; exact p

theorem OwnValLoanFrac.ownPlainValTy_of_hasPlainTy {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hp : v.hasPlainTy τ = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜OwnPlainValTy τ v_llbc hv ∧ f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ := by
  induction v generalizing τ f_bor f_loan v_llbc hv with
  | lit l =>
    dsimp only [OwnValLoanFrac]
    iintro %hq; rcases hq with ⟨rfl, rfl, hfb, hfl⟩; ipureintro
    refine ⟨?_, hfb, hfl⟩
    cases l <;> cases τ <;> simp [LLBCSharp.Val.hasPlainTy] at hp
    · exact .bool _
    · exact .int _
    · exact .unit
  | rawPtr bi off τ₀ =>
    dsimp only [OwnValLoanFrac]
    iintro %hq; rcases hq with ⟨rfl, rfl, hfb, hfl⟩; ipureintro
    refine ⟨?_, hfb, hfl⟩
    cases τ <;> simp [LLBCSharp.Val.hasPlainTy] at hp
    exact .rawPtr bi off _
  | sym _ τ₀ =>
    simp only [LLBCSharp.Val.hasPlainTy, beq_iff_eq] at hp; subst hp
    dsimp only [OwnValLoanFrac]
    iintro ⟨_, %hpt, _, %hfb, %hfl⟩; ipureintro; exact ⟨hpt, hfb, hfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases τ <;> simp only [LLBCSharp.Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hq, H₀, H₁⟩
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ hp.1 $$ H₀ with %hq₀; rcases hq₀ with ⟨p₀, rfl, rfl⟩
    icases ih₁ hp.2 $$ H₁ with %hq₁; rcases hq₁ with ⟨p₁, rfl, rfl⟩
    ipureintro; exact ⟨.pair p₀ p₁, by simp, by simp⟩
  | left _ τ₁' ih =>
    cases τ <;> simp only [LLBCSharp.Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₀⟩
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₁_llbc, %h₀, %hq, H⟩
    rcases hq with ⟨rfl, hsz, rfl⟩
    icases ih hp₀ $$ H with ⟨%p₀, %hfb, %hfl⟩
    ipureintro; exact ⟨.left p₀ hsz, hfb, hfl⟩
  | right _ τ₀' ih =>
    cases τ <;> simp only [LLBCSharp.Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₁⟩
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₀_llbc, %h₀, %hq, H⟩
    rcases hq with ⟨rfl, hsz, rfl⟩
    icases ih hp₁ $$ H with ⟨%p₀, %hfb, %hfl⟩
    ipureintro; exact ⟨.right p₀ hsz, hfb, hfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [LLBCSharp.Val.hasPlainTy] at hp

theorem OwnValFrac.ownPlainValTy_of_hasPlainTy {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} (hp : v.hasPlainTy τ = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜OwnPlainValTy τ v_llbc hv ∧ f = FracMap.empty⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩
  icases (OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hp) $$ H with ⟨%p, %hfb, _⟩
  ipureintro; exact ⟨p, hfb⟩

/-! ### Congruence (`congr_env`, `congr_loanMap`, `congr_shrCtx`, `of_valLiveAgree`) -/

theorem OwnShrPayload.congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : HLLCEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnShrPayload (GF := GF) L S ρ₀ q_amb a f_bor f_loan v v_llbc hv ⊢
      OwnShrPayload L S ρ₁ q_amb a f_bor f_loan v v_llbc hv := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact .rfl
  | sym σ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hlook, %hp, %hsz, %hfb, %hfl⟩, Hc⟩
    iframe Hc; ipureintro
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hp, hsz, hfb, hfl⟩
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
    iexists a', v_in; iframe Haddr Hptr
    isplitl []; · ipureintro; exact heq
    iapply (ih fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub
  | loanShr _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    iexists q_k, q_o, v_in, fl_in; iframe Haddr
    isplitl []; · ipureintro; exact hp
    iapply (ih fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ih₀ fun σ hc => hsym σ (by simp [LLBCSharp.Val.containsSym, hc])) $$ H₀
    · iapply (ih₁ fun σ hc => hsym σ (by simp [LLBCSharp.Val.containsSym, hc])) $$ H₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
    iexists u₀, τ', h₀; iframe Htag Hpad
    isplitl []; · ipureintro; exact hp
    iapply (ih fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub

theorem OwnValLoanFrac.congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : HLLCEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnValLoanFrac (GF := GF) L S ρ₀ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S ρ₁ f_bor f_loan v v_llbc hv := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact .rfl
  | sym σ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hlook, %hp, %hsz, %hfb, %hfl⟩
    ipureintro
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hp, hsz, hfb, hfl⟩
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %heq, Hsub⟩; iexists v_in
    isplitl []; · ipureintro; exact heq
    iapply (ih fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub
  | loanShr _ _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    iexists q_k, q_o, a, v_in, fl_in; iframe Haddr
    isplitl []; · ipureintro; exact hp
    iapply (OwnShrPayload.congr_env fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ih₀ fun σ hc => hsym σ (by simp [LLBCSharp.Val.containsSym, hc])) $$ H₀
    · iapply (ih₁ fun σ hc => hsym σ (by simp [LLBCSharp.Val.containsSym, hc])) $$ H₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
    iexists u₀, τ', h₀
    isplitl []; · ipureintro; exact hp
    iapply (ih fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub

theorem OwnValFrac.congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnValFrac (GF := GF) L S ρ₀ f v v_llbc hv ⊢ OwnValFrac L S ρ₁ f v v_llbc hv := by
  unfold OwnValFrac; iintro ⟨%f_loan, H⟩; iexists f_loan; iapply (OwnValLoanFrac.congr_env hsym) $$ H

theorem OwnVal.congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnVal (GF := GF) L S ρ₀ v v_llbc hv ⊢ OwnVal L S ρ₁ v v_llbc hv := by
  unfold OwnVal; iintro ⟨%f, H⟩; iexists f; iapply (OwnValFrac.congr_env hsym) $$ H

theorem OwnValLoanFrac.congr_env_set {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {x : LLBC.Var} {w : HLLC.Val} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hne : ∀ σ, v.containsSym σ = Bool.true → symVar σ ≠ x) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S (ρ.set x w) f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_env fun σ hc => by
    simp [LLBCSharp.HLLCEnv.lookup?_set, hne σ hc]

theorem OwnValFrac.congr_env_set {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {x : LLBC.Var} {w : HLLC.Val} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hne : ∀ σ, v.containsSym σ = Bool.true → symVar σ ≠ x) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S (ρ.set x w) f v v_llbc hv :=
  OwnValFrac.congr_env fun σ hc => by
    simp [LLBCSharp.HLLCEnv.lookup?_set, hne σ hc]

theorem OwnValLoanFrac.congr_env_set_ident {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {id : LLBCSharp.Ident} {w : HLLC.Val} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S (ρ.set (LLBCSharp.identToHLLC id) w) f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_env_set fun σ _ => (LLBCSharp.identToHLLC_ne_symVar id σ).symm

theorem OwnValFrac.congr_env_set_ident {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {id : LLBCSharp.Ident} {w : HLLC.Val} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S (ρ.set (LLBCSharp.identToHLLC id) w) f v v_llbc hv :=
  OwnValFrac.congr_env_set fun σ _ => (LLBCSharp.identToHLLC_ne_symVar id σ).symm

theorem OwnValLoanFrac.congr_env_set_tmp {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {idx : Nat} {w : HLLC.Val} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S (ρ.set (LLBCSharp.tmpVar idx) w) f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_env_set fun σ _ => LLBCSharp.symVar_ne_tmpVar σ idx

theorem OwnValFrac.congr_env_set_tmp {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {idx : Nat} {w : HLLC.Val} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S (ρ.set (LLBCSharp.tmpVar idx) w) f v v_llbc hv :=
  OwnValFrac.congr_env_set fun σ _ => LLBCSharp.symVar_ne_tmpVar σ idx

theorem OwnValLoanFrac.congr_env_set_back {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {a : AbsId} {w : HLLC.Val} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S (ρ.set (LLBCSharp.backVar a) w) f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_env_set fun σ _ => LLBCSharp.symVar_ne_backVar σ a

theorem OwnValFrac.congr_env_set_back {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {a : AbsId} {w : HLLC.Val} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S (ρ.set (LLBCSharp.backVar a) w) f v v_llbc hv :=
  OwnValFrac.congr_env_set fun σ _ => LLBCSharp.symVar_ne_backVar σ a

theorem OwnValLoanFrac.congr_env_set_tmpAssn {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {idx : Nat} {w : HLLC.Val} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S (ρ.set (LLBCSharp.tmpAssnVar idx) w) f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_env_set fun σ _ => LLBCSharp.symVar_ne_tmpAssnVar σ idx

theorem OwnValFrac.congr_env_set_tmpAssn {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {idx : Nat} {w : HLLC.Val} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S (ρ.set (LLBCSharp.tmpAssnVar idx) w) f v v_llbc hv :=
  OwnValFrac.congr_env_set fun σ _ => LLBCSharp.symVar_ne_tmpAssnVar σ idx

theorem OwnValLoanFrac.congr_env_set_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {σ' : SymId} {w : HLLC.Val} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnot : v.containsSym σ' = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S (ρ.set (LLBCSharp.symVar σ') w) f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_env_set fun σ hc heq => by
    have : σ = σ' := LLBCSharp.symVar_inj.mp heq
    subst this; rw [hnot] at hc; cases hc

theorem OwnValFrac.congr_env_set_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {σ' : SymId} {w : HLLC.Val} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnot : v.containsSym σ' = Bool.false) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S (ρ.set (LLBCSharp.symVar σ') w) f v v_llbc hv :=
  OwnValFrac.congr_env_set fun σ hc heq => by
    have : σ = σ' := LLBCSharp.symVar_inj.mp heq
    subst this; rw [hnot] at hc; cases hc

theorem OwnShrPayload.congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ) :
    OwnShrPayload (GF := GF) L₀ S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      OwnShrPayload L₁ S ρ q_amb a f_bor f_loan v v_llbc hv := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => exact .rfl
  | loanMut ℓ _ =>
    dsimp only [OwnShrPayload]
    rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload]
    rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
  | borrowMut ℓ _ ih =>
    dsimp only [OwnShrPayload]
    rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
    iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
    iexists a', v_in; iframe Haddr Hptr
    isplitl []; · ipureintro; exact heq
    iapply (ih fun ℓ' hc => hL ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ Hsub
  | loanShr ℓ _ ih =>
    dsimp only [OwnShrPayload]
    rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    iexists q_k, q_o, v_in, fl_in; iframe Haddr
    isplitl []; · ipureintro; exact hp
    iapply (ih fun ℓ' hc => hL ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ Hsub
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ih₀ fun ℓ hc => hL ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₀
    · iapply (ih₁ fun ℓ hc => hL ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
    iexists u₀, τ', h₀; iframe Htag Hpad
    isplitl []; · ipureintro; exact hp
    iapply (ih fun ℓ hc => hL ℓ (by simpa [LLBCSharp.Val.containsLoan] using hc)) $$ Hsub

theorem OwnValLoanFrac.congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ) :
    OwnValLoanFrac (GF := GF) L₀ S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L₁ S ρ f_bor f_loan v v_llbc hv := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => exact .rfl
  | loanMut ℓ _ =>
    dsimp only [OwnValLoanFrac]; rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnValLoanFrac]; rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
  | borrowMut ℓ _ ih =>
    dsimp only [OwnValLoanFrac]; rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
    iintro ⟨%v_in, %heq, Hsub⟩; iexists v_in
    isplitl []; · ipureintro; exact heq
    iapply (ih fun ℓ' hc => hL ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ Hsub
  | loanShr ℓ _ _ =>
    dsimp only [OwnValLoanFrac]; rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    iexists q_k, q_o, a, v_in, fl_in; iframe Haddr
    isplitl []; · ipureintro; exact hp
    iapply (OwnShrPayload.congr_loanMap fun ℓ' hc => hL ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) $$ Hsub
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ih₀ fun ℓ hc => hL ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₀
    · iapply (ih₁ fun ℓ hc => hL ℓ (by simp [LLBCSharp.Val.containsLoan, hc])) $$ H₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩; iexists u₀, τ', h₀
    isplitl []; · ipureintro; exact hp
    iapply (ih fun ℓ hc => hL ℓ (by simpa [LLBCSharp.Val.containsLoan] using hc)) $$ Hsub

theorem OwnValFrac.congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ) :
    OwnValFrac (GF := GF) L₀ S ρ f v v_llbc hv ⊢ OwnValFrac L₁ S ρ f v v_llbc hv := by
  unfold OwnValFrac; iintro ⟨%f_loan, H⟩; iexists f_loan; iapply (OwnValLoanFrac.congr_loanMap hL) $$ H

theorem OwnVal.congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ) :
    OwnVal (GF := GF) L₀ S ρ v v_llbc hv ⊢ OwnVal L₁ S ρ v v_llbc hv := by
  unfold OwnVal; iintro ⟨%f, H⟩; iexists f; iapply (OwnValFrac.congr_loanMap hL) $$ H

theorem OwnShrPayload.congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S₀ ℓ = S₁ ℓ) :
    OwnShrPayload (GF := GF) L S₀ ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      OwnShrPayload L S₁ ρ q_amb a f_bor f_loan v v_llbc hv := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => exact .rfl
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload]
    rw [hS ℓ (Or.inr (by simp [valContainsBorrowShrRes]))]
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
    iexists a', v_in; iframe Haddr Hptr
    isplitl []; · ipureintro; exact heq
    iapply (ih fun ℓ hc => hS ℓ hc) $$ Hsub
  | loanShr ℓ _ ih =>
    dsimp only [OwnShrPayload]
    rw [hS ℓ (Or.inl (by simp [LLBCSharp.Val.containsLoanShr]))]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    iexists q_k, q_o, v_in, fl_in; iframe Haddr
    isplitl []; · ipureintro; exact hp
    iapply (ih fun ℓ' hc => hS ℓ' (hc.imp
      (fun hl => by simp [LLBCSharp.Val.containsLoanShr, hl])
      (fun hb => by simpa [valContainsBorrowShrRes] using hb))) $$ Hsub
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ih₀ fun ℓ hc => hS ℓ (hc.imp
        (fun hl => by simp [LLBCSharp.Val.containsLoanShr, hl])
        (fun hb => by simp [valContainsBorrowShrRes, hb]))) $$ H₀
    · iapply (ih₁ fun ℓ hc => hS ℓ (hc.imp
        (fun hl => by simp [LLBCSharp.Val.containsLoanShr, hl])
        (fun hb => by simp [valContainsBorrowShrRes, hb]))) $$ H₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
    iexists u₀, τ', h₀; iframe Htag Hpad
    isplitl []; · ipureintro; exact hp
    iapply (ih fun ℓ hc => hS ℓ (hc.imp
      (fun hl => by simpa [LLBCSharp.Val.containsLoanShr] using hl)
      (fun hb => by simpa [valContainsBorrowShrRes] using hb))) $$ Hsub

theorem OwnValLoanFrac.congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S₀ ℓ = S₁ ℓ) :
    OwnValLoanFrac (GF := GF) L S₀ ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S₁ ρ f_bor f_loan v v_llbc hv := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => exact .rfl
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnValLoanFrac]
    rw [hS ℓ (Or.inr (by simp [valContainsBorrowShrRes]))]
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %heq, Hsub⟩; iexists v_in
    isplitl []; · ipureintro; exact heq
    iapply (ih fun ℓ hc => hS ℓ hc) $$ Hsub
  | loanShr ℓ _ _ =>
    dsimp only [OwnValLoanFrac]
    rw [hS ℓ (Or.inl (by simp [LLBCSharp.Val.containsLoanShr]))]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    iexists q_k, q_o, a, v_in, fl_in; iframe Haddr
    isplitl []; · ipureintro; exact hp
    iapply (OwnShrPayload.congr_shrCtx fun ℓ' hc => hS ℓ' (hc.imp
      (fun hl => by simp [LLBCSharp.Val.containsLoanShr, hl])
      (fun hb => by simpa [valContainsBorrowShrRes] using hb))) $$ Hsub
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ih₀ fun ℓ hc => hS ℓ (hc.imp
        (fun hl => by simp [LLBCSharp.Val.containsLoanShr, hl])
        (fun hb => by simp [valContainsBorrowShrRes, hb]))) $$ H₀
    · iapply (ih₁ fun ℓ hc => hS ℓ (hc.imp
        (fun hl => by simp [LLBCSharp.Val.containsLoanShr, hl])
        (fun hb => by simp [valContainsBorrowShrRes, hb]))) $$ H₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩; iexists u₀, τ', h₀
    isplitl []; · ipureintro; exact hp
    iapply (ih fun ℓ hc => hS ℓ (hc.imp
      (fun hl => by simpa [LLBCSharp.Val.containsLoanShr] using hl)
      (fun hb => by simpa [valContainsBorrowShrRes] using hb))) $$ Hsub

theorem OwnValFrac.congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S₀ ℓ = S₁ ℓ) :
    OwnValFrac (GF := GF) L S₀ ρ f v v_llbc hv ⊢ OwnValFrac L S₁ ρ f v v_llbc hv := by
  unfold OwnValFrac; iintro ⟨%f_loan, H⟩; iexists f_loan; iapply (OwnValLoanFrac.congr_shrCtx hS) $$ H

theorem OwnVal.congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S₀ ℓ = S₁ ℓ) :
    OwnVal (GF := GF) L S₀ ρ v v_llbc hv ⊢ OwnVal L S₁ ρ v v_llbc hv := by
  unfold OwnVal; iintro ⟨%f, H⟩; iexists f; iapply (OwnValFrac.congr_shrCtx hS) $$ H

theorem OwnShrPayload.congr_LS {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnShrPayload (GF := GF) L₀ S₀ ρ₀ q_amb a f_bor f_loan v v_llbc hv ⊢
      OwnShrPayload L₁ S₁ ρ₁ q_amb a f_bor f_loan v v_llbc hv :=
  (OwnShrPayload.congr_loanMap hL).trans <|
    (OwnShrPayload.congr_shrCtx fun ℓ hc => hS ℓ (hc.elim
      LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).trans
      (OwnShrPayload.congr_env hsym)

theorem OwnValLoanFrac.congr_LS {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnValLoanFrac (GF := GF) L₀ S₀ ρ₀ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L₁ S₁ ρ₁ f_bor f_loan v v_llbc hv :=
  (OwnValLoanFrac.congr_loanMap hL).trans <|
    (OwnValLoanFrac.congr_shrCtx fun ℓ hc => hS ℓ (hc.elim
      LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).trans
      (OwnValLoanFrac.congr_env hsym)

theorem OwnValLoanFrac.congr_loanMap_put_ne {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnot : v.containsLoan ℓ = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') S ρ f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_loanMap fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hnot] at hc; cases hc
    simp [hne]

theorem OwnValFrac.congr_loanMap_put_ne {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {ρ : HLLCEnv} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnot : v.containsLoan ℓ = Bool.false) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') S ρ f v v_llbc hv :=
  OwnValFrac.congr_loanMap fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hnot] at hc; cases hc
    simp [hne]

theorem OwnValLoanFrac.congr_shrCtx_put_ne {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {entry? : Option (LLBC.Val × HLLC.Val)} {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnot_l : v.containsLoanShr ℓ = Bool.false)
    (hnot_b : valContainsBorrowShrRes ℓ v = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L (S.put ℓ entry?) ρ f_bor f_loan v v_llbc hv :=
  OwnValLoanFrac.congr_shrCtx fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun heq => by
      subst heq; rcases hc with hl | hb
      · rw [hnot_l] at hl; cases hl
      · rw [hnot_b] at hb; cases hb
    exact (ShrCtx.put_ne S entry? hne).symm

theorem OwnValFrac.congr_shrCtx_put_ne {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {entry? : Option (LLBC.Val × HLLC.Val)} {ρ : HLLCEnv} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnot_l : v.containsLoanShr ℓ = Bool.false)
    (hnot_b : valContainsBorrowShrRes ℓ v = Bool.false) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L (S.put ℓ entry?) ρ f v v_llbc hv :=
  OwnValFrac.congr_shrCtx fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun heq => by
      subst heq; rcases hc with hl | hb
      · rw [hnot_l] at hl; cases hl
      · rw [hnot_b] at hb; cases hb
    exact (ShrCtx.put_ne S entry? hne).symm

/-- Whether every `.loanShr ℓ w` payload inside `v` is evaluable (`valIsEvaluable w = Bool.true`). -/
def sharedLoansEvaluable : LLBCSharp.Val → Bool
  | .loanShr _ w => valIsEvaluable w
  | .pair v₀ v₁ => sharedLoansEvaluable v₀ && sharedLoansEvaluable v₁
  | .left v _ | .right v _ | .borrowMut _ v => sharedLoansEvaluable v
  | _ => Bool.true

theorem sharedLoansEvaluable_of_valHasNoLoanShr {v : LLBCSharp.Val}
    (h : valHasNoLoanShr v = Bool.true) : sharedLoansEvaluable v = Bool.true := by
  induction v <;> simp_all [valHasNoLoanShr, sharedLoansEvaluable]

theorem sharedLoansEvaluable_of_valIsEvaluable {v : LLBCSharp.Val}
    (h : valIsEvaluable v = Bool.true) : sharedLoansEvaluable v = Bool.true := by
  induction v <;> simp_all [valIsEvaluable, sharedLoansEvaluable]

theorem OwnShrPayload.of_valLiveAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv' : HLLC.Val}
    (hshr : sharedLoansEvaluable v = Bool.true)
    (hagree : LLBCSharp.ValLiveAgree v hv hv') :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      OwnShrPayload L S ρ q_amb a f_bor f_loan v v_llbc hv' := by
  induction hagree generalizing q_amb a f_bor f_loan v_llbc with
  | lit _ _ | rawPtr _ _ _ _ | sym _ _ _ | borrowShr _ _ _ | borrowRes _ _ _ => exact .rfl
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ => dsimp only [OwnShrPayload]; exact .rfl
  | borrowMut _ _ ih =>
    simp only [sharedLoansEvaluable] at hshr
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
    iexists a', v_in; iframe Haddr Hptr
    isplitl []; · ipureintro; exact heq
    iapply (ih hshr) $$ Hsub
  | @loanShr ℓ v₀ hv₀ hv₀' h₀ _ =>
    simp only [sharedLoansEvaluable] at hshr
    have heq_hv : hv₀ = hv₀' := ValLiveAgree.eq_of_valIsEvaluable hshr h₀
    subst heq_hv; exact .rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [sharedLoansEvaluable, Bool.and_eq_true] at hshr
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, hhv, hfb, hfl⟩; cases hhv
    iexists u₀, u₁, _, _, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact ⟨rfl, rfl, hfb, hfl⟩
    isplitl [H₀]; · iapply (ih₀ hshr.1) $$ H₀
    · iapply (ih₁ hshr.2) $$ H₁
  | left _ _ ih =>
    simp only [sharedLoansEvaluable] at hshr
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, hhv⟩; cases hhv
    iexists u₀, τ₁', _; iframe Htag Hpad
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iapply (ih hshr) $$ Hsub
  | right _ _ ih =>
    simp only [sharedLoansEvaluable] at hshr
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, hhv⟩; cases hhv
    iexists u₀, τ₀', _; iframe Htag Hpad
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iapply (ih hshr) $$ Hsub

theorem OwnValLoanFrac.of_valLiveAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv' : HLLC.Val}
    (hshr : sharedLoansEvaluable v = Bool.true)
    (hagree : LLBCSharp.ValLiveAgree v hv hv') :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv' := by
  induction hagree generalizing f_bor f_loan v_llbc with
  | lit _ _ | rawPtr _ _ _ _ | sym _ _ _ | borrowShr _ _ _ | borrowRes _ _ _ => exact .rfl
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ => dsimp only [OwnValLoanFrac]; exact .rfl
  | borrowMut _ _ ih =>
    simp only [sharedLoansEvaluable] at hshr
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %heq, Hsub⟩; iexists v_in
    isplitl []; · ipureintro; exact heq
    iapply (ih hshr) $$ Hsub
  | @loanShr ℓ v₀ hv₀ hv₀' h₀ _ =>
    simp only [sharedLoansEvaluable] at hshr
    have heq_hv : hv₀ = hv₀' := ValLiveAgree.eq_of_valIsEvaluable hshr h₀
    subst heq_hv; exact .rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [sharedLoansEvaluable, Bool.and_eq_true] at hshr
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, hhv, hfb, hfl⟩; cases hhv
    iexists u₀, u₁, _, _, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact ⟨rfl, rfl, hfb, hfl⟩
    isplitl [H₀]; · iapply (ih₀ hshr.1) $$ H₀
    · iapply (ih₁ hshr.2) $$ H₁
  | left _ _ ih =>
    simp only [sharedLoansEvaluable] at hshr
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, hhv⟩; cases hhv
    iexists u₀, τ₁', _
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iapply (ih hshr) $$ Hsub
  | right _ _ ih =>
    simp only [sharedLoansEvaluable] at hshr
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, hhv⟩; cases hhv
    iexists u₀, τ₀', _
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iapply (ih hshr) $$ Hsub

theorem OwnValFrac.of_valLiveAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv' : HLLC.Val}
    (hshr : sharedLoansEvaluable v = Bool.true)
    (hagree : LLBCSharp.ValLiveAgree v hv hv') :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ OwnValFrac L S ρ f v v_llbc hv' := by
  unfold OwnValFrac; iintro ⟨%f_loan, H⟩
  iexists f_loan; iapply (OwnValLoanFrac.of_valLiveAgree hshr hagree) $$ H

theorem OwnVal.of_valLiveAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv' : HLLC.Val}
    (hshr : sharedLoansEvaluable v = Bool.true)
    (hagree : LLBCSharp.ValLiveAgree v hv hv') :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ OwnVal L S ρ v v_llbc hv' := by
  unfold OwnVal; iintro ⟨%f, H⟩
  iexists f; iapply (OwnValFrac.of_valLiveAgree hshr hagree) $$ H

/-! ### `EvalVal`, `EvalValDefault`, `CopyValEnv`, `drain_shrTokBag`, `extract_shrLoanTok` -/

theorem OwnValLoanFrac.evalVal?_det {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {hv? : Option HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : LLBCSharp.EvalVal Ω ρ v hv?) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜∀ hv', hv? = some hv' → hv = hv'⌝ := by
  iintro H; icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro; exact hm.evalVal?_det hS heval

theorem OwnValFrac.evalVal?_det {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {hv? : Option HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : LLBCSharp.EvalVal Ω ρ v hv?) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜∀ hv', hv? = some hv' → hv = hv'⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.evalVal?_det hS heval) $$ H

theorem OwnValLoanFrac.evalVal_det {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv' : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : LLBCSharp.EvalVal Ω ρ v (some hv')) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ ⌜hv = hv'⌝ := by
  iintro H; icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro; exact hm.evalVal_det hS heval

theorem OwnValFrac.evalVal_det {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv' : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : LLBCSharp.EvalVal Ω ρ v (some hv')) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜hv = hv'⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.evalVal_det hS heval) $$ H

theorem OwnVal.evalVal_det {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv' : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : LLBCSharp.EvalVal Ω ρ v (some hv')) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜hv = hv'⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.evalVal_det hS heval) $$ H

theorem OwnValLoanFrac.evalVal_exists {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : valIsEvaluable v = Bool.true) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜LLBCSharp.EvalVal Ω ρ v (some hv)⌝ := by
  iintro H; icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro; exact hm.evalVal_exists hS heval

theorem OwnValFrac.evalVal_exists {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : valIsEvaluable v = Bool.true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜LLBCSharp.EvalVal Ω ρ v (some hv)⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.evalVal_exists hS heval) $$ H

theorem OwnVal.evalVal_exists {Ω : State} {ρ : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hS : ShrCtxEvalAgree Ω ρ S) (heval : valIsEvaluable v = Bool.true) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜LLBCSharp.EvalVal Ω ρ v (some hv)⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.evalVal_exists hS heval) $$ H

theorem OwnValLoanFrac.evalValDefault?_valLiveAgree {Ω : State} {ρ : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {hv? : Option HLLC.Val}
    (hS : ShrCtxEvalDefaultAgree Ω ρ S) (heval : LLBCSharp.EvalValDefault Ω ρ v hv?) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜∀ hv_def, hv? = some hv_def → LLBCSharp.ValLiveAgree v hv hv_def⌝ := by
  iintro H; icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro; exact hm.evalValDefault?_valLiveAgree hS heval

theorem OwnValFrac.evalValDefault?_valLiveAgree {Ω : State} {ρ : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} {hv? : Option HLLC.Val}
    (hS : ShrCtxEvalDefaultAgree Ω ρ S) (heval : LLBCSharp.EvalValDefault Ω ρ v hv?) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜∀ hv_def, hv? = some hv_def → LLBCSharp.ValLiveAgree v hv hv_def⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.evalValDefault?_valLiveAgree hS heval) $$ H

theorem OwnValLoanFrac.evalValDefault_valLiveAgree {Ω : State} {ρ : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv_def : HLLC.Val}
    (hS : ShrCtxEvalDefaultAgree Ω ρ S) (heval : LLBCSharp.EvalValDefault Ω ρ v (some hv_def)) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜LLBCSharp.ValLiveAgree v hv hv_def⌝ := by
  iintro H; icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro; exact hm.evalValDefault_valLiveAgree hS heval

theorem OwnValFrac.evalValDefault_valLiveAgree {Ω : State} {ρ : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv_def : HLLC.Val}
    (hS : ShrCtxEvalDefaultAgree Ω ρ S) (heval : LLBCSharp.EvalValDefault Ω ρ v (some hv_def)) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ ⌜LLBCSharp.ValLiveAgree v hv hv_def⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.evalValDefault_valLiveAgree hS heval) $$ H

theorem OwnVal.evalValDefault_valLiveAgree {Ω : State} {ρ : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv hv_def : HLLC.Val}
    (hS : ShrCtxEvalDefaultAgree Ω ρ S) (heval : LLBCSharp.EvalValDefault Ω ρ v (some hv_def)) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢ ⌜LLBCSharp.ValLiveAgree v hv hv_def⌝ := by
  unfold OwnVal; iintro ⟨%_, H⟩; iapply (OwnValFrac.evalValDefault_valLiveAgree hS heval) $$ H

theorem CopyValEnv.lookup?_sym_of_not_fresh {m : SymMode} {S_env : EnvState}
    {v v' : LLBCSharp.Val} {ρ' : HLLCEnv}
    (hcopy : LLBCSharp.CopyValEnv m S_env v v' ρ')
    {σ : SymId} (hnotFresh : ¬ S_env.FreshSym σ) :
    ρ'.lookup? (symVar σ) = S_env.ρ.lookup? (symVar σ) := by
  induction hcopy with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hnotFresh
  | @pair S_env _ _ _ _ ρ₁ _ _ _ _ ih₀ ih₁ =>
    have h₁ : ¬ (S_env.stepTo S_env.Ω ρ₁).FreshSym σ := hnotFresh
    exact (ih₁ h₁).trans (ih₀ hnotFresh)
  | @sym S_env σ₀ σ' τ hv _ hfresh _ =>
    have hne : symVar σ ≠ symVar σ' := fun h => by
      have heq := LLBCSharp.symVar_inj.mp h
      subst heq; exact hnotFresh hfresh
    simp [LLBCSharp.HLLCEnv.lookup?_set, hne]

theorem CopyValEnv.lookup?_sym_of_not_containsSym {m : SymMode} {S_env : EnvState}
    {v v' : LLBCSharp.Val} {ρ' : HLLCEnv}
    (hcopy : LLBCSharp.CopyValEnv m S_env v v' ρ')
    {σ : SymId} (hnot : v'.containsSym σ = Bool.false) :
    ρ'.lookup? (symVar σ) = S_env.ρ.lookup? (symVar σ) := by
  induction hcopy with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hnot
  | pair _ _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at hnot
    exact (ih₁ hnot.2).trans (ih₀ hnot.1)
  | @sym S_env σ₀ σ' τ hv _ _ _ =>
    have hne : symVar σ ≠ symVar σ' := fun h => by
      have heq := LLBCSharp.symVar_inj.mp h
      subst heq; simp [LLBCSharp.Val.containsSym] at hnot
    simp [LLBCSharp.HLLCEnv.lookup?_set, hne]

theorem OwnShrPayload.copyValEnv {m : SymMode} {S_env : EnvState} {v v' : LLBCSharp.Val}
    {ρ' : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcopy : LLBCSharp.CopyValEnv m S_env v v' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnShrPayload (GF := GF) L S S_env.ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ∃ v_llbc',
        ⌜LLBC.CopyVal v_llbc v_llbc'⌝ ∗
        OwnShrPayload L S ρ' q_amb a f_bor.half f_loan v v_llbc hv ∗
        OwnValLoanFrac L S ρ' f_bor.half FracMap.empty v' v_llbc' hv := by
  induction hcopy generalizing q_amb a f_bor f_loan v_llbc hv with
  | scalar _ l =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%hp, Hc⟩; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    iexists (.lit (toLLBCLit l)); rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact .scalar _
    isplitl [Hc]
    · iframe Hc; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | rawPtr _ bi off _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%hp, Hc⟩; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    iexists (.rawPtr bi off); rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact .rawPtr bi off
    isplitl [Hc]
    · iframe Hc; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | sharedBorrow _ ℓ τ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr, Hc⟩
    rcases hp with ⟨rfl, hSℓ, rfl, rfl, rfl⟩
    icases (shrLoanTokFrac_half (GF := GF)).mp $$ Hshr with ⟨H₁, H₂⟩
    have hhalf : q.toShrFrac.half = q.half.toShrFrac := Subtype.ext rfl
    ihave H₁' : shrLoanTokFrac (GF := GF) (L ℓ) q.half.toShrFrac u_pl $$ [H₁]
    · rw [← hhalf]; iexact H₁
    ihave H₂' : shrLoanTokFrac (GF := GF) (L ℓ) q.half.toShrFrac u_pl $$ [H₂]
    · rw [← hhalf]; iexact H₂
    iexists (.borrowShr (L ℓ)); rw [FracMap.half_single, hhalf]
    isplitl []; · ipureintro; exact .sharedBorrow _
    isplitl [H₁' Hc]
    · iexists q.half, a_pl, u_pl, hv; iframe H₁' Haddr Hc; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩
    · iexists q.half, a_pl, u_pl, hv; iframe H₂' Haddr; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩
  | sharedLoan _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hSℓ, hfl⟩
    icases (ih fun σ hc => hclosed σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub with ⟨%u', %hc, H₁, H₂⟩
    iexists u'
    isplitl []; · ipureintro; exact .sharedLoan hc
    iframe H₂
    iexists q_k, q_o, v_in, fl_in; iframe Haddr H₁
    ipureintro; exact ⟨hq, rfl, hSℓ, hfl⟩
  | sumLeft _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases (ih fun σ hc => hclosed σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub with ⟨%u', %hc, H₁, H₂⟩
    iexists (.left u' τ₁')
    isplitl []; · ipureintro; exact .sumLeft hc
    isplitl [Htag H₁ Hpad]
    · iexists u₀, τ₁', h₀; iframe Htag H₁ Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · iexists u', τ₁', h₀; iframe H₂; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | sumRight _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases (ih fun σ hc => hclosed σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub with ⟨%u', %hc, H₁, H₂⟩
    iexists (.right u' τ₀')
    isplitl []; · ipureintro; exact .sumRight hc
    isplitl [Htag H₁ Hpad]
    · iexists u₀, τ₀', h₀; iframe Htag H₁ Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · iexists u', τ₀', h₀; iframe H₂; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | @pair S_env v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ hcopy₀ hcopy₁ hdisj ih₀ ih₁ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    have hc₀ : ∀ σ, v₀.containsSym σ = Bool.true → ¬ S_env.FreshSym σ := fun σ h =>
      hclosed σ (by simp [LLBCSharp.Val.containsSym, h])
    have hc₁ : ∀ σ, v₁.containsSym σ = Bool.true → ¬ (S_env.stepTo S_env.Ω ρ₁).FreshSym σ :=
      fun σ h => hclosed σ (by simp [LLBCSharp.Val.containsSym, h])
    icases ih₀ hc₀ $$ H₀ with ⟨%u'₀, %hllbc₀, Hv₀, Hv'₀⟩
    ihave H₁' := OwnShrPayload.congr_env
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_fresh hcopy₀ (hc₁ σ h)).symm) $$ H₁
    dsimp only [EnvState.stepTo] at ih₁
    icases ih₁ hc₁ $$ H₁' with ⟨%u'₁, %hllbc₁, Hv₁, Hv'₁⟩
    ihave Hv₀' := OwnShrPayload.congr_env (ρ₀ := ρ₁)
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_fresh hcopy₁ (hc₀ σ h)).symm) $$ Hv₀
    ihave Hv'₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁)
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ h)).symm) $$ Hv'₀
    iexists (.pair u'₀ u'₁); rw [FracMap.half_add]
    isplitl []; · ipureintro; exact .pair hllbc₀ hllbc₁
    isplitl [Hv₀' Hv₁]
    · iexists u₀, u₁, h₀, h₁, fb₀.half, fb₁.half, fl₀, fl₁
      iframe Hv₀' Hv₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · iexists u'₀, u'₁, h₀, h₁, fb₀.half, fb₁.half, FracMap.empty, FracMap.empty
      iframe Hv'₀' Hv'₁; ipureintro; exact ⟨rfl, rfl, rfl, by simp⟩
  | @sym S_env σ σ' τ hv_s _ hfresh hlook_ρ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%hp, Hc⟩; rcases hp with ⟨hlook, hplain, hsz, rfl, rfl⟩
    rw [hlook] at hlook_ρ; cases hlook_ρ
    have hne : symVar σ ≠ symVar σ' := fun heq => by
      have hσ := LLBCSharp.symVar_inj.mp heq
      subst hσ; exact hclosed σ (by simp [LLBCSharp.Val.containsSym]) hfresh
    iexists v_llbc; rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact hplain.copy_self
    isplitl [Hc]
    · iframe Hc; ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set, hne, hlook], hplain, hsz, rfl, rfl⟩
    · ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set], hplain, hsz, rfl, rfl⟩

theorem OwnValLoanFrac.copyValEnv {m : SymMode} {S_env : EnvState} {v v' : LLBCSharp.Val}
    {ρ' : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f_bor f_loan : FracMap}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcopy : LLBCSharp.CopyValEnv m S_env v v' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnValLoanFrac (GF := GF) L S S_env.ρ f_bor f_loan v v_llbc hv ⊢
      ∃ v_llbc',
        ⌜LLBC.CopyVal v_llbc v_llbc'⌝ ∗
        OwnValLoanFrac L S ρ' f_bor.half f_loan v v_llbc hv ∗
        OwnValLoanFrac L S ρ' f_bor.half FracMap.empty v' v_llbc' hv := by
  induction hcopy generalizing f_bor f_loan v_llbc hv with
  | scalar _ l =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    iexists (.lit (toLLBCLit l)); rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact .scalar _
    isplitl [] <;> (ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩)
  | rawPtr _ bi off _ =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    iexists (.rawPtr bi off); rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact .rawPtr bi off
    isplitl [] <;> (ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩)
  | sharedBorrow _ ℓ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
    rcases hp with ⟨rfl, hSℓ, rfl, rfl, rfl⟩
    icases (shrLoanTokFrac_half (GF := GF)).mp $$ Hshr with ⟨H₁, H₂⟩
    have hhalf : q.toShrFrac.half = q.half.toShrFrac := Subtype.ext rfl
    ihave H₁' : shrLoanTokFrac (GF := GF) (L ℓ) q.half.toShrFrac u_pl $$ [H₁]
    · rw [← hhalf]; iexact H₁
    ihave H₂' : shrLoanTokFrac (GF := GF) (L ℓ) q.half.toShrFrac u_pl $$ [H₂]
    · rw [← hhalf]; iexact H₂
    iexists (.borrowShr (L ℓ)); rw [FracMap.half_single, hhalf]
    isplitl []; · ipureintro; exact .sharedBorrow _
    isplitl [H₁']
    · iexists q.half, a_pl, u_pl, hv; iframe H₁' Haddr; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩
    · iexists q.half, a_pl, u_pl, hv; iframe H₂' Haddr; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩
  | sharedLoan hcopy_in _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hSℓ, hfl⟩
    icases (OwnShrPayload.copyValEnv hcopy_in fun σ hc => hclosed σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub with ⟨%u', %hc, H₁, H₂⟩
    iexists u'
    isplitl []; · ipureintro; exact .sharedLoan hc
    iframe H₂
    iexists q_k, q_o, a, v_in, fl_in; iframe Haddr H₁
    ipureintro; exact ⟨hq, rfl, hSℓ, hfl⟩
  | sumLeft _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases (ih fun σ hc => hclosed σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub with ⟨%u', %hc, H₁, H₂⟩
    iexists (.left u' τ₁')
    isplitl []; · ipureintro; exact .sumLeft hc
    isplitl [H₁]
    · iexists u₀, τ₁', h₀; iframe H₁; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · iexists u', τ₁', h₀; iframe H₂; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | sumRight _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases (ih fun σ hc => hclosed σ (by simpa [LLBCSharp.Val.containsSym] using hc)) $$ Hsub with ⟨%u', %hc, H₁, H₂⟩
    iexists (.right u' τ₀')
    isplitl []; · ipureintro; exact .sumRight hc
    isplitl [H₁]
    · iexists u₀, τ₀', h₀; iframe H₁; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · iexists u', τ₀', h₀; iframe H₂; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | @pair S_env v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ hcopy₀ hcopy₁ hdisj ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    have hc₀ : ∀ σ, v₀.containsSym σ = Bool.true → ¬ S_env.FreshSym σ := fun σ h =>
      hclosed σ (by simp [LLBCSharp.Val.containsSym, h])
    have hc₁ : ∀ σ, v₁.containsSym σ = Bool.true → ¬ (S_env.stepTo S_env.Ω ρ₁).FreshSym σ :=
      fun σ h => hclosed σ (by simp [LLBCSharp.Val.containsSym, h])
    icases ih₀ hc₀ $$ H₀ with ⟨%u'₀, %hllbc₀, Hv₀, Hv'₀⟩
    ihave H₁' := OwnValLoanFrac.congr_env
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_fresh hcopy₀ (hc₁ σ h)).symm) $$ H₁
    dsimp only [EnvState.stepTo] at ih₁
    icases ih₁ hc₁ $$ H₁' with ⟨%u'₁, %hllbc₁, Hv₁, Hv'₁⟩
    ihave Hv₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁)
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_fresh hcopy₁ (hc₀ σ h)).symm) $$ Hv₀
    ihave Hv'₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁)
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ h)).symm) $$ Hv'₀
    iexists (.pair u'₀ u'₁); rw [FracMap.half_add]
    isplitl []; · ipureintro; exact .pair hllbc₀ hllbc₁
    isplitl [Hv₀' Hv₁]
    · iexists u₀, u₁, h₀, h₁, fb₀.half, fb₁.half, fl₀, fl₁
      iframe Hv₀' Hv₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · iexists u'₀, u'₁, h₀, h₁, fb₀.half, fb₁.half, FracMap.empty, FracMap.empty
      iframe Hv'₀' Hv'₁; ipureintro; exact ⟨rfl, rfl, rfl, by simp⟩
  | @sym S_env σ σ' τ hv_s _ hfresh hlook_ρ =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨hlook, hplain, hsz, rfl, rfl⟩
    rw [hlook] at hlook_ρ; cases hlook_ρ
    have hne : symVar σ ≠ symVar σ' := fun heq => by
      have hσ := LLBCSharp.symVar_inj.mp heq
      subst hσ; exact hclosed σ (by simp [LLBCSharp.Val.containsSym]) hfresh
    iexists v_llbc; rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact hplain.copy_self
    isplitl []
    · ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set, hne, hlook], hplain, hsz, rfl, rfl⟩
    · ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set], hplain, hsz, rfl, rfl⟩

theorem OwnValFrac.copyValEnv {m : SymMode} {S_env : EnvState} {v v' : LLBCSharp.Val}
    {ρ' : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcopy : LLBCSharp.CopyValEnv m S_env v v' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnValFrac (GF := GF) L S S_env.ρ f v v_llbc hv ⊢
      ∃ v_llbc',
        ⌜LLBC.CopyVal v_llbc v_llbc'⌝ ∗
        OwnValFrac L S ρ' f.half v v_llbc hv ∗
        OwnValFrac L S ρ' f.half v' v_llbc' hv := by
  unfold OwnValFrac
  iintro ⟨%f_loan, H⟩
  icases (OwnValLoanFrac.copyValEnv hcopy hclosed) $$ H with ⟨%v_llbc', %hc, H₁, H₂⟩
  iexists v_llbc'; isplitl []; · ipureintro; exact hc
  isplitl [H₁]; · iexists f_loan; iexact H₁
  · iexists FracMap.empty; iexact H₂

theorem OwnVal.copyValEnv {m : SymMode} {S_env : EnvState} {v v' : LLBCSharp.Val}
    {ρ' : HLLCEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hcopy : LLBCSharp.CopyValEnv m S_env v v' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnVal (GF := GF) L S S_env.ρ v v_llbc hv ⊢
      ∃ v_llbc',
        ⌜LLBC.CopyVal v_llbc v_llbc'⌝ ∗
        OwnVal L S ρ' v v_llbc hv ∗
        OwnVal L S ρ' v' v_llbc' hv := by
  unfold OwnVal
  iintro ⟨%f, H⟩
  icases (OwnValFrac.copyValEnv hcopy hclosed) $$ H with ⟨%v_llbc', %hc, H₁, H₂⟩
  iexists v_llbc'; isplitl []; · ipureintro; exact hc
  isplitl [H₁]; · iexists f.half; iexact H₁
  · iexists f.half; iexact H₂

theorem OwnShrPayload.drain_shrTokBag {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ls : List LLBCSharp.Loan} (hnodup : ls.Nodup)
    (hcov : ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.true → ℓ ∈ ls) :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      shrTokBag L S f_bor ls := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, %hf, _⟩, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | bot _ | loanMut _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, %hf, _⟩, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, %hf, _⟩, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | ignored _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, _, %hf, _⟩, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %_, %_, %fb₀, %fb₁, %_, %_, ⟨_, _, %hf, _⟩, H₀, H₁⟩; subst hf
    icases ih₀ (fun ℓ h => hcov ℓ (by simp [valContainsBorrowShrRes, h])) $$ H₀ with Hb₀
    icases ih₁ (fun ℓ h => hcov ℓ (by simp [valContainsBorrowShrRes, h])) $$ H₁ with Hb₁
    iapply (shrTokBag_add L S fb₀ fb₁ ls).mpr; iframe Hb₀ Hb₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, _, _, H, _⟩; iapply (ih hcov) $$ H
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, _, _, _, H⟩; iapply (ih hcov) $$ H
  | loanShr _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, _, _, H⟩; iapply (ih hcov) $$ H
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    have hmem : ℓ₀ ∈ ls := hcov ℓ₀ (by simp [valContainsBorrowShrRes])
    dsimp only [OwnShrPayload]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨_, %hS₀, _, %hf, _⟩, Hshr, #Haddr, _⟩; subst hf
    iapply (shrTokBag_single hmem hnodup).mpr
    dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hS₀

theorem OwnValLoanFrac.drain_shrTokBag {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ls : List LLBCSharp.Loan} (hnodup : ls.Nodup)
    (hcov : ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.true → ℓ ∈ ls) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢ shrTokBag L S f_bor ls := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, _, %hf, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | bot _ | loanMut _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, %hf, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, %hf, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | ignored _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, _, %hf, _⟩; subst hf
    iapply (shrTokBag_empty (GF := GF) L S ls)
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %_, %fb₀, %fb₁, %_, %_, ⟨_, _, %hf, _⟩, H₀, H₁⟩; subst hf
    icases ih₀ (fun ℓ h => hcov ℓ (by simp [valContainsBorrowShrRes, h])) $$ H₀ with Hb₀
    icases ih₁ (fun ℓ h => hcov ℓ (by simp [valContainsBorrowShrRes, h])) $$ H₁ with Hb₁
    iapply (shrTokBag_add L S fb₀ fb₁ ls).mpr; iframe Hb₀ Hb₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, _, H⟩; iapply (ih hcov) $$ H
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, H⟩; iapply (ih hcov) $$ H
  | loanShr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, %_, _, _, H⟩
    iapply (OwnShrPayload.drain_shrTokBag (GF := GF) hnodup
      (fun ℓ h => hcov ℓ (by simpa [valContainsBorrowShrRes] using h))) $$ H
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    have hmem : ℓ₀ ∈ ls := hcov ℓ₀ (by simp [valContainsBorrowShrRes])
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨_, %hS₀, _, %hf, _⟩, Hshr, #Haddr⟩; subst hf
    iapply (shrTokBag_single hmem hnodup).mpr
    dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hS₀

theorem OwnValFrac.drain_shrTokBag {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ls : List LLBCSharp.Loan} (hnodup : ls.Nodup)
    (hcov : ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.true → ℓ ∈ ls) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢ shrTokBag L S f ls := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; iapply (OwnValLoanFrac.drain_shrTokBag hnodup hcov) $$ H

theorem OwnShrPayload.extract_shrLoanTok {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (ℓ : LLBCSharp.Loan) :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      optShrTok L S ℓ (f_bor ℓ) ∗
      (optShrTok L S ℓ (f_bor ℓ) -∗
        OwnShrPayload L S ρ q_amb a f_bor f_loan v v_llbc hv) := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨%h1, %h2, %hf, %h4⟩, Hc⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; iframe Hc; ipureintro; exact ⟨h1, h2, rfl, h4⟩
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨%h1, %h2, %h3, %hf, %h5⟩, Hc⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; iframe Hc; ipureintro; exact ⟨h1, h2, h3, rfl, h5⟩
  | ignored _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨%h1, %h2, %h3, %h4, %hf, %h6⟩, Hc⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; iframe Hc; ipureintro; exact ⟨h1, h2, h3, h4, rfl, h6⟩
  | bot _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%τ', ⟨%h1, %h2, %hf, %h4⟩, Hc⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; iexists τ'; iframe Hc; ipureintro; exact ⟨h1, h2, rfl, h4⟩
  | loanMut _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%τ', ⟨%h1, %h2, %hf, %h4⟩, #Haddr⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; iexists τ'; iframe Haddr; ipureintro; exact ⟨h1, h2, rfl, h4⟩
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ $$ H₀ with ⟨Ht₀, Hc₀⟩
    icases ih₁ $$ H₁ with ⟨Ht₁, Hc₁⟩
    isplitl [Ht₀ Ht₁]
    · rw [FracMap.add_apply]; iapply (optShrTok_split L S ℓ (fb₀ ℓ) (fb₁ ℓ)).mpr; iframe Ht₀ Ht₁
    · iintro Htok
      rw [FracMap.add_apply]
      icases (optShrTok_split L S ℓ (fb₀ ℓ) (fb₁ ℓ)).mp $$ Htok with ⟨Htok₀, Htok₁⟩
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      isplitl [Hc₀ Htok₀]; · iapply Hc₀ $$ Htok₀
      · iapply Hc₁ $$ Htok₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%u₀, %τ', %h₀, %hp, Htag, H₀, Hpad⟩
    icases ih $$ H₀ with ⟨Ht, Hc⟩
    isplitl [Ht]; · iexact Ht
    · iintro Htok; iexists u₀, τ', h₀; iframe Htag Hpad
      isplitl []; · ipureintro; exact hp
      iapply Hc $$ Htok
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, H⟩
    icases ih $$ H with ⟨Ht, Hc⟩
    isplitl [Ht]; · iexact Ht
    · iintro Htok; iexists a', v_in; iframe Haddr Hptr
      isplitl []; · ipureintro; exact heq
      iapply Hc $$ Htok
  | loanShr _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, H⟩
    icases ih $$ H with ⟨Ht, Hc⟩
    isplitl [Ht]; · iexact Ht
    · iintro Htok; iexists q_k, q_o, v_in, fl_in; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply Hc $$ Htok
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    by_cases heq : ℓ₀ = ℓ
    · subst heq
      dsimp only [OwnShrPayload]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hvll, %hS₀, %hhv, %hf, %hfl⟩, Hshr, #Haddr, Hc⟩; subst hf
      simp only [FracMap.single_apply, beq_self_eq_true, ↓reduceIte]
      dsimp only [optShrTok]
      isplitl [Hshr]
      · iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hS₀
      · iintro ⟨%a', %u', %hv', %hS', Hshr', #Haddr'⟩
        rw [hS₀] at hS'; cases hS'
        iexists q, a', u_pl, hv_s; iframe Hshr' Haddr' Hc
        ipureintro; exact ⟨hvll, hS₀, hhv, rfl, hfl⟩
    · dsimp only [OwnShrPayload]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hvll, %hS₀, %hhv, %hf, %hfl⟩, Hshr, #Haddr, Hc⟩; subst hf
      have hne : ℓ ≠ ℓ₀ := Ne.symm heq
      simp only [FracMap.single_apply, beq_iff_eq, hne, ↓reduceIte]
      dsimp only [optShrTok]
      isplitl []; · ipureintro; trivial
      · iintro _; iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr Hc
        ipureintro; exact ⟨hvll, hS₀, hhv, rfl, hfl⟩

theorem OwnValLoanFrac.extract_shrLoanTok {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (ℓ : LLBCSharp.Loan) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      optShrTok L S ℓ (f_bor ℓ) ∗
      (optShrTok L S ℓ (f_bor ℓ) -∗
        OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv) := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%h1, %h2, %hf, %h4⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; ipureintro; exact ⟨h1, h2, rfl, h4⟩
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%h1, %h2, %h3, %hf, %h5⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; ipureintro; exact ⟨h1, h2, h3, rfl, h5⟩
  | ignored _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%h1, %h2, %h3, %h4, %hf, %h6⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; ipureintro; exact ⟨h1, h2, h3, h4, rfl, h6⟩
  | bot _ | loanMut _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%τ', %h1, %h2, %hf, %h4⟩; subst hf
    dsimp only [FracMap.empty, optShrTok]
    isplitl []; · ipureintro; trivial
    · iintro _; iexists τ'; ipureintro; exact ⟨h1, h2, rfl, h4⟩
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ $$ H₀ with ⟨Ht₀, Hc₀⟩
    icases ih₁ $$ H₁ with ⟨Ht₁, Hc₁⟩
    isplitl [Ht₀ Ht₁]
    · rw [FracMap.add_apply]; iapply (optShrTok_split L S ℓ (fb₀ ℓ) (fb₁ ℓ)).mpr; iframe Ht₀ Ht₁
    · iintro Htok
      rw [FracMap.add_apply]
      icases (optShrTok_split L S ℓ (fb₀ ℓ) (fb₁ ℓ)).mp $$ Htok with ⟨Htok₀, Htok₁⟩
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      isplitl [Hc₀ Htok₀]; · iapply Hc₀ $$ Htok₀
      · iapply Hc₁ $$ Htok₁
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%u₀, %τ', %h₀, %hp, H₀⟩
    icases ih $$ H₀ with ⟨Ht, Hc⟩
    isplitl [Ht]; · iexact Ht
    · iintro Htok; iexists u₀, τ', h₀
      isplitl []; · ipureintro; exact hp
      iapply Hc $$ Htok
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%v_in, %heq, H⟩
    icases ih $$ H with ⟨Ht, Hc⟩
    isplitl [Ht]; · iexact Ht
    · iintro Htok; iexists v_in
      isplitl []; · ipureintro; exact heq
      iapply Hc $$ Htok
  | loanShr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, H⟩
    icases (OwnShrPayload.extract_shrLoanTok ℓ) $$ H with ⟨Ht, Hc⟩
    isplitl [Ht]; · iexact Ht
    · iintro Htok; iexists q_k, q_o, a, v_in, fl_in; iframe Haddr
      isplitl []; · ipureintro; exact hp
      iapply Hc $$ Htok
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    by_cases heq : ℓ₀ = ℓ
    · subst heq
      dsimp only [OwnValLoanFrac]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hvll, %hS₀, %hhv, %hf, %hfl⟩, Hshr, #Haddr⟩; subst hf
      simp only [FracMap.single_apply, beq_self_eq_true, ↓reduceIte]
      dsimp only [optShrTok]
      isplitl [Hshr]
      · iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hS₀
      · iintro ⟨%a', %u', %hv', %hS', Hshr', #Haddr'⟩
        rw [hS₀] at hS'; cases hS'
        iexists q, a', u_pl, hv_s; iframe Hshr' Haddr'
        ipureintro; exact ⟨hvll, hS₀, hhv, rfl, hfl⟩
    · dsimp only [OwnValLoanFrac]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hvll, %hS₀, %hhv, %hf, %hfl⟩, Hshr, #Haddr⟩; subst hf
      have hne : ℓ ≠ ℓ₀ := Ne.symm heq
      simp only [FracMap.single_apply, beq_iff_eq, hne, ↓reduceIte]
      dsimp only [optShrTok]
      isplitl []; · ipureintro; trivial
      · iintro _; iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr
        ipureintro; exact ⟨hvll, hS₀, hhv, rfl, hfl⟩

theorem OwnValFrac.extract_shrLoanTok {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (ℓ : LLBCSharp.Loan) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      optShrTok L S ℓ (f ℓ) ∗
      (optShrTok L S ℓ (f ℓ) -∗ OwnValFrac L S ρ f v v_llbc hv) := by
  unfold OwnValFrac; iintro ⟨%f_loan, H⟩
  icases (OwnValLoanFrac.extract_shrLoanTok ℓ) $$ H with ⟨Ht, Hc⟩
  iframe Ht; iintro Ht'; iexists f_loan; iapply Hc $$ Ht'

/-! ### Hole Focusing Outside Shared Values (`vh.insideSharedValue = Bool.false`) -/

theorem OwnValLoanFrac.lookup_update_acc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        OwnValLoanFrac L S ρ fb_u fl_u u u_llbc hu ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : HLLCEnv)
           w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))⌝ -∗
          OwnValLoanFrac L' S' ρ' fb_w fl_w w w_llbc hw -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              hllcValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValLoanFrac L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv') := by
  induction vh generalizing u with
  | here =>
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook
    iintro Hv
    iexists v_llbc, hv, f_bor, FracMap.empty, f_loan, FracMap.empty
    isplitl []
    · ipureintro; refine ⟨rfl, rfl, by simp, by simp, fun ℓ hs => by simp at hs⟩
    isplitl [Hv]; · iexact Hv
    · iintro %L' %S' %ρ' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, _⟩ Hw
      simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd
      iexists w_llbc, hw
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      rw [FracMap.add_empty, FracMap.add_empty]; iexact Hw
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.ValHole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    · -- `.fst`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ v₁ hpair; cases hlook
      iintro Hv
      icases ih hpair hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u₀_llbc, %v₁_llbc, %hu₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hu₀, Hv₁⟩
      rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
      icases OwnValLoanFrac.frac_loan_isSome_iff $$ Hv₁ with %hfl₁_dom
      iexists u₀_llbc, hu₀, fb₀, (FracMap.add fb₁ fb_ctx₀), fl₀, (FracMap.add fl₁ fl_ctx₀)
      isplitl []
      · ipureintro
        refine ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [hllcValLookup?, hhlook],
          by rw [hfbp, FracMap.add_assoc],
          by rw [hflp, FracMap.add_assoc], ?_⟩
        intro ℓ hs
        rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hpair
        simp only [LLBCSharp.Val.countLoanShr] at hle_p
        rcases hs with hs₁ | hs₀
        · rw [hfl₁_dom ℓ] at hs₁
          have hp₁ := val_countLoanShr_pos_iff.mp hs₁; omega
        · have hlt := hcnt₀ ℓ hs₀
          simp only [LLBCSharp.Val.countLoanShr] at hlt; omega
      isplitl [Hu₀]; · iexact Hu₀
      · iintro %L' %S' %ρ' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₁ : ∀ σ, v₁.containsSym σ = Bool.true → ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        ihave Hv₁' := OwnValLoanFrac.congr_LS hL₁ hS₁ hsym₁ $$ Hv₁
        icases Hclose₀ $$ %L' %S' %ρ' %(.pair w v₁) %(.pair w_llbc v₁_llbc) %(.pair hw hv₁)
            %(FracMap.add fb_w fb₁) %(FracMap.add fl_w fl₁) %v' [] [Hw Hv₁'] with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym⟩
        · dsimp only [OwnValLoanFrac]
          iexists w_llbc, v₁_llbc, hw, hv₁, fb_w, fb₁, fl_w, fl₁
          iframe Hw Hv₁'; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc', hv'
          isplitl []
          · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [hllcValUpdate?, hhlook, hh_upd']⟩
          rw [← FracMap.add_assoc, ← FracMap.add_assoc]; iexact Hv'
    · -- `.snd`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ u₁ hpair; cases hlook
      iintro Hv
      icases ih hpair hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%v₀_llbc, %u₁_llbc, %hv₀, %hu₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hv₀, Hu₁⟩
      rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
      icases OwnValLoanFrac.frac_loan_isSome_iff $$ Hv₀ with %hfl₀_dom
      iexists u₁_llbc, hu₁, fb₁, (FracMap.add fb₀ fb_ctx₀), fl₁, (FracMap.add fl₀ fl_ctx₀)
      isplitl []
      · ipureintro
        refine ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [hllcValLookup?, hhlook],
          by rw [hfbp, FracMap.add_comm fb₀ fb₁, FracMap.add_assoc],
          by rw [hflp, FracMap.add_comm fl₀ fl₁, FracMap.add_assoc], ?_⟩
        intro ℓ hs
        rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hpair
        simp only [LLBCSharp.Val.countLoanShr] at hle_p
        rcases hs with hs₁ | hs₀
        · rw [hfl₀_dom ℓ] at hs₁
          have hp₀ := val_countLoanShr_pos_iff.mp hs₁; omega
        · have hlt := hcnt₀ ℓ hs₀
          simp only [LLBCSharp.Val.countLoanShr] at hlt; omega
      isplitl [Hu₁]; · iexact Hu₁
      · iintro %L' %S' %ρ' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₀ : ∀ σ, v₀.containsSym σ = Bool.true → ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        ihave Hv₀' := OwnValLoanFrac.congr_LS hL₀ hS₀ hsym₀ $$ Hv₀
        icases Hclose₀ $$ %L' %S' %ρ' %(.pair v₀ w) %(.pair v₀_llbc w_llbc) %(.pair hv₀ hw)
            %(FracMap.add fb₀ fb_w) %(FracMap.add fl₀ fl_w) %v' [] [Hv₀' Hw] with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym⟩
        · dsimp only [OwnValLoanFrac]
          iexists v₀_llbc, w_llbc, hv₀, hw, fb₀, fb_w, fl₀, fl_w
          iframe Hv₀' Hw; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc', hv'
          isplitl []
          · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [hllcValUpdate?, hhlook, hh_upd']⟩
          rw [← FracMap.add_assoc, FracMap.add_comm fb_w fb₀,
              ← FracMap.add_assoc, FracMap.add_comm fl_w fl₀]
          iexact Hv'
    · -- `.left`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₁ hleft; cases hlook
      iintro Hv
      icases ih hleft hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u_llbc, %τ₁', %hu, %hp_sum, Hu⟩
      rcases hp_sum with ⟨rfl, hsz, rfl⟩
      iexists u_llbc, hu, fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [hllcValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hleft] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %(.left w τ₁) %(.left w_llbc τ₁') %(.inl hw)
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₁', hw; iframe Hw; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [hllcValUpdate?, hhlook, hh_upd']⟩
          iexact Hv'
    · -- `.right`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₀ hright; cases hlook
      iintro Hv
      icases ih hright hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u_llbc, %τ₀', %hu, %hp_sum, Hu⟩
      rcases hp_sum with ⟨rfl, hsz, rfl⟩
      iexists u_llbc, hu, fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [hllcValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hright] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %(.right w τ₀) %(.right w_llbc τ₀') %(.inr hw)
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₀', hw; iframe Hw; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [hllcValUpdate?, hhlook, hh_upd']⟩
          iexact Hv'
    · -- `.borrowMut`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ u₀ hbm; cases hlook
      iintro Hv
      icases ih hbm hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u_llbc, %heq_p, Hu⟩; subst heq_p
      iexists u_llbc, hp, fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [hllcValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hbm] at hupd
        have hLℓ : L' ℓ = L ℓ := hL ℓ (val_lookup_containsLoan hbm (by simp [LLBCSharp.Val.containsLoan]))
        icases Hclose₀ $$ %L' %S' %ρ' %(.borrowMut ℓ w) %(.borrowMut (L ℓ) w_llbc) %hw
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc; iframe Hw; ipureintro; rw [hLℓ]
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [hllcValUpdate?, hh_upd']⟩
          iexact Hv'
    · -- `.loanShr` impossible since `hnotShr`
      simp [LLBCSharp.ValStep.isShared] at hnotShr

theorem OwnValFrac.lookup_update_acc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f : FracMap} {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ∃ u_llbc hu f_u f_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv vh = some hu ∧ f = FracMap.add f_u f_ctx⌝ ∗
        OwnValFrac L S ρ f_u u u_llbc hu ∗
        (∀ w w_llbc hw f_w v', ⌜v.update vh w = some v'⌝ -∗
          OwnValFrac L S ρ f_w w w_llbc hw -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              hllcValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValFrac L S ρ (FracMap.add f_w f_ctx) v' v_llbc' hv') := by
  unfold OwnValFrac
  iintro ⟨%f_loan, Hv⟩
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hvl, %hhl, %hfb, %_, %_⟩, Hu, Hclose⟩
  iexists u_llbc, hu, fb_u, fb_ctx
  isplitl []; · ipureintro; exact ⟨hvl, hhl, hfb⟩
  isplitl [Hu]; · iexists fl_u; iexact Hu
  · iintro %w %w_llbc %hw %f_w %v' %hupd ⟨%fl_w, Hw⟩
    icases Hclose $$ %L %S %ρ %w %w_llbc %hw %f_w %fl_w %v' [] Hw with
      ⟨%v_llbc', %hv', %hres, Hv'⟩
    · ipureintro; exact ⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact hres
    iexists (FracMap.add fl_w fl_ctx); iexact Hv'

theorem OwnVal.lookup_update_acc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnVal (GF := GF) L S ρ v v_llbc hv ⊢
      ∃ u_llbc hu,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv vh = some hu⌝ ∗
        OwnVal L S ρ u u_llbc hu ∗
        (∀ w w_llbc hw v', ⌜v.update vh w = some v'⌝ -∗
          OwnVal L S ρ w w_llbc hw -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              hllcValUpdate? hv vh hw = some hv'⌝ ∗
            OwnVal L S ρ v' v_llbc' hv') := by
  unfold OwnVal
  iintro ⟨%f, Hv⟩
  icases (OwnValFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_llbc, %hu, %f_u, %f_ctx, ⟨%hvl, %hhl, _⟩, Hu, Hclose⟩
  iexists u_llbc, hu
  isplitl []; · ipureintro; exact ⟨hvl, hhl⟩
  isplitl [Hu]; · iexists f_u; iexact Hu
  · iintro %w %w_llbc %hw %v' %hupd ⟨%f_w, Hw⟩
    icases Hclose $$ %w %w_llbc %hw %f_w %v' %hupd Hw with ⟨%v_llbc', %hv', %hres, Hv'⟩
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact hres
    iexists (FracMap.add f_w f_ctx); iexact Hv'

/-! ### Top-Level `.loanShr` Creation & Ending (`vh.insideSharedValue = Bool.false`) -/

theorem OwnValLoanFrac.wrap_loanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ℓ_new : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    (hnot_loan : v.containsLoan ℓ_new = Bool.false) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_pl ↦shr{1} v_llbc) -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv -∗
      ∃ (δ : Qp),
        (ℓ_pl ↦shr{δ} v_llbc.stripShrLoans) ∗
        OwnValLoanFrac (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (v_llbc.stripShrLoans, hv))) ρ f_bor
          (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan)
          (.loanShr ℓ_new v) (.loanShr ℓ_pl v_llbc) hv := by
  let L' := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  let S' := S.put ℓ_new (some (v_llbc.stripShrLoans, hv))
  iintro #Haddr Hshr1 Hv
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mp $$ [Hshr1] with ⟨_, Hc1⟩
  · iframe Haddr Hshr1
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact (ShrCtx.put_ne S _ hne).symm
  ihave Hv' := OwnValLoanFrac.congr_LS hL hS (fun _ _ => rfl) $$ Hv
  icases OwnShrPayload.one_equiv.mpr $$ [Hv' Hc1] with Hpay1
  · iframe Hv' Hc1
  icases OwnShrPayload.carve $$ Hpay1 with ⟨%δ, %q_keep, %hsum, Hkeep, Hcarved⟩
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mpr $$ [Hcarved] with ⟨_, Hshr_out⟩
  · iframe Haddr Hcarved
  iexists δ
  isplitl [Hshr_out]; · iexact Hshr_out
  · dsimp only [OwnValLoanFrac]
    have hL_self : (if (ℓ_new == ℓ_new) = Bool.true then ℓ_pl else L ℓ_new) = ℓ_pl := by simp
    have hS_self : S' ℓ_new = some (v_llbc.stripShrLoans, hv) := ShrCtx.put_self _ _ _
    iexists q_keep, (PosFrac.const δ), a, v_llbc, f_loan
    rw [PosFrac.const_toShrFrac]
    isplitl []; · ipureintro; exact ⟨hsum, by simp, hS_self, rfl⟩
    isplitl []; · rw [hL_self]; iexact Haddr
    iexact Hkeep

theorem OwnValLoanFrac.unwrap_loanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {ℓ_in : LLBCSharp.Loan}
    (hnot_in : v.containsLoanShr ℓ_in = Bool.false) :
    ⊢@{IProp GF}
      optShrTok L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac L S ρ f_bor f_loan (.loanShr ℓ_in v) v_llbc hv -∗
      ∃ a v_in_llbc,
        ⌜v_llbc = .loanShr (L ℓ_in) v_in_llbc⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦shr{1} v_in_llbc) ∗
        OwnValLoanFrac L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v v_in_llbc hv := by
  dsimp only [OwnValLoanFrac]
  iintro Htok ⟨%q_keep, %q_out, %a, %v_in_llbc, %fl_in, ⟨%hq, %heq_vl, %hS, %hfl⟩, #Haddr, Hpay⟩
  subst heq_vl
  icases OwnShrPayload.frac_loan_isSome_iff $$ Hpay with %hfl_dom
  have hfl_none : fl_in ℓ_in = none := by
    have hs := hfl_dom ℓ_in; rw [hnot_in] at hs; cases hf : fl_in ℓ_in <;> simp_all
  have hfl_self : f_loan ℓ_in = some q_out.toShrFrac := by
    simp only [hfl, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte,
      hfl_none, optQpAdd_none_right]
  have hfl_rest : fl_in = (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') := by
    funext ℓ'; by_cases h : ℓ' = ℓ_in
    · subst h; simp [hfl_none]
    · simp [h, hfl]
  ihave Htok0 : optShrTok (GF := GF) L S ℓ_in (some q_out.toShrFrac) $$ [Htok]
  · rw [← hfl_self]; iexact Htok
  ihave Htok' : (∃ a_pl u_pl hv_s,
      ⌜S ℓ_in = some (u_pl, hv_s)⌝ ∗ shrLoanTokFrac (L ℓ_in) q_out.toShrFrac u_pl ∗ (L ℓ_in ↦addr a_pl)) $$ [Htok0]
  · dsimp only [optShrTok]; iexact Htok0
  icases Htok' with ⟨%a_pl, %u_pl, %hv_s, %hS', Hshr, _⟩
  rw [hS] at hS'; cases hS'
  icases (shrLoanTokFrac_addr_equiv (a := a)).mp $$ [Hshr] with ⟨_, Hcells_out⟩
  · iframe Haddr Hshr
  ihave Hcells_out' : shrValCellsN (GF := GF) q_out.val a v_in_llbc.stripShrLoans $$ [Hcells_out]
  · rw [show q_out.val = q_out.toShrFrac.val from rfl]; iexact Hcells_out
  icases OwnShrPayload.absorb $$ [Hpay Hcells_out'] with Hpay_sum
  · iframe Hpay Hcells_out'
  ihave Hpay1 : OwnShrPayload (GF := GF) L S ρ 1 a f_bor fl_in v v_in_llbc hv $$ [Hpay_sum]
  · rw [hq]; iexact Hpay_sum
  icases OwnShrPayload.one_equiv.mp $$ Hpay1 with ⟨Hv_in, Hcells1⟩
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mpr $$ [Hcells1] with ⟨_, Hshr1⟩
  · iframe Haddr Hcells1
  iexists a, v_in_llbc
  isplitl []; · ipureintro; rfl
  isplitl []; · iexact Haddr
  isplitl [Hshr1]; · iexact Hshr1
  · rw [← hfl_rest]; iexact Hv_in

theorem OwnValLoanFrac.create_top_loanShr_at_hole
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v u v' : LLBCSharp.Val}
    {v_llbc u_llbc v_llbc' : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} {ℓ_new : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_new u) = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hllbc_look : v_llbc.lookup (toLLBCValHole vh) = some u_llbc)
    (hllbc_upd : v_llbc.update (toLLBCValHole vh) (.loanShr ℓ_pl u_llbc) = some v_llbc')
    (hnot_loan : v.containsLoan ℓ_new = Bool.false) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_pl ↦shr{1} u_llbc) -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv -∗
      ∃ (δ : Qp) (hu : HLLC.Val),
        ⌜hllcValLookup? hv vh = some hu⌝ ∗
        (ℓ_pl ↦shr{δ} u_llbc.stripShrLoans) ∗
        OwnValLoanFrac (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_llbc.stripShrLoans, hu))) ρ
          f_bor (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan) v' v_llbc' hv := by
  let L' := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  iintro #Haddr Hshr1 Hv
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_llbc', %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hvl', %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
  rw [hllbc_look] at hvl'; cases hvl'
  have hnot_u : u.containsLoan ℓ_new = Bool.false := by
    cases hu_c : u.containsLoan ℓ_new with
    | false => rfl
    | true => rw [val_lookup_containsLoan hlook hu_c] at hnot_loan; cases hnot_loan
  icases (OwnValLoanFrac.wrap_loanShr hnot_u) $$ Haddr Hshr1 Hu with ⟨%δ, Hcarved, Hwrapped⟩
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true →
      (S.put ℓ_new (some (u_llbc.stripShrLoans, hu))) ℓ = S ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact ShrCtx.put_ne S _ hne
  icases Hclose $$ %L' %(S.put ℓ_new (some (u_llbc.stripShrLoans, hu))) %ρ
      %(.loanShr ℓ_new u) %(.loanShr (L' ℓ_new) u_llbc) %hu
      %fb_u %(FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) fl_u) %v' [] [Hwrapped] with
    ⟨%v_llbc'', %hv'', ⟨%hv_upd'', %hh_upd''⟩, Hv''⟩
  · ipureintro; exact ⟨hupd, hL, hS, fun _ _ => rfl⟩
  · have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
    rw [hL_self]; iexact Hwrapped
  have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
  rw [hL_self, hllbc_upd] at hv_upd''; cases hv_upd''
  have hh_self : hllcValUpdate? hv vh hu = some hv := hllcValUpdate?_self hv vh hhl
  rw [hh_self] at hh_upd''; cases hh_upd''
  iexists δ, hu
  isplitl []; · ipureintro; exact hhl
  iframe Hcarved
  rw [← hfb, FracMap.add_assoc, ← hfl]
  iexact Hv''

theorem OwnValLoanFrac.end_top_loanShr_at_hole
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v w v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} {ℓ_in : LLBCSharp.Loan}
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (huniq : v.countLoanShr ℓ_in ≤ 1) :
    ⊢@{IProp GF}
      optShrTok L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv -∗
      ∃ w_llbc v_llbc' a,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) w_llbc) ∧
          v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc'⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦shr{1} w_llbc) ∗
        OwnValLoanFrac L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v' v_llbc' hv := by
  iintro Htok Hv
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hvl, %hhl, %hfb, %hfl, %hcnt_ctx⟩, Hu, Hclose⟩
  have hle_v : (LLBCSharp.Val.loanShr ℓ_in w).countLoanShr ℓ_in ≤ v.countLoanShr ℓ_in :=
    val_lookup_countLoanShr_le hlook
  have hw_cnt : w.countLoanShr ℓ_in = 0 := by
    simp [LLBCSharp.Val.countLoanShr] at hle_v; omega
  have hw_not : w.containsLoanShr ℓ_in = Bool.false := by
    cases hc : w.containsLoanShr ℓ_in with
    | false => rfl
    | true => have := val_countLoanShr_pos_iff.mp hc; omega
  have hctx_none : fl_ctx ℓ_in = none := by
    cases hc : fl_ctx ℓ_in with
    | none => rfl
    | some _ =>
      have hlt := hcnt_ctx ℓ_in (by simp [hc])
      simp [LLBCSharp.Val.countLoanShr] at hlt; omega
  have hfl_eq : f_loan ℓ_in = fl_u ℓ_in := by
    rw [hfl, FracMap.add_apply, hctx_none, optQpAdd_none_right]
  ihave Htok' : optShrTok (GF := GF) L S ℓ_in (fl_u ℓ_in) $$ [Htok]
  · rw [← hfl_eq]; iexact Htok
  icases (OwnValLoanFrac.unwrap_loanShr hw_not) $$ Htok' Hu with
    ⟨%a, %w_llbc, %heq_ul, #Haddr, Hshr1, Hw⟩
  subst heq_ul
  icases Hclose $$ %L %S %ρ %w %w_llbc %hu %fb_u
      %(fun ℓ' => if ℓ' == ℓ_in then none else fl_u ℓ') %v' [] Hw with
    ⟨%v_llbc', %hv', ⟨%hv_upd, %hh_upd⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hh_self : hllcValUpdate? hv vh hu = some hv := hllcValUpdate?_self hv vh hhl
  rw [hh_self] at hh_upd; cases hh_upd
  have hfl_rest : FracMap.add (fun ℓ' => if ℓ' == ℓ_in then none else fl_u ℓ') fl_ctx =
      (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') := by
    funext ℓ'; by_cases h : ℓ' = ℓ_in
    · subst h; simp [hctx_none]
    · simp [h, hfl]
  iexists w_llbc, v_llbc', a
  isplitl []; · ipureintro; exact ⟨hvl, hv_upd⟩
  iframe Haddr Hshr1
  rw [hfb, ← hfl_rest]; iexact Hv'

/-! ### Hole Focusing Inside `OwnShrPayload` & In-Place Sub-Loan Carving/Ending -/

theorem OwnShrPayload.lookup_acc {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} (hlook : v.lookup vh = some u) :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ∃ u_llbc hu q_u a_u fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          (v_llbc.stripShrLoans).lookup (stripShrValHole vh) = some u_llbc.stripShrLoans ∧
          hllcValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        LLBC.Iris.HasShrHoleAddr a v_llbc.stripShrLoans (stripShrValHole vh) a_u ∗
        OwnShrPayload L S ρ q_u a_u fb_u fl_u u u_llbc hu ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : HLLCEnv)
           w w_llbc fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            w_llbc.sizeof = u_llbc.sizeof ∧
            w_llbc.stripShrLoans = u_llbc.stripShrLoans ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))⌝ -∗
          OwnShrPayload L' S' ρ' q_u a_u fb_w fl_w w w_llbc hu -∗
          ∃ v_llbc',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              v_llbc'.sizeof = v_llbc.sizeof ∧
              v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
            OwnShrPayload L' S' ρ' q_amb a (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv) := by
  induction vh generalizing u with
  | here =>
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook
    iintro Hpay
    iexists v_llbc, hv, q_amb, a, f_bor, FracMap.empty, f_loan, FracMap.empty
    isplitl []
    · ipureintro; refine ⟨rfl, rfl, rfl, by simp, by simp, fun ℓ hs => by simp at hs⟩
    isplitl []
    · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
    isplitl [Hpay]; · iexact Hpay
    · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz, %hstrip, _⟩ Hw
      simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd
      iexists w_llbc
      isplitl []; · ipureintro; exact ⟨rfl, hsz, hstrip⟩
      rw [FracMap.add_empty, FracMap.add_empty]; iexact Hw
  | step vh δ ih =>
    cases δ
    · -- `.fst`
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ v₁ hpair; cases hlook
      iintro Hv
      icases ih hpair $$ Hv with
        ⟨%p_llbc, %hp, %q_p, %a_p, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hstriplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, #Hha₀, Hp, Hclose₀⟩
      dsimp only [OwnShrPayload]
      icases Hp with ⟨%u₀_llbc, %v₁_llbc, %hu₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hu₀, Hv₁⟩
      rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
      icases OwnShrPayload.frac_loan_isSome_iff $$ Hv₁ with %hfl₁_dom
      iexists u₀_llbc, hu₀, (q_p.step .fst), a_p, fb₀, (FracMap.add fb₁ fb_ctx₀), fl₀, (FracMap.add fl₁ fl_ctx₀)
      isplitl []
      · ipureintro
        refine ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, LLBC.Val.stripShrLoans, hstriplook],
          by simp [hllcValLookup?, hhlook],
          by rw [hfbp, FracMap.add_assoc],
          by rw [hflp, FracMap.add_assoc], ?_⟩
        intro ℓ hs
        rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hpair
        simp only [LLBCSharp.Val.countLoanShr] at hle_p
        rcases hs with hs₁ | hs₀
        · rw [hfl₁_dom ℓ] at hs₁; have := val_countLoanShr_pos_iff.mp hs₁; omega
        · have hlt := hcnt₀ ℓ hs₀; simp only [LLBCSharp.Val.countLoanShr] at hlt; omega
      isplitl []
      · dsimp only [stripShrValHole, toLLBCValStep]
        iapply LLBC.Iris.HasShrHoleAddr.step_fst $$ Hha₀
      isplitl [Hu₀]; · iexact Hu₀
      · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₁ : ∀ σ, v₁.containsSym σ = Bool.true → ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        ihave Hv₁' := OwnShrPayload.congr_LS hL₁ hS₁ hsym₁ $$ Hv₁
        icases Hclose₀ $$ %L' %S' %ρ' %(.pair w v₁) %(.pair w_llbc v₁_llbc)
            %(FracMap.add fb_w fb₁) %(FracMap.add fl_w fl₁) %v' [] [Hw Hv₁'] with
          ⟨%v_llbc', ⟨%hv_upd', %hsz', %hstrip'⟩, Hv'⟩
        · ipureintro
          exact ⟨hupd, by simp [LLBC.Val.sizeof, hsz_w],
            by simp [LLBC.Val.stripShrLoans, hstrip_w], hL, hS, hsym⟩
        · dsimp only [OwnShrPayload]
          iexists w_llbc, v₁_llbc, hu₀, hv₁, fb_w, fb₁, fl_w, fl₁
          rw [hsz_w]; iframe Hw Hv₁'; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'], hsz', hstrip'⟩
          rw [← FracMap.add_assoc, ← FracMap.add_assoc]; iexact Hv'
    · -- `.snd`
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ u₁ hpair; cases hlook
      iintro Hv
      icases ih hpair $$ Hv with
        ⟨%p_llbc, %hp, %q_p, %a_p, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hstriplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, #Hha₀, Hp, Hclose₀⟩
      dsimp only [OwnShrPayload]
      icases Hp with ⟨%v₀_llbc, %u₁_llbc, %hv₀, %hu₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hv₀, Hu₁⟩
      rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
      icases OwnShrPayload.frac_loan_isSome_iff $$ Hv₀ with %hfl₀_dom
      iexists u₁_llbc, hu₁, (q_p.step .snd), (a_p.shift v₀_llbc.sizeof), fb₁, (FracMap.add fb₀ fb_ctx₀), fl₁, (FracMap.add fl₀ fl_ctx₀)
      isplitl []
      · ipureintro
        refine ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, LLBC.Val.stripShrLoans, hstriplook],
          by simp [hllcValLookup?, hhlook],
          by rw [hfbp, FracMap.add_comm fb₀ fb₁, FracMap.add_assoc],
          by rw [hflp, FracMap.add_comm fl₀ fl₁, FracMap.add_assoc], ?_⟩
        intro ℓ hs
        rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hpair
        simp only [LLBCSharp.Val.countLoanShr] at hle_p
        rcases hs with hs₁ | hs₀
        · rw [hfl₀_dom ℓ] at hs₁; have := val_countLoanShr_pos_iff.mp hs₁; omega
        · have hlt := hcnt₀ ℓ hs₀; simp only [LLBCSharp.Val.countLoanShr] at hlt; omega
      isplitl []
      · dsimp only [stripShrValHole, toLLBCValStep]
        have hsz_s : v₀_llbc.sizeof = v₀_llbc.stripShrLoans.sizeof := (LLBC.Val.sizeof_stripShrLoans v₀_llbc).symm
        rw [hsz_s]
        iapply (LLBC.Iris.HasShrHoleAddr.step_snd hstriplook) $$ Hha₀
      isplitl [Hu₁]; · iexact Hu₁
      · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₀ : ∀ σ, v₀.containsSym σ = Bool.true → ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        ihave Hv₀' := OwnShrPayload.congr_LS hL₀ hS₀ hsym₀ $$ Hv₀
        icases Hclose₀ $$ %L' %S' %ρ' %(.pair v₀ w) %(.pair v₀_llbc w_llbc)
            %(FracMap.add fb₀ fb_w) %(FracMap.add fl₀ fl_w) %v' [] [Hv₀' Hw] with
          ⟨%v_llbc', ⟨%hv_upd', %hsz', %hstrip'⟩, Hv'⟩
        · ipureintro
          exact ⟨hupd, by simp [LLBC.Val.sizeof, hsz_w],
            by simp [LLBC.Val.stripShrLoans, hstrip_w], hL, hS, hsym⟩
        · dsimp only [OwnShrPayload]
          iexists v₀_llbc, w_llbc, hv₀, hu₁, fb₀, fb_w, fl₀, fl_w
          iframe Hv₀' Hw; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'], hsz', hstrip'⟩
          rw [← FracMap.add_assoc, FracMap.add_comm fb_w fb₀,
              ← FracMap.add_assoc, FracMap.add_comm fl_w fl₀]
          iexact Hv'
    · -- `.left`
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₁ hleft; cases hlook
      iintro Hv
      icases ih hleft $$ Hv with
        ⟨%p_llbc, %hp, %q_p, %a_p, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hstriplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, #Hha₀, Hp, Hclose₀⟩
      dsimp only [OwnShrPayload]
      icases Hp with ⟨%u_llbc, %τ₁', %hu, %hp_sum, Htag, Hu, Hpad⟩
      rcases hp_sum with ⟨rfl, hsz, rfl⟩
      iexists u_llbc, hu, (q_p.step .left), (a_p.shift 1), fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, LLBC.Val.stripShrLoans, hstriplook],
          by simp [hllcValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl []
      · dsimp only [stripShrValHole, toLLBCValStep]
        iapply LLBC.Iris.HasShrHoleAddr.step_left $$ Hha₀
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hleft] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %(.left w τ₁) %(.left w_llbc τ₁')
            %fb_w %fl_w %v' [] [Htag Hw Hpad] with
          ⟨%v_llbc', ⟨%hv_upd', %hsz', %hstrip'⟩, Hv'⟩
        · ipureintro
          exact ⟨hupd, by simp [LLBC.Val.sizeof, hsz_w],
            by simp [LLBC.Val.stripShrLoans, hstrip_w], hL, hS, hsym⟩
        · dsimp only [OwnShrPayload]
          iexists w_llbc, τ₁', hu; rw [hsz_w]; iframe Htag Hw Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'], hsz', hstrip'⟩
          iexact Hv'
    · -- `.right`
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₀ hright; cases hlook
      iintro Hv
      icases ih hright $$ Hv with
        ⟨%p_llbc, %hp, %q_p, %a_p, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hstriplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, #Hha₀, Hp, Hclose₀⟩
      dsimp only [OwnShrPayload]
      icases Hp with ⟨%u_llbc, %τ₀', %hu, %hp_sum, Htag, Hu, Hpad⟩
      rcases hp_sum with ⟨rfl, hsz, rfl⟩
      iexists u_llbc, hu, (q_p.step .right), (a_p.shift 1), fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, LLBC.Val.stripShrLoans, hstriplook],
          by simp [hllcValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl []
      · dsimp only [stripShrValHole, toLLBCValStep]
        iapply LLBC.Iris.HasShrHoleAddr.step_right $$ Hha₀
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hright] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %(.right w τ₀) %(.right w_llbc τ₀')
            %fb_w %fl_w %v' [] [Htag Hw Hpad] with
          ⟨%v_llbc', ⟨%hv_upd', %hsz', %hstrip'⟩, Hv'⟩
        · ipureintro
          exact ⟨hupd, by simp [LLBC.Val.sizeof, hsz_w],
            by simp [LLBC.Val.stripShrLoans, hstrip_w], hL, hS, hsym⟩
        · dsimp only [OwnShrPayload]
          iexists w_llbc, τ₀', hu; rw [hsz_w]; iframe Htag Hw Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'], hsz', hstrip'⟩
          iexact Hv'
    · -- `.borrowMut`
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ u₀ hbm; cases hlook
      iintro Hv
      icases ih hbm $$ Hv with
        ⟨%p_llbc, %hp, %q_p, %a_p, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hstriplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, #_, Hp, Hclose₀⟩
      dsimp only [OwnShrPayload]
      icases Hp with ⟨%a', %u_llbc, %heq_p, #Haddr', Hptr, Hu⟩; subst heq_p
      iexists u_llbc, hp, (q_p.step .borrowMut), a', fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, LLBC.Val.stripShrLoans, hstriplook],
          by simp [hllcValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl []
      · dsimp only [stripShrValHole, toLLBCValStep]
        iapply (LLBC.Iris.HasShrHoleAddr.step_borrowMut hstriplook) $$ Haddr'
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hbm] at hupd
        have hLℓ : L' ℓ = L ℓ := hL ℓ (val_lookup_containsLoan hbm (by simp [LLBCSharp.Val.containsLoan]))
        icases Hclose₀ $$ %L' %S' %ρ' %(.borrowMut ℓ w) %(.borrowMut (L ℓ) w_llbc)
            %fb_w %fl_w %v' [] [Hptr Hw] with
          ⟨%v_llbc', ⟨%hv_upd', %hsz', %hstrip'⟩, Hv'⟩
        · ipureintro
          exact ⟨hupd, rfl, by simp [LLBC.Val.stripShrLoans, hstrip_w], hL, hS, hsym⟩
        · dsimp only [OwnShrPayload]
          iexists a', w_llbc; rw [hLℓ]; iframe Haddr' Hptr Hw; ipureintro; rfl
        · iexists v_llbc'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'], hsz', hstrip'⟩
          iexact Hv'
    · -- `.loanShr`
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ u₀ hls; cases hlook
      iintro Hv
      icases ih hls $$ Hv with
        ⟨%p_llbc, %hp, %q_p, %a_p, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hstriplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, #Hha₀, Hp, Hclose₀⟩
      dsimp only [OwnShrPayload]
      icases Hp with ⟨%q_k, %q_o, %u_llbc, %fl_in, %hp_ls, #Haddr', Hu⟩
      rcases hp_ls with ⟨hq_p, rfl, hSℓ, rfl⟩
      iexists u_llbc, hp, q_k, a_p, fb_p, fb_ctx₀, fl_in, (FracMap.add (FracMap.single ℓ q_o.toShrFrac) fl_ctx₀)
      isplitl []
      · ipureintro
        refine ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simpa [stripShrValHole, LLBC.Val.stripShrLoans] using hstriplook,
          by simp [hllcValLookup?, hhlook],
          hfbp,
          by rw [hflp, FracMap.add_comm (FracMap.single ℓ q_o.toShrFrac) fl_in, FracMap.add_assoc], ?_⟩
        intro ℓ' hs
        rw [FracMap.isSome_add, FracMap.isSome_single, Bool.or_eq_true, beq_iff_eq] at hs
        have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ') hls
        rcases hs with rfl | hs₀
        · simp [LLBCSharp.Val.countLoanShr] at hle_p; omega
        · have hlt := hcnt₀ ℓ' hs₀
          have hle_u : u.countLoanShr ℓ' ≤ (LLBCSharp.Val.loanShr ℓ u).countLoanShr ℓ' := by
            simp only [LLBCSharp.Val.countLoanShr]; split <;> omega
          omega
      isplitl []
      · dsimp only [stripShrValHole]; iexact Hha₀
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
        simp only [LLBCSharp.Val.update, hls] at hupd
        have hLℓ : L' ℓ = L ℓ := hL ℓ (val_lookup_containsLoan hls (by simp [LLBCSharp.Val.containsLoan]))
        have hSℓ' : S' ℓ = S ℓ := hS ℓ (val_lookup_containsLoan hls (by simp [LLBCSharp.Val.containsLoan]))
        icases Hclose₀ $$ %L' %S' %ρ' %(.loanShr ℓ w) %(.loanShr (L ℓ) w_llbc)
            %fb_w %(FracMap.add (FracMap.single ℓ q_o.toShrFrac) fl_w) %v' [] [Hw] with
          ⟨%v_llbc', ⟨%hv_upd', %hsz', %hstrip'⟩, Hv'⟩
        · ipureintro
          exact ⟨hupd, by simp [LLBC.Val.sizeof, hsz_w],
            by simpa [LLBC.Val.stripShrLoans] using hstrip_w, hL, hS, hsym⟩
        · dsimp only [OwnShrPayload]
          iexists q_k, q_o, w_llbc, fl_w
          rw [hLℓ, hSℓ', hstrip_w]
          iframe Haddr' Hw
          ipureintro; exact ⟨hq_p, rfl, hSℓ, rfl⟩
        · iexists v_llbc'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'], hsz', hstrip'⟩
          rw [← FracMap.add_assoc, FracMap.add_comm fl_w (FracMap.single ℓ q_o.toShrFrac)]
          iexact Hv'

/-- Focus any sub-value `u` at `vh_sub` inside any `.loanShr ℓ_s w_s` at `vh_loan` (whether `vh_loan`
    itself is top-level or nested inside an outer `.loanShr`!), tracking `(L ℓ_s ↦addr a_s)` and
    `HasShrHoleAddr a_s w_s_llbc.stripShrLoans (stripShrValHole vh_sub) a_u`. -/
theorem OwnValLoanFrac.lookup_loanShr_sub_acc
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v w_s u : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh_loan vh_sub : LLBCSharp.ValHole} {ℓ_s : LLBCSharp.Loan}
    (hlook_loan : v.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hlook_sub : w_s.lookup vh_sub = some u) :
    let vh := (vh_loan.step .loanShr).append vh_sub
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ∃ a_s w_s_llbc hw_s u_llbc hu q_u a_u fb_u fb_ctx fl_u fl_ctx,
        ⌜S ℓ_s = some (LLBC.Val.stripShrLoans w_s_llbc, hw_s) ∧
          v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          (LLBC.Val.stripShrLoans w_s_llbc).lookup (stripShrValHole vh_sub) =
            some (LLBC.Val.stripShrLoans u_llbc) ∧
          hllcValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        (L ℓ_s ↦addr a_s) ∗
        LLBC.Iris.HasShrHoleAddr a_s (LLBC.Val.stripShrLoans w_s_llbc) (stripShrValHole vh_sub) a_u ∗
        OwnShrPayload L S ρ q_u a_u fb_u fl_u u u_llbc hu ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : HLLCEnv)
           w w_llbc fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            w_llbc.sizeof = u_llbc.sizeof ∧
            w_llbc.stripShrLoans = u_llbc.stripShrLoans ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))⌝ -∗
          OwnShrPayload L' S' ρ' q_u a_u fb_w fl_w w w_llbc hu -∗
          ∃ v_llbc',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              v_llbc'.sizeof = v_llbc.sizeof ∧
              v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
            OwnValLoanFrac L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv) := by
  intro vh
  cases hin_loan : vh_loan.insideSharedValue with
  | false =>
    iintro Hv
    icases (OwnValLoanFrac.lookup_update_acc hlook_loan hin_loan) $$ Hv with
      ⟨%p_llbc, %hw_s, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
       ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose_top⟩
    dsimp only [OwnValLoanFrac]
    icases Hp with ⟨%q_k, %q_o, %a_s, %w_s_llbc, %fl_ws, %hp_ws, #Haddr_s, Hws⟩
    rcases hp_ws with ⟨hq1, rfl, hS_s, rfl⟩
    icases (OwnShrPayload.lookup_acc hlook_sub) $$ Hws with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx₁, %fl_u, %fl_ctx₁,
       ⟨%hwslook, %hwsstrip, %hhu_look, %hfbu, %hflu, %hcnt₁⟩, #Hha_sub, Hu, Hclose_sub⟩
    iexists a_s, w_s_llbc, hw_s, u_llbc, hu, q_u, a_u, fb_u,
      (FracMap.add fb_ctx₁ fb_ctx₀), fl_u,
      (FracMap.add fl_ctx₁ (FracMap.add (FracMap.single ℓ_s q_o.toShrFrac) fl_ctx₀))
    have hplook_step : v_llbc.lookup ((toLLBCValHole vh_loan).step .loanShr) = some w_s_llbc := by
      simp [LLBC.Val.lookup, hplook]
    have hhlook_step : hllcValLookup? hv (vh_loan.step .loanShr) = some hw_s := by
      simp [hllcValLookup?, hhlook]
    isplitl []
    · ipureintro
      refine ⟨hS_s,
        by rw [show toLLBCValHole vh = ((toLLBCValHole vh_loan).step .loanShr).append (toLLBCValHole vh_sub)
               from toLLBCValHole_append _ _, llbc_lookup_append hplook_step, hwslook],
        hwsstrip,
        by rw [show vh = (vh_loan.step .loanShr).append vh_sub from rfl,
               hllcValLookup?_append hhlook_step, hhu_look],
        by rw [hfbp, hfbu, FracMap.add_assoc],
        by rw [hflp, hflu, FracMap.add_comm (FracMap.single ℓ_s q_o.toShrFrac), FracMap.add_assoc, FracMap.add_assoc],
        ?_⟩
      intro ℓ hs
      rw [FracMap.isSome_add, FracMap.isSome_add, FracMap.isSome_single,
        Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
      have hle_ws : u.countLoanShr ℓ ≤ w_s.countLoanShr ℓ := val_lookup_countLoanShr_le hlook_sub
      have hle_v : (LLBCSharp.Val.loanShr ℓ_s w_s).countLoanShr ℓ ≤ v.countLoanShr ℓ :=
        val_lookup_countLoanShr_le hlook_loan
      rcases hs with hs₁ | rfl | hs₀
      · have hlt := hcnt₁ ℓ hs₁
        have : w_s.countLoanShr ℓ ≤ (LLBCSharp.Val.loanShr ℓ_s w_s).countLoanShr ℓ := by
          simp only [LLBCSharp.Val.countLoanShr]; split <;> omega
        omega
      · simp [LLBCSharp.Val.countLoanShr] at hle_v; omega
      · have hlt := hcnt₀ ℓ hs₀
        have : w_s.countLoanShr ℓ ≤ (LLBCSharp.Val.loanShr ℓ_s w_s).countLoanShr ℓ := by
          simp only [LLBCSharp.Val.countLoanShr]; split <;> omega
        omega
    isplitl []; · iexact Haddr_s
    isplitl []; · iexact Hha_sub
    isplitl [Hu]; · iexact Hu
    · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
      have hlook_step : v.lookup (vh_loan.step .loanShr) = some w_s := by
        simp [LLBCSharp.Val.lookup, hlook_loan]
      obtain ⟨w_s', hupd_ws, hupd_step⟩ := val_update_append_inv hlook_step hupd
      simp only [LLBCSharp.Val.update, hlook_loan] at hupd_step
      have hL_ws : ∀ ℓ, w_s.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc =>
        hL ℓ (val_lookup_containsLoan hlook_loan (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hS_ws : ∀ ℓ, w_s.containsLoan ℓ = Bool.true → S' ℓ = S ℓ := fun ℓ hc =>
        hS ℓ (val_lookup_containsLoan hlook_loan (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hsym_ws : ∀ σ, w_s.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) :=
        fun σ hc => hsym σ (val_lookup_containsSym hlook_loan (by simpa [LLBCSharp.Val.containsSym] using hc))
      icases Hclose_sub $$ %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %w_s' [] Hw with
        ⟨%w_s_llbc', ⟨%hws_upd, %hws_sz, %hws_strip⟩, Hws'⟩
      · ipureintro; exact ⟨hupd_ws, hsz_w, hstrip_w, hL_ws, hS_ws, hsym_ws⟩
      have hL_s : L' ℓ_s = L ℓ_s :=
        hL ℓ_s (val_lookup_containsLoan hlook_loan (by simp [LLBCSharp.Val.containsLoan]))
      have hS_s' : S' ℓ_s = S ℓ_s :=
        hS ℓ_s (val_lookup_containsLoan hlook_loan (by simp [LLBCSharp.Val.containsLoan]))
      icases Hclose_top $$ %L' %S' %ρ' %(.loanShr ℓ_s w_s') %(.loanShr (L ℓ_s) w_s_llbc') %hw_s
          %(FracMap.add fb_w fb_ctx₁)
          %(FracMap.add (FracMap.single ℓ_s q_o.toShrFrac) (FracMap.add fl_w fl_ctx₁))
          %v' [] [Hws'] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
      · ipureintro; exact ⟨hupd_step, hL, hS, hsym⟩
      · dsimp only [OwnValLoanFrac]
        iexists q_k, q_o, a_s, w_s_llbc', (FracMap.add fl_w fl_ctx₁)
        rw [hL_s, hS_s', hws_strip]
        iframe Haddr_s Hws'
        ipureintro; exact ⟨hq1, rfl, hS_s, rfl⟩
      · iexists v_llbc'
        have hv_upd_full : v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' := by
          rw [show toLLBCValHole vh = ((toLLBCValHole vh_loan).step .loanShr).append (toLLBCValHole vh_sub)
              from toLLBCValHole_append _ _, llbc_update_append hplook_step hws_upd]
          simpa [LLBC.Val.update, hplook] using hv_upd'
        have hv_sz_full : v_llbc'.sizeof = v_llbc.sizeof :=
          LLBC.Val.update_sizeof_eq hplook hv_upd' (by simp [LLBC.Val.sizeof, hws_sz])
        have hv_strip_full : v_llbc'.stripShrLoans = v_llbc.stripShrLoans :=
          llbc_stripShrLoans_of_update hplook hv_upd' (by simpa [LLBC.Val.stripShrLoans] using hws_strip)
        isplitl []; · ipureintro; exact ⟨hv_upd_full, hv_sz_full, hv_strip_full⟩
        have hh_self : hllcValUpdate? hv vh_loan hw_s = some hv := hllcValUpdate?_self hv vh_loan hhlook
        rw [hh_self] at hh_upd'; cases hh_upd'
        have hfb_eq : FracMap.add (FracMap.add fb_w fb_ctx₁) fb_ctx₀ =
            FracMap.add fb_w (FracMap.add fb_ctx₁ fb_ctx₀) := by
          simp only [FracMap.add_assoc]
        have hfl_eq : FracMap.add
            (FracMap.add (FracMap.single ℓ_s q_o.toShrFrac) (FracMap.add fl_w fl_ctx₁)) fl_ctx₀ =
            FracMap.add fl_w (FracMap.add fl_ctx₁ (FracMap.add (FracMap.single ℓ_s q_o.toShrFrac) fl_ctx₀)) := by
          rw [FracMap.add_comm (FracMap.single ℓ_s q_o.toShrFrac) (FracMap.add fl_w fl_ctx₁)]
          simp only [FracMap.add_assoc]
        rw [← hfb_eq, ← hfl_eq]
        iexact Hv'
  | true =>
    obtain ⟨vh_top, vh_mid, hns_top, hvh_loan_eq⟩ := valHole_split_first_loanShr hin_loan
    have hlook_top_step : ∃ w_top, v.lookup (vh_top.step .loanShr) = some w_top := by
      cases h : v.lookup (vh_top.step .loanShr) with
      | some w_top => exact ⟨w_top, rfl⟩
      | none => rw [hvh_loan_eq, val_lookup_append_none h] at hlook_loan; cases hlook_loan
    obtain ⟨w_top, hlook_top_s⟩ := hlook_top_step
    have hlook_top_ex : ∃ ℓ_top, v.lookup vh_top = some (.loanShr ℓ_top w_top) := by
      simp only [LLBCSharp.Val.lookup] at hlook_top_s
      split at hlook_top_s <;> try contradiction
      rename_i ℓ_top _ htop; cases hlook_top_s; exact ⟨ℓ_top, htop⟩
    obtain ⟨ℓ_top, hlook_top⟩ := hlook_top_ex
    have hlook_mid : w_top.lookup vh_mid = some (.loanShr ℓ_s w_s) := by
      rwa [hvh_loan_eq, val_lookup_append hlook_top_s] at hlook_loan
    have hvh_eq : vh = (vh_top.step .loanShr).append ((vh_mid.step .loanShr).append vh_sub) := by
      dsimp only [vh]
      rw [hvh_loan_eq]
      have hassoc : ∀ a b c : LLBCSharp.ValHole, (a.append b).append c = a.append (b.append c) := by
        intro a b c; induction c with
        | here => rfl
        | step c δ ih => simp [LLBCSharp.ValHole.append, ih]
      exact hassoc (vh_top.step .loanShr) (vh_mid.step .loanShr) vh_sub
    have hlook_mid_sub : w_top.lookup ((vh_mid.step .loanShr).append vh_sub) = some u := by
      have hm_step : w_top.lookup (vh_mid.step .loanShr) = some w_s := by
        simp [LLBCSharp.Val.lookup, hlook_mid]
      rw [val_lookup_append hm_step, hlook_sub]
    iintro Hv
    icases (OwnValLoanFrac.lookup_update_acc hlook_top hns_top) $$ Hv with
      ⟨%p_top_llbc, %hw_top, %fb_top, %fb_ctx₀, %fl_top, %fl_ctx₀,
       ⟨%htop_look, %htop_hlook, %hfb_top, %hfl_top, %hcnt₀⟩, Htop, Hclose_top⟩
    dsimp only [OwnValLoanFrac]
    icases Htop with ⟨%qk_top, %qo_top, %a_top, %w_top_llbc, %fl_wtop,
      %hp_top, #Haddr_top, Hwtop⟩
    rcases hp_top with ⟨hq1_top, rfl, hS_top, rfl⟩
    icases (OwnShrPayload.lookup_acc hlook_mid) $$ Hwtop with
      ⟨%ps_llbc, %hw_s, %q_ps, %a_ps, %fb_ps, %fb_ctx₁, %fl_ps, %fl_ctx₁,
       ⟨%hmid_look, %_, %hmid_hlook, %hfb_mid, %hfl_mid, %hcnt₁⟩, #_, Hps, Hclose_mid⟩
    dsimp only [OwnShrPayload]
    icases Hps with ⟨%qk_s, %qo_s, %w_s_llbc, %fl_ws,
      %hp_s, #Haddr_s, Hws⟩
    rcases hp_s with ⟨hq_ps, rfl, hS_s, rfl⟩
    icases (OwnShrPayload.lookup_acc hlook_sub) $$ Hws with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx₂, %fl_u, %fl_ctx₂,
       ⟨%hsub_look, %hsub_strip, %hsub_hlook, %hfb_sub, %hfl_sub, %hcnt₂⟩, #Hha_sub, Hu, Hclose_sub⟩
    let fb_ctx := FracMap.add fb_ctx₂ (FracMap.add fb_ctx₁ fb_ctx₀)
    let fl_ctx := FracMap.add fl_ctx₂
      (FracMap.add (FracMap.single ℓ_s qo_s.toShrFrac)
        (FracMap.add fl_ctx₁ (FracMap.add (FracMap.single ℓ_top qo_top.toShrFrac) fl_ctx₀)))
    iexists a_ps, w_s_llbc, hw_s, u_llbc, hu, q_u, a_u, fb_u, fb_ctx, fl_u, fl_ctx
    have htop_llbc_s : v_llbc.lookup ((toLLBCValHole vh_top).step .loanShr) = some w_top_llbc := by
      simp [LLBC.Val.lookup, htop_look]
    have hmid_llbc_s : w_top_llbc.lookup ((toLLBCValHole vh_mid).step .loanShr) = some w_s_llbc := by
      simp [LLBC.Val.lookup, hmid_look]
    have htop_h_s : hllcValLookup? hv (vh_top.step .loanShr) = some hw_top := by
      simp [hllcValLookup?, htop_hlook]
    have hmid_h_s : hllcValLookup? hw_top (vh_mid.step .loanShr) = some hw_s := by
      simp [hllcValLookup?, hmid_hlook]
    isplitl []
    · ipureintro
      refine ⟨hS_s, ?_, hsub_strip, ?_, ?_, ?_, ?_⟩
      · rw [hvh_eq, toLLBCValHole_append]; dsimp only [toLLBCValHole, toLLBCValStep]
        rw [llbc_lookup_append htop_llbc_s, toLLBCValHole_append]; dsimp only [toLLBCValHole, toLLBCValStep]
        rw [llbc_lookup_append hmid_llbc_s, hsub_look]
      · rw [hvh_eq, hllcValLookup?_append htop_h_s, hllcValLookup?_append hmid_h_s, hsub_hlook]
      · dsimp only [fb_ctx]; rw [hfb_top, hfb_mid, hfb_sub, FracMap.add_assoc, FracMap.add_assoc]
      · dsimp only [fl_ctx]
        rw [hfl_top, hfl_mid, hfl_sub,
            FracMap.add_comm (FracMap.single ℓ_top qo_top.toShrFrac),
            FracMap.add_comm (FracMap.single ℓ_s qo_s.toShrFrac)]
        simp only [FracMap.add_assoc]
      · intro ℓ hs
        dsimp only [fl_ctx] at hs
        rw [FracMap.isSome_add, FracMap.isSome_add, FracMap.isSome_add, FracMap.isSome_add,
            FracMap.isSome_single, FracMap.isSome_single] at hs
        simp only [Bool.or_eq_true, beq_iff_eq] at hs
        have hle_ws : u.countLoanShr ℓ ≤ w_s.countLoanShr ℓ := val_lookup_countLoanShr_le hlook_sub
        have hle_mid : (LLBCSharp.Val.loanShr ℓ_s w_s).countLoanShr ℓ ≤ w_top.countLoanShr ℓ :=
          val_lookup_countLoanShr_le hlook_mid
        have hle_top : (LLBCSharp.Val.loanShr ℓ_top w_top).countLoanShr ℓ ≤ v.countLoanShr ℓ :=
          val_lookup_countLoanShr_le hlook_top
        have h_ws_le : w_s.countLoanShr ℓ ≤ (LLBCSharp.Val.loanShr ℓ_s w_s).countLoanShr ℓ := by
          simp only [LLBCSharp.Val.countLoanShr]; split <;> omega
        have h_wt_le : w_top.countLoanShr ℓ ≤ (LLBCSharp.Val.loanShr ℓ_top w_top).countLoanShr ℓ := by
          simp only [LLBCSharp.Val.countLoanShr]; split <;> omega
        rcases hs with hs₂ | rfl | hs₁ | rfl | hs₀
        · have := hcnt₂ ℓ hs₂; omega
        · simp [LLBCSharp.Val.countLoanShr] at hle_mid; omega
        · have := hcnt₁ ℓ hs₁; omega
        · simp [LLBCSharp.Val.countLoanShr] at hle_top; omega
        · have := hcnt₀ ℓ hs₀; omega
    isplitl []; · iexact Haddr_s
    isplitl []; · iexact Hha_sub
    isplitl [Hu]; · iexact Hu
    · iintro %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %v' ⟨%hupd, %hsz_w, %hstrip_w, %hL, %hS, %hsym⟩ Hw
      rw [hvh_eq] at hupd
      obtain ⟨w_top', hupd_wtop, hupd_top_s⟩ := val_update_append_inv hlook_top_s hupd
      simp only [LLBCSharp.Val.update, hlook_top] at hupd_top_s
      have hm_step : w_top.lookup (vh_mid.step .loanShr) = some w_s := by
        simp [LLBCSharp.Val.lookup, hlook_mid]
      obtain ⟨w_s', hupd_ws, hupd_mid_s⟩ := val_update_append_inv hm_step hupd_wtop
      simp only [LLBCSharp.Val.update, hlook_mid] at hupd_mid_s
      have hL_wt : ∀ ℓ, w_top.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc =>
        hL ℓ (val_lookup_containsLoan hlook_top (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hS_wt : ∀ ℓ, w_top.containsLoan ℓ = Bool.true → S' ℓ = S ℓ := fun ℓ hc =>
        hS ℓ (val_lookup_containsLoan hlook_top (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hsym_wt : ∀ σ, w_top.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) :=
        fun σ hc => hsym σ (val_lookup_containsSym hlook_top (by simpa [LLBCSharp.Val.containsSym] using hc))
      have hL_ws : ∀ ℓ, w_s.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc =>
        hL_wt ℓ (val_lookup_containsLoan hlook_mid (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hS_ws : ∀ ℓ, w_s.containsLoan ℓ = Bool.true → S' ℓ = S ℓ := fun ℓ hc =>
        hS_wt ℓ (val_lookup_containsLoan hlook_mid (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hsym_ws : ∀ σ, w_s.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) :=
        fun σ hc => hsym_wt σ (val_lookup_containsSym hlook_mid (by simpa [LLBCSharp.Val.containsSym] using hc))
      icases Hclose_sub $$ %L' %S' %ρ' %w %w_llbc %fb_w %fl_w %w_s' [] Hw with
        ⟨%w_s_llbc', ⟨%hws_upd, %hws_sz, %hws_strip⟩, Hws'⟩
      · ipureintro; exact ⟨hupd_ws, hsz_w, hstrip_w, hL_ws, hS_ws, hsym_ws⟩
      have hL_s : L' ℓ_s = L ℓ_s :=
        hL_wt ℓ_s (val_lookup_containsLoan hlook_mid (by simp [LLBCSharp.Val.containsLoan]))
      have hS_s' : S' ℓ_s = S ℓ_s :=
        hS_wt ℓ_s (val_lookup_containsLoan hlook_mid (by simp [LLBCSharp.Val.containsLoan]))
      icases Hclose_mid $$ %L' %S' %ρ' %(.loanShr ℓ_s w_s') %(.loanShr (L ℓ_s) w_s_llbc')
          %(FracMap.add fb_w fb_ctx₂)
          %(FracMap.add (FracMap.single ℓ_s qo_s.toShrFrac) (FracMap.add fl_w fl_ctx₂))
          %w_top' [] [Hws'] with ⟨%w_top_llbc', ⟨%hwt_upd, %hwt_sz, %hwt_strip⟩, Hwtop'⟩
      · ipureintro
        exact ⟨hupd_mid_s, by simp [LLBC.Val.sizeof, hws_sz],
          by simpa [LLBC.Val.stripShrLoans] using hws_strip, hL_wt, hS_wt, hsym_wt⟩
      · dsimp only [OwnShrPayload]
        iexists qk_s, qo_s, w_s_llbc', (FracMap.add fl_w fl_ctx₂)
        rw [hL_s, hS_s', hws_strip]; iframe Haddr_s Hws'
        ipureintro; exact ⟨hq_ps, rfl, hS_s, rfl⟩
      have hL_top : L' ℓ_top = L ℓ_top :=
        hL ℓ_top (val_lookup_containsLoan hlook_top (by simp [LLBCSharp.Val.containsLoan]))
      have hS_top' : S' ℓ_top = S ℓ_top :=
        hS ℓ_top (val_lookup_containsLoan hlook_top (by simp [LLBCSharp.Val.containsLoan]))
      icases Hclose_top $$ %L' %S' %ρ' %(.loanShr ℓ_top w_top') %(.loanShr (L ℓ_top) w_top_llbc') %hw_top
          %(FracMap.add (FracMap.add fb_w fb_ctx₂) fb_ctx₁)
          %(FracMap.add (FracMap.single ℓ_top qo_top.toShrFrac)
            (FracMap.add (FracMap.add (FracMap.single ℓ_s qo_s.toShrFrac) (FracMap.add fl_w fl_ctx₂)) fl_ctx₁))
          %v' [] [Hwtop'] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
      · ipureintro; exact ⟨hupd_top_s, hL, hS, hsym⟩
      · dsimp only [OwnValLoanFrac]
        iexists qk_top, qo_top, a_top, w_top_llbc',
          (FracMap.add (FracMap.add (FracMap.single ℓ_s qo_s.toShrFrac) (FracMap.add fl_w fl_ctx₂)) fl_ctx₁)
        rw [hL_top, hS_top', hwt_strip]; iframe Haddr_top Hwtop'
        ipureintro; exact ⟨hq1_top, rfl, hS_top, rfl⟩
      · iexists v_llbc'
        have hwt_upd_full : w_top_llbc.update (toLLBCValHole ((vh_mid.step .loanShr).append vh_sub)) w_llbc =
            some w_top_llbc' := by
          rw [toLLBCValHole_append]; dsimp only [toLLBCValHole, toLLBCValStep]
          rw [llbc_update_append hmid_llbc_s hws_upd]
          simpa [LLBC.Val.update, hmid_look] using hwt_upd
        have hv_upd_full : v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' := by
          rw [hvh_eq, toLLBCValHole_append]; dsimp only [toLLBCValHole, toLLBCValStep]
          rw [llbc_update_append htop_llbc_s hwt_upd_full]
          simpa [LLBC.Val.update, htop_look] using hv_upd'
        have hv_sz_full : v_llbc'.sizeof = v_llbc.sizeof :=
          LLBC.Val.update_sizeof_eq htop_look hv_upd' (by simp [LLBC.Val.sizeof, hwt_sz])
        have hv_strip_full : v_llbc'.stripShrLoans = v_llbc.stripShrLoans :=
          llbc_stripShrLoans_of_update htop_look hv_upd' (by simpa [LLBC.Val.stripShrLoans] using hwt_strip)
        isplitl []; · ipureintro; exact ⟨hv_upd_full, hv_sz_full, hv_strip_full⟩
        have hh_self : hllcValUpdate? hv vh_top hw_top = some hv := hllcValUpdate?_self hv vh_top htop_hlook
        rw [hh_self] at hh_upd'; cases hh_upd'
        have hfb_eq : FracMap.add (FracMap.add (FracMap.add fb_w fb_ctx₂) fb_ctx₁) fb_ctx₀ =
            FracMap.add fb_w fb_ctx := by
          dsimp only [fb_ctx]; simp only [FracMap.add_assoc]
        have hfl_eq : FracMap.add
            (FracMap.add (FracMap.single ℓ_top qo_top.toShrFrac)
              (FracMap.add (FracMap.add (FracMap.single ℓ_s qo_s.toShrFrac) (FracMap.add fl_w fl_ctx₂)) fl_ctx₁))
            fl_ctx₀ = FracMap.add fl_w fl_ctx := by
          dsimp only [fl_ctx]
          rw [FracMap.add_comm (FracMap.single ℓ_s qo_s.toShrFrac) (FracMap.add fl_w fl_ctx₂),
              FracMap.add_assoc fl_w,
              FracMap.add_assoc fl_w,
              FracMap.add_comm (FracMap.single ℓ_top qo_top.toShrFrac)]
          simp only [FracMap.add_assoc]
        rw [← hfb_eq, ← hfl_eq]
        iexact Hv'

/-- Focus any hole `vh` with `vh.insideSharedValue = Bool.true` inside `OwnValLoanFrac`. -/
theorem OwnValLoanFrac.lookup_shr_acc
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v u : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole}
    (hin : vh.insideSharedValue = Bool.true)
    (hlook : v.lookup vh = some u) :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ∃ u_llbc hu q_u a_u fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        OwnShrPayload L S ρ q_u a_u fb_u fl_u u u_llbc hu ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : HLLCEnv)
           w w_llbc fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            w_llbc.sizeof = u_llbc.sizeof ∧
            w_llbc.stripShrLoans = u_llbc.stripShrLoans ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))⌝ -∗
          OwnShrPayload L' S' ρ' q_u a_u fb_w fl_w w w_llbc hu -∗
          ∃ v_llbc',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              v_llbc'.sizeof = v_llbc.sizeof ∧
              v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
            OwnValLoanFrac L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv) := by
  obtain ⟨vh_top, vh_sub, _, rfl⟩ := valHole_split_first_loanShr hin
  have htop_ex : ∃ ℓ_s w_s, v.lookup vh_top = some (.loanShr ℓ_s w_s) ∧ w_s.lookup vh_sub = some u := by
    cases hs : v.lookup (vh_top.step .loanShr) with
    | none => rw [val_lookup_append_none hs] at hlook; cases hlook
    | some w_s =>
      rw [val_lookup_append hs] at hlook
      simp only [LLBCSharp.Val.lookup] at hs
      split at hs <;> try contradiction
      rename_i ℓ_s _ htop; cases hs; exact ⟨ℓ_s, w_s, htop, hlook⟩
  obtain ⟨ℓ_s, w_s, htop, hsub⟩ := htop_ex
  iintro Hv
  icases (OwnValLoanFrac.lookup_loanShr_sub_acc htop hsub) $$ Hv with
    ⟨%_, %_, %_, %u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%_, %hvl, %_, %hhl, %hfb, %hfl, %hcnt⟩, _, _, Hu, Hclose⟩
  iexists u_llbc, hu, q_u, a_u, fb_u, fb_ctx, fl_u, fl_ctx
  isplitl []; · ipureintro; exact ⟨hvl, hhl, hfb, hfl, hcnt⟩
  iframe Hu Hclose

/-- **Nested sub-loan carving (`OwnValLoanFrac.carve_subloan_at_hole`)**:
    at any hole `vh` strictly inside a shared loan (`vh.insideSharedValue = Bool.true`) with
    `v.lookup vh = some u`, carves a positive fraction `(δ, q_keep)` via `OwnShrPayload.carve`,
    mints a fresh `LLBC.Loan` `ℓ_pl` via `LLBC.Iris.llbcInv_mint_sub_shrLoan`, wraps `u` into
    `.loanShr ℓ_new u` (and `u_llbc` into `.loanShr ℓ_pl u_llbc`), and returns
    `(ℓ_pl ↦addr a_u) ∗ (ℓ_pl ↦shr{δ} u_llbc.stripShrLoans)` plus the updated `OwnValLoanFrac`. -/
theorem OwnValLoanFrac.carve_subloan_at_hole {E : CoPset}
    (hsub_mask : ↑LLBC.Iris.llbcN ⊆ E)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v u v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} {ℓ_new : LLBCSharp.Loan}
    (hin : vh.insideSharedValue = Bool.true)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_new u) = some v')
    (hnot_loan : v.containsLoan ℓ_new = Bool.false) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv ={E}=∗
      ∃ (ℓ_pl : LLBC.Loan) (δ : Qp) (a_u : PL.Addr) (u_llbc v_llbc' : LLBC.Val) (hu : HLLC.Val),
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          v_llbc.update (toLLBCValHole vh) (.loanShr ℓ_pl u_llbc) = some v_llbc' ∧
          v_llbc'.sizeof = v_llbc.sizeof ∧
          v_llbc'.stripShrLoans = v_llbc.stripShrLoans ∧
          u_llbc.isLLBC = Bool.true ∧
          hllcValLookup? hv vh = some hu⌝ ∗
        (ℓ_pl ↦addr a_u) ∗
        (ℓ_pl ↦shr{δ} u_llbc.stripShrLoans) ∗
        OwnValLoanFrac (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_llbc.stripShrLoans, hu))) ρ f_bor
          (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan) v' v_llbc' hv := by
  iintro #Hinv Hv
  icases (OwnValLoanFrac.lookup_shr_acc hin hlook) $$ Hv with
    ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
  icases OwnShrPayload.isLLBC $$ Hu with %hu_llbc
  icases OwnShrPayload.carve $$ Hu with ⟨%δ, %q_keep, %hsum, Hkeep, Hcarved⟩
  imod (LLBC.Iris.llbcInv_mint_sub_shrLoan hsub_mask) $$ Hinv Hcarved with
    ⟨%ℓ_pl, #Haddr_pl, Hshr_pl⟩
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ_new (some (u_llbc.stripShrLoans, hu))
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact ShrCtx.put_ne S _ hne
  have hnot_u : u.containsLoan ℓ_new = Bool.false := by
    cases hc : u.containsLoan ℓ_new with
    | false => rfl
    | true => rw [val_lookup_containsLoan hlook hc] at hnot_loan; cases hnot_loan
  have hL_u : ∀ ℓ, u.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
    (hL ℓ (val_lookup_containsLoan hlook hc)).symm
  have hS_u : ∀ ℓ, u.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
    (hS ℓ (val_lookup_containsLoan hlook hc)).symm
  ihave Hkeep' := OwnShrPayload.congr_LS hL_u hS_u (fun _ _ => rfl) $$ Hkeep
  icases Hclose $$ %L' %S' %ρ %(.loanShr ℓ_new u) %(.loanShr ℓ_pl u_llbc)
      %fb_u %(FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) fl_u) %v' [] [Hkeep'] with
    ⟨%v_llbc', ⟨%hv_upd, %hv_sz, %hv_strip⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, rfl, rfl, hL, hS, fun _ _ => rfl⟩
  · dsimp only [OwnShrPayload]
    have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
    have hS_self : S' ℓ_new = some (u_llbc.stripShrLoans, hu) := ShrCtx.put_self _ _ _
    iexists q_keep, (PosFrac.const δ), u_llbc, fl_u
    rw [hL_self, PosFrac.const_toShrFrac]
    iframe Haddr_pl Hkeep'
    ipureintro; exact ⟨hsum, rfl, hS_self, rfl⟩
  imodintro
  iexists ℓ_pl, δ, a_u, u_llbc, v_llbc', hu
  isplitl []; · ipureintro; exact ⟨hvl, hv_upd, hv_sz, hv_strip, hu_llbc, hhl⟩
  iframe Haddr_pl Hshr_pl
  rw [← hfb, FracMap.add_assoc, ← hfl]
  iexact Hv'

/-- **Nested sub-loan carving pinned to `PlaceResFocus` address (`carve_subloan_at_loanShr_sub`)**:
    when `vh = (vh_loan.step .loanShr).append vh_sub` with `v.lookup vh_loan = some (.loanShr ℓ_s w_s)`
    and `w_s.lookup vh_sub = some u`, equates the hole's address with `a : PL.Addr` from
    `HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a` and mints `(ℓ_pl ↦addr a) ∗ (ℓ_pl ↦shr{δ} u_sub)`. -/
theorem OwnValLoanFrac.carve_subloan_at_loanShr_sub {E : CoPset}
    (hsub_mask : ↑LLBC.Iris.llbcN ⊆ E)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v w_s u v' : LLBCSharp.Val}
    {v_llbc u_pl : LLBC.Val} {hv hv_s : HLLC.Val}
    {vh_loan vh_sub : LLBCSharp.ValHole} {ℓ_s ℓ_new : LLBCSharp.Loan}
    {a_r a : PL.Addr}
    (hlook_loan : v.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hlook_sub : w_s.lookup vh_sub = some u)
    (hupd : v.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ_new u) = some v')
    (hS_s : S ℓ_s = some (u_pl, hv_s))
    (hnot_loan : v.containsLoan ℓ_new = Bool.false) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (L ℓ_s ↦addr a_r) -∗
      LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv ={E}=∗
      ∃ (ℓ_pl : LLBC.Loan) (δ : Qp) (u_llbc v_llbc' : LLBC.Val) (hu : HLLC.Val),
        ⌜v_llbc.lookup (toLLBCValHole ((vh_loan.step .loanShr).append vh_sub)) = some u_llbc ∧
          u_pl.lookup (stripShrValHole vh_sub) = some u_llbc.stripShrLoans ∧
          v_llbc.update (toLLBCValHole ((vh_loan.step .loanShr).append vh_sub)) (.loanShr ℓ_pl u_llbc) = some v_llbc' ∧
          v_llbc'.sizeof = v_llbc.sizeof ∧
          v_llbc'.stripShrLoans = v_llbc.stripShrLoans ∧
          u_llbc.isLLBC = Bool.true ∧
          hllcValLookup? hv ((vh_loan.step .loanShr).append vh_sub) = some hu⌝ ∗
        (ℓ_pl ↦addr a) ∗
        (ℓ_pl ↦shr{δ} u_llbc.stripShrLoans) ∗
        OwnValLoanFrac (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_llbc.stripShrLoans, hu))) ρ f_bor
          (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan) v' v_llbc' hv := by
  let vh := (vh_loan.step .loanShr).append vh_sub
  iintro #Hinv #Haddr_r #Hha Hv
  icases (OwnValLoanFrac.lookup_loanShr_sub_acc hlook_loan hlook_sub) $$ Hv with
    ⟨%a_s, %w_s_llbc, %hw_s, %u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hS_s', %hvl, %hupl_look, %hhl, %hfb, %hfl, _⟩, #Haddr_s, #Hha_u, Hu, Hclose⟩
  rw [hS_s] at hS_s'; injection hS_s' with heq_p; injection heq_p with hupl_eq _
  subst hupl_eq
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_r Haddr_s with %har_eq
  subst har_eq
  icases LLBC.Iris.hasShrHoleAddr_agree $$ Hha Hha_u with %hau_eq
  subst hau_eq
  icases OwnShrPayload.isLLBC $$ Hu with %hu_llbc
  icases OwnShrPayload.carve $$ Hu with ⟨%δ, %q_keep, %hsum, Hkeep, Hcarved⟩
  imod (LLBC.Iris.llbcInv_mint_sub_shrLoan hsub_mask) $$ Hinv Hcarved with
    ⟨%ℓ_pl, #Haddr_pl, Hshr_pl⟩
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ_new (some (u_llbc.stripShrLoans, hu))
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact ShrCtx.put_ne S _ hne
  have hlook_vh : v.lookup vh = some u := by
    have hs : v.lookup (vh_loan.step .loanShr) = some w_s := by simp [LLBCSharp.Val.lookup, hlook_loan]
    rw [val_lookup_append hs, hlook_sub]
  have hL_u : ∀ ℓ, u.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
    (hL ℓ (val_lookup_containsLoan hlook_vh hc)).symm
  have hS_u : ∀ ℓ, u.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
    (hS ℓ (val_lookup_containsLoan hlook_vh hc)).symm
  ihave Hkeep' := OwnShrPayload.congr_LS hL_u hS_u (fun _ _ => rfl) $$ Hkeep
  icases Hclose $$ %L' %S' %ρ %(.loanShr ℓ_new u) %(.loanShr ℓ_pl u_llbc)
      %fb_u %(FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) fl_u) %v' [] [Hkeep'] with
    ⟨%v_llbc', ⟨%hv_upd, %hv_sz, %hv_strip⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, rfl, rfl, hL, hS, fun _ _ => rfl⟩
  · dsimp only [OwnShrPayload]
    have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
    have hS_self : S' ℓ_new = some (u_llbc.stripShrLoans, hu) := ShrCtx.put_self _ _ _
    iexists q_keep, (PosFrac.const δ), u_llbc, fl_u
    rw [hL_self, PosFrac.const_toShrFrac]
    iframe Haddr_pl Hkeep'
    ipureintro; exact ⟨hsum, rfl, hS_self, rfl⟩
  imodintro
  iexists ℓ_pl, δ, u_llbc, v_llbc', hu
  isplitl []; · ipureintro; exact ⟨hvl, hupl_look, hv_upd, hv_sz, hv_strip, hu_llbc, hhl⟩
  iframe Haddr_pl Hshr_pl
  rw [← hfb, FracMap.add_assoc, ← hfl]
  iexact Hv'

/-- **Nested sub-loan ending (`OwnValLoanFrac.end_subloan_at_hole`)**:
    at any hole `vh` strictly inside a shared loan (`vh.insideSharedValue = Bool.true`) with
    `v.lookup vh = some (.loanShr ℓ_in w)` and `v.countLoanShr ℓ_in ≤ 1`, consumes
    `optShrTok L S ℓ_in (f_loan ℓ_in)`, absorbs `shrValCells q_out` via `OwnShrPayload.absorb`,
    and unwraps `.loanShr ℓ_in w` to `w` (and `.loanShr (L ℓ_in) w_llbc` to `w_llbc`). -/
theorem OwnValLoanFrac.end_subloan_at_hole
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v w v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} {ℓ_in : LLBCSharp.Loan}
    (hin : vh.insideSharedValue = Bool.true)
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (huniq : v.countLoanShr ℓ_in ≤ 1) :
    ⊢@{IProp GF}
      optShrTok L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv -∗
      ∃ w_llbc v_llbc',
        ⌜v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) w_llbc) ∧
          v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
          w_llbc.isLLBC = Bool.true ∧
          v_llbc'.sizeof = v_llbc.sizeof ∧
          v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
        OwnValLoanFrac L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v' v_llbc' hv := by
  iintro Htok Hv
  icases (OwnValLoanFrac.lookup_shr_acc hin hlook) $$ Hv with
    ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hvl, %_, %hfb, %hfl, %hcnt_ctx⟩, Hu, Hclose⟩
  have hle_v : (LLBCSharp.Val.loanShr ℓ_in w).countLoanShr ℓ_in ≤ v.countLoanShr ℓ_in :=
    val_lookup_countLoanShr_le hlook
  have hw_cnt : w.countLoanShr ℓ_in = 0 := by
    simp [LLBCSharp.Val.countLoanShr] at hle_v; omega
  have hw_not : w.containsLoanShr ℓ_in = Bool.false := by
    cases hc : w.containsLoanShr ℓ_in with
    | false => rfl
    | true => have := val_countLoanShr_pos_iff.mp hc; omega
  have hctx_none : fl_ctx ℓ_in = none := by
    cases hc : fl_ctx ℓ_in with
    | none => rfl
    | some _ =>
      have hlt := hcnt_ctx ℓ_in (by simp [hc])
      simp [LLBCSharp.Val.countLoanShr] at hlt; omega
  ihave Hu' : (∃ (q_keep q_out : PosFrac) (v_in_llbc : LLBC.Val) (f_loan_in : FracMap),
      ⌜q_u = q_keep + q_out ∧ u_llbc = .loanShr (L ℓ_in) v_in_llbc ∧
        S ℓ_in = some (v_in_llbc.stripShrLoans, hu) ∧
        fl_u = FracMap.add (FracMap.single ℓ_in q_out.toShrFrac) f_loan_in⌝ ∗
      (L ℓ_in ↦addr a_u) ∗
      OwnShrPayload L S ρ q_keep a_u fb_u f_loan_in w v_in_llbc hu) $$ [Hu]
  · dsimp only [OwnShrPayload]; iexact Hu
  icases Hu' with ⟨%q_keep, %q_out, %w_llbc, %fl_in, %hp_u, #Haddr_in, Hw_pay⟩
  rcases hp_u with ⟨hq_u, rfl, hS_in, rfl⟩
  subst hq_u
  icases OwnShrPayload.isLLBC $$ Hw_pay with %hw_llbc
  icases OwnShrPayload.frac_loan_isSome_iff $$ Hw_pay with %hfl_in_dom
  have hfl_in_none : fl_in ℓ_in = none := by
    have hs := hfl_in_dom ℓ_in; rw [hw_not] at hs; cases hf : fl_in ℓ_in <;> simp_all
  have hfl_self : f_loan ℓ_in = some q_out.toShrFrac := by
    simp only [hfl, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true,
        ↓reduceIte, hfl_in_none, hctx_none, optQpAdd_none_right]
  ihave Htok0 : optShrTok (GF := GF) L S ℓ_in (some q_out.toShrFrac) $$ [Htok]
  · rw [← hfl_self]; iexact Htok
  ihave Htok' : (∃ a_pl u_pl hv_s,
      ⌜S ℓ_in = some (u_pl, hv_s)⌝ ∗ shrLoanTokFrac (L ℓ_in) q_out.toShrFrac u_pl ∗ (L ℓ_in ↦addr a_pl)) $$ [Htok0]
  · dsimp only [optShrTok]; iexact Htok0
  icases Htok' with ⟨%_, %u_pl, %hv_s, %hS_in', Hshr, _⟩
  rw [hS_in] at hS_in'; cases hS_in'
  icases (shrLoanTokFrac_addr_equiv (a := a_u)).mp $$ [Hshr] with ⟨_, Hcells_out⟩
  · iframe Haddr_in Hshr
  ihave Hcells_out' : shrValCellsN (GF := GF) q_out.val a_u w_llbc.stripShrLoans $$ [Hcells_out]
  · rw [show q_out.val = q_out.toShrFrac.val from rfl]; iexact Hcells_out
  icases OwnShrPayload.absorb $$ [Hw_pay Hcells_out'] with Hw_abs
  · iframe Hw_pay Hcells_out'
  icases Hclose $$ %L %S %ρ %w %w_llbc %fb_u %fl_in %v' [] Hw_abs with
    ⟨%v_llbc', ⟨%hv_upd, %hv_sz, %hv_strip⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hfl_rest : FracMap.add fl_in fl_ctx = (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') := by
    funext ℓ'; by_cases h : ℓ' = ℓ_in
    · subst h; simp [hfl_in_none, hctx_none]
    · simp [h, hfl]
  iexists w_llbc, v_llbc'
  isplitl []; · ipureintro; exact ⟨hvl, hv_upd, hw_llbc, hv_sz, hv_strip⟩
  rw [hfb, ← hfl_rest]; iexact Hv'

/-! ### Hole-Focused `copyValEnv_at_hole` & Peek Helpers -/

theorem OwnValLoanFrac.copyValEnv_at_hole
    {m : SymMode} {S_env : EnvState} {ρ' : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f_bor f_loan : FracMap}
    {v_root u v_copy : LLBCSharp.Val} {v_loc : LLBC.Val} {hv_root : HLLC.Val}
    {vh : LLBCSharp.ValHole}
    (hlook : v_root.lookup vh = some u)
    (hcopy : LLBCSharp.CopyValEnv m S_env u v_copy ρ')
    (hclosed : ∀ σ, v_root.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnValLoanFrac (GF := GF) L S S_env.ρ f_bor f_loan v_root v_loc hv_root ⊢
      ∃ u_llbc v_copy_llbc hu fb_u fb_ctx,
        ⌜v_loc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv_root vh = some hu ∧
          LLBC.CopyVal u_llbc v_copy_llbc ∧
          f_bor = FracMap.add fb_u fb_ctx⌝ ∗
        OwnValLoanFrac L S ρ' (FracMap.add fb_u.half fb_ctx) f_loan v_root v_loc hv_root ∗
        OwnValLoanFrac L S ρ' fb_u.half FracMap.empty v_copy v_copy_llbc hu := by
  have hclosed_u : ∀ σ, u.containsSym σ = Bool.true → ¬ S_env.FreshSym σ := fun σ hc =>
    hclosed σ (val_lookup_containsSym hlook hc)
  have hsym_root : ∀ σ, v_root.containsSym σ = Bool.true →
      ρ'.lookup? (symVar σ) = S_env.ρ.lookup? (symVar σ) :=
    fun σ hc => CopyValEnv.lookup?_sym_of_not_fresh hcopy (hclosed σ hc)
  cases hin : vh.insideSharedValue with
  | false =>
    iintro Hroot
    icases (OwnValLoanFrac.lookup_update_acc hlook hin) $$ Hroot with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
       ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    icases (OwnValLoanFrac.copyValEnv hcopy hclosed_u) $$ Hu with ⟨%v_copy_llbc, %hcopy_llbc, Hu_half, Hcopy⟩
    icases Hclose $$ %L %S %ρ' %u %u_llbc %hu %fb_u.half %fl_u %v_root [] Hu_half with
      ⟨%v_loc', %hv_root', ⟨%hv_upd, %hh_upd⟩, Hroot'⟩
    · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hlook, fun _ _ => rfl, fun _ _ => rfl, hsym_root⟩
    rw [LLBC.Val.update_self_of_lookup hvl] at hv_upd; cases hv_upd
    rw [hllcValUpdate?_self hv_root vh hhl] at hh_upd; cases hh_upd
    iexists u_llbc, v_copy_llbc, hu, fb_u, fb_ctx
    rw [hfl]; iframe Hroot' Hcopy
    ipureintro; exact ⟨hvl, hhl, hcopy_llbc, hfb⟩
  | true =>
    iintro Hroot
    icases (OwnValLoanFrac.lookup_shr_acc hin hlook) $$ Hroot with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
       ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    icases (OwnShrPayload.copyValEnv hcopy hclosed_u) $$ Hu with ⟨%v_copy_llbc, %hcopy_llbc, Hu_half, Hcopy⟩
    icases Hclose $$ %L %S %ρ' %u %u_llbc %fb_u.half %fl_u %v_root [] Hu_half with
      ⟨%v_loc', ⟨%hv_upd, _, _⟩, Hroot'⟩
    · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hlook, rfl, rfl,
        fun _ _ => rfl, fun _ _ => rfl, hsym_root⟩
    rw [LLBC.Val.update_self_of_lookup hvl] at hv_upd; cases hv_upd
    iexists u_llbc, v_copy_llbc, hu, fb_u, fb_ctx
    rw [hfl]; iframe Hroot' Hcopy
    ipureintro; exact ⟨hvl, hhl, hcopy_llbc, hfb⟩

theorem OwnValFrac.peek_pair {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v₀ v₁ : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.pair v₀ v₁) u_llbc hu ⊢
      ∃ u₀ u₁, ⌜u_llbc = .pair u₀ u₁ ∧ u₀.sizeof = v₀.sizeof⌝ ∗
        OwnValFrac L S ρ f (.pair v₀ v₁) u_llbc hu := by
  unfold OwnValFrac; dsimp only [OwnValLoanFrac]
  iintro ⟨%f_loan, %u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
  icases OwnValLoanFrac.sizeof_eq $$ H₀ with %hsz₀
  iexists u₀, u₁
  isplitl []; · ipureintro; exact ⟨hp.1, hsz₀⟩
  iexists f_loan
  iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
  iframe H₀ H₁; ipureintro; exact hp

theorem OwnValFrac.peek_borrowMut {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {ℓ : LLBCSharp.Loan} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.borrowMut ℓ v) u_llbc hu ⊢
      ∃ u_in, ⌜u_llbc = .borrowMut (L ℓ) u_in⌝ ∗
        OwnValFrac L S ρ f (.borrowMut ℓ v) u_llbc hu := by
  unfold OwnValFrac; dsimp only [OwnValLoanFrac]
  iintro ⟨%f_loan, %u_in, %heq, Hin⟩
  iexists u_in
  isplitl []; · ipureintro; exact heq
  iexists f_loan; iexists u_in; iframe Hin; ipureintro; exact heq

theorem OwnValFrac.peek_borrowShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.borrowShr ℓ τ) u_llbc hu ⊢
      ∃ a_pl u_pl hv_s,
        ⌜u_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hu = hv_s⌝ ∗
        (L ℓ ↦addr a_pl) ∗
        OwnValFrac L S ρ f (.borrowShr ℓ τ) u_llbc hu := by
  unfold OwnValFrac; dsimp only [OwnValLoanFrac]
  iintro ⟨%f_loan, %q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
  iexists a_pl, u_pl, hv_s
  isplitl []; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  isplitl []; · iexact Haddr
  iexists f_loan
  iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hp

theorem OwnValFrac.peek_borrowRes {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.borrowRes ℓ τ) u_llbc hu ⊢
      ∃ a_pl u_pl hv_s,
        ⌜u_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hu = hv_s⌝ ∗
        (L ℓ ↦addr a_pl) ∗
        OwnValFrac L S ρ f (.borrowRes ℓ τ) u_llbc hu := by
  unfold OwnValFrac; dsimp only [OwnValLoanFrac]
  iintro ⟨%f_loan, %q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
  iexists a_pl, u_pl, hv_s
  isplitl []; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  isplitl []; · iexact Haddr
  iexists f_loan
  iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hp

theorem OwnValFrac.peek_loanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {ℓ : LLBCSharp.Loan} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.loanShr ℓ v) u_llbc hu ⊢
      ∃ a v_in_llbc,
        ⌜u_llbc = .loanShr (L ℓ) v_in_llbc ∧ S ℓ = some (v_in_llbc.stripShrLoans, hu) ∧
          ValMatchesLLBC L S ρ v v_in_llbc.stripShrLoans hu⌝ ∗
        (L ℓ ↦addr a) ∗
        OwnValFrac L S ρ f (.loanShr ℓ v) u_llbc hu := by
  unfold OwnValFrac; dsimp only [OwnValLoanFrac]
  iintro ⟨%f_loan, %q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hpay⟩
  icases OwnShrPayload.valMatchesLLBC $$ Hpay with %hm
  iexists a, v_in
  isplitl []; · ipureintro; exact ⟨hp.2.1, hp.2.2.1, hm⟩
  isplitl []; · iexact Haddr
  iexists f_loan
  iexists q_k, q_o, a, v_in, fl_in; iframe Haddr Hpay; ipureintro; exact hp

end OwnValLemmas

end LeanDev.LLBCSharp.IrisWP



