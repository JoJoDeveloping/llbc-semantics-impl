import LeanDev.LLBC.Iris
import LeanDev.LLBCSharp.StateWF.CountingBase
import LeanDev.LLBCSharp.Basic.SemanticsITree
import LeanDev.LLBCSharp.IrisWP.ITreeRefRules
import LeanDev.LLBCSharp.IrisWP.OwnValShrSplit

/-!
# Value-Level Ownership for `LLBCSharp` -> `(LLBC.Iris, DataVal)` (`OwnVal`)

Defines the pure translation bridges (`toLLBCLit`, `toLLBCValStep`,
`toLLBCValHole`, `toLLBCTy`, `OwnPlainVal`, `OwnPlainValTy`) and modular fractional
value-level ownership (`OwnValFrac` and `OwnVal`) bridging `LLBCSharp.Val`,
`LLBC.Val`, and `DataVal`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Pure Bridges (`toLLBCLit`, `toLLBCValStep`, `toLLBCValHole`, `toLLBCTy`, `OwnPlainVal`) -/

/-- Translate an `LLBCSharp.Lit` to an `LLBC.Lit`. -/
abbrev toLLBCLit : LLBCSharp.Lit → LLBC.Lit :=
  LLBCSharp.evalLitData

@[simp] theorem toLLBCLit_bool (b : Bool) : toLLBCLit (.bool b) = .bool b := rfl
@[simp] theorem toLLBCLit_int (n : Int) : toLLBCLit (.int n) = .int n := rfl
@[simp] theorem toLLBCLit_unit : toLLBCLit .unit = .unit := rfl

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
  | .unsafeCell τ => .unsafeCell (toLLBCTy τ)
  | .adt s => .adt s

@[simp]
theorem sizeof_toLLBCTy (τ : LLBCSharp.Ty) : (toLLBCTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [toLLBCTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, *]

@[simp]
theorem eraseTyDataLLBC_toLLBCTy (τ : LLBCSharp.Ty) :
    LLBC.eraseTyDataLLBC (toLLBCTy τ) = eraseTyData τ := by
  induction τ <;> simp [toLLBCTy, eraseTyData, *]

@[simp]
theorem toLLBCTy_isFreeze (τ : LLBCSharp.Ty) :
    (toLLBCTy τ).isFreeze = τ.isFreeze := by
  induction τ <;> simp [toLLBCTy, LLBC.Ty.isFreeze, LLBCSharp.Ty.isFreeze, *]

private theorem toLLBCTy_isSend_and_isSync (τ : LLBCSharp.Ty) :
    (toLLBCTy τ).isSend = τ.isSend ∧ (toLLBCTy τ).isSync = τ.isSync := by
  induction τ <;> simp [toLLBCTy, LLBC.Ty.isSend, LLBC.Ty.isSync, LLBCSharp.Ty.isSend, LLBCSharp.Ty.isSync, *]

@[simp]
theorem toLLBCTy_isSend (τ : LLBCSharp.Ty) :
    (toLLBCTy τ).isSend = τ.isSend :=
  (toLLBCTy_isSend_and_isSync τ).1

@[simp]
theorem toLLBCTy_isSync (τ : LLBCSharp.Ty) :
    (toLLBCTy τ).isSync = τ.isSync :=
  (toLLBCTy_isSend_and_isSync τ).2

@[simp]
theorem toLLBCTy_isCopy (τ : LLBCSharp.Ty) :
    (toLLBCTy τ).isCopy = τ.isCopy := by
  induction τ <;> simp [toLLBCTy, LLBC.Ty.isCopy, LLBCSharp.Ty.isCopy, *]

/-- Pure structural correspondence between plain owned `LLBC.Val` and `DataVal`. -/
abbrev OwnPlainVal := LLBC.OwnPlainValLLBC

namespace OwnPlainVal

theorem isLLBC {v : LLBC.Val} {hv : DataVal} (h : OwnPlainVal v hv) :
    v.isLLBC = Bool.true :=
  LLBC.OwnPlainValLLBC.isLLBC h

theorem hasNoLoanShr {v : LLBC.Val} {hv : DataVal} (h : OwnPlainVal v hv) :
    v.hasNoLoanShr = Bool.true :=
  LLBC.OwnPlainValLLBC.hasNoLoanShr h

theorem hasOuterLoan_false {v : LLBC.Val} {hv : DataVal} (h : OwnPlainVal v hv) :
    v.hasOuterLoan = Bool.false :=
  LLBC.OwnPlainValLLBC.hasOuterLoan_false h

theorem stripShrLoans {v : LLBC.Val} {hv : DataVal} (h : OwnPlainVal v hv) :
    v.stripShrLoans = v :=
  LLBC.OwnPlainValLLBC.stripShrLoans h

end OwnPlainVal

/-- Pure structural correspondence between plain shared `LLBC.Val`
    (`lit`, `rawPtr`, `unsafeCellShr`, `adtShr`, `pair`, `left`, `right`) and `DataVal`. -/
inductive ShrPlainVal : LLBC.Val → DataVal → Prop where
  | lit (l : LLBC.Lit) : ShrPlainVal (.lit l) (.lit l)
  | rawPtr (bi off : Nat) : ShrPlainVal (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell (τ : LLBC.Ty) (cid : LLBC.CellId) (γ_sh : Nat) :
      ShrPlainVal (.unsafeCellShr τ cid γ_sh) (.cellId cid)
  | adt (s : LLBC.AdtSpec) (mv shrAux : LLBC.ModelVal) :
      ShrPlainVal (.adtShr s mv shrAux) (.adt s.name mv)
  | pair {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal}
      (h₀ : ShrPlainVal v₀ hv₀) (h₁ : ShrPlainVal v₁ hv₁) :
      ShrPlainVal (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {v : LLBC.Val} {τ₁ : LLBC.Ty} {hv : DataVal}
      (h : ShrPlainVal v hv) :
      ShrPlainVal (.left v τ₁) (.inl hv)
  | right {v : LLBC.Val} {τ₀ : LLBC.Ty} {hv : DataVal}
      (h : ShrPlainVal v hv) :
      ShrPlainVal (.right v τ₀) (.inr hv)

namespace ShrPlainVal

theorem isLLBC {v : LLBC.Val} {hv : DataVal} (h : ShrPlainVal v hv) :
    v.isLLBC = Bool.true := by
  induction h <;> simp [LLBC.Val.isLLBC, *]

theorem hasNoLoanShr {v : LLBC.Val} {hv : DataVal} (h : ShrPlainVal v hv) :
    v.hasNoLoanShr = Bool.true := by
  induction h <;> simp [LLBC.Val.hasNoLoanShr, *]

theorem hasOuterLoan_false {v : LLBC.Val} {hv : DataVal} (h : ShrPlainVal v hv) :
    v.hasOuterLoan = Bool.false := by
  induction h <;> simp [LLBC.Val.hasOuterLoan, *]

theorem stripShrLoans {v : LLBC.Val} {hv : DataVal} (h : ShrPlainVal v hv) :
    v.stripShrLoans = v :=
  LLBC.Val.stripShrLoans_eq_self h.hasNoLoanShr

end ShrPlainVal

/-- Type-indexed owned plain-value correspondence `OwnPlainValTy τ v_llbc hv`,
    enforcing constructor alignment and sum-branch padding sizes matching `τ`. -/
inductive OwnPlainValTy : LLBCSharp.Ty → LLBC.Val → DataVal → Prop where
  | bool (b : Bool) : OwnPlainValTy .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : OwnPlainValTy .int (.lit (.int n)) (.lit (.int n))
  | unit : OwnPlainValTy .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : LLBCSharp.Ty) :
      OwnPlainValTy (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell {τ : LLBCSharp.Ty} {cid : LLBC.CellId} {vs : PL.PLVal}
      (hlen : vs.length = τ.sizeof) :
      OwnPlainValTy (.unsafeCell τ) (.unsafeCell (toLLBCTy τ) cid vs) (.cellId cid)
  | adt {s : LLBC.AdtSpec} {mv ownAux : LLBC.ModelVal} {vs : PL.PLVal}
      (hmv : LLBC.ModelValHasTy mv s.model) (hlen : vs.length = s.sizeof) :
      OwnPlainValTy (.adt s) (.adt s mv ownAux vs) (.adt s.name mv)
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal}
      (h₀ : OwnPlainValTy τ₀ v₀ hv₀) (h₁ : OwnPlainValTy τ₁ v₁ hv₁) :
      OwnPlainValTy (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv : DataVal}
      (h : OwnPlainValTy τ₀ v hv) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof) :
      OwnPlainValTy (.sum τ₀ τ₁) (.left v τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv : DataVal}
      (h : OwnPlainValTy τ₁ v hv) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof) :
      OwnPlainValTy (.sum τ₀ τ₁) (.right v τ₀_llbc) (.inr hv)

namespace OwnPlainValTy

theorem to_ownPlainVal {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy τ v hv) : OwnPlainVal v hv := by
  induction h with
  | bool b => exact .lit (.bool b)
  | int n => exact .lit (.int n)
  | unit => exact .lit .unit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ => exact .unsafeCell _ _ _
  | adt _ _ => exact .adt _ _ _ _
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

theorem to_llbc {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal} :
    OwnPlainValTy τ v hv ↔ LLBC.OwnPlainValTyLLBC (toLLBCTy τ) v hv := by
  constructor
  · intro h
    induction h with
    | bool b => exact .bool b
    | int n => exact .int n
    | unit => exact .unit
    | rawPtr bi off τ => exact .rawPtr bi off (toLLBCTy τ)
    | unsafeCell hlen => exact .unsafeCell (by simpa [sizeof_toLLBCTy] using hlen)
    | adt hmv hlen => exact .adt hmv hlen
    | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
    | left _ hsz₁ ih => exact .left ih (by simpa [sizeof_toLLBCTy] using hsz₁)
    | right _ hsz₀ ih => exact .right ih (by simpa [sizeof_toLLBCTy] using hsz₀)
  · intro h
    induction τ generalizing v hv with
    | bool => cases h with | bool b => exact .bool b
    | int => cases h with | int n => exact .int n
    | unit => cases h; exact .unit
    | rawPtr τ => cases h with | rawPtr bi off _ => exact .rawPtr bi off τ
    | unsafeCell τ =>
      cases h with | unsafeCell hlen => exact .unsafeCell (by simpa [sizeof_toLLBCTy] using hlen)
    | adt s => cases h with | adt hmv hlen => exact .adt hmv hlen
    | ref _ _ | refMut _ _ => cases h
    | pair τ₀ τ₁ ih₀ ih₁ => cases h with | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
    | sum τ₀ τ₁ ih₀ ih₁ =>
      cases h with
      | left h₀ hsz₁ => exact .left (ih₀ h₀) (by simpa [sizeof_toLLBCTy] using hsz₁)
      | right h₁ hsz₀ => exact .right (ih₁ h₁) (by simpa [sizeof_toLLBCTy] using hsz₀)

theorem sizeof_eq {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy τ v hv) : v.sizeof = τ.sizeof := by
  induction h <;> simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, *]

theorem copy_self {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy τ v hv) (hcopy : τ.isCopy = Bool.true) : LLBC.CopyVal v v := by
  induction h with
  | bool b => exact .scalar (.bool b)
  | int n => exact .scalar (.int n)
  | unit => exact .scalar .unit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ => simp [LLBCSharp.Ty.isCopy] at hcopy
  | adt _ _ => simp [LLBCSharp.Ty.isCopy] at hcopy
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .pair (ih₀ hcopy.1) (ih₁ hcopy.2)
  | left _ _ ih =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .sumLeft (ih hcopy.1)
  | right _ _ ih =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .sumRight (ih hcopy.2)

theorem valHasType {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy τ v hv) : DataValHasTy hv (eraseTyData τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ => exact .cellId _
  | adt hmv _ => exact .adt rfl hmv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

theorem inv_int {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy .int v hv) : ∃ n : Int, v = .lit (.int n) ∧ hv = .lit (.int n) := by
  cases h with | int n => exact ⟨n, rfl, rfl⟩

theorem inv_bool {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy .bool v hv) : ∃ b : Bool, v = .lit (.bool b) ∧ hv = .lit (.bool b) := by
  cases h with | bool b => exact ⟨b, rfl, rfl⟩

theorem inv_unit {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy .unit v hv) : v = .lit .unit ∧ hv = .lit .unit := by
  cases h; exact ⟨rfl, rfl⟩

theorem inv_rawPtr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy (.rawPtr τ) v hv) :
    ∃ bi off : Nat, v = .rawPtr bi off ∧ hv = .rawPtr bi off := by
  cases h with | rawPtr bi off _ => exact ⟨bi, off, rfl, rfl⟩

theorem inv_unsafeCell {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy (.unsafeCell τ) v hv) :
    ∃ (cid : LLBC.CellId) (vs : PL.PLVal),
      v = .unsafeCell (toLLBCTy τ) cid vs ∧ hv = .cellId cid ∧ vs.length = τ.sizeof := by
  cases h with | unsafeCell hlen => exact ⟨_, _, rfl, rfl, hlen⟩

theorem inv_adt {s : LLBC.AdtSpec} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy (.adt s) v hv) :
    ∃ (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt s mv ownAux vs ∧ hv = .adt s.name mv ∧
      LLBC.ModelValHasTy mv s.model ∧ vs.length = s.sizeof := by
  cases h with | adt hmv hlen => exact ⟨_, _, _, rfl, rfl, hmv, hlen⟩

theorem inv_pair {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy (.pair τ₀ τ₁) v hv) :
    ∃ v₀ v₁ hv₀ hv₁, v = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      OwnPlainValTy τ₀ v₀ hv₀ ∧ OwnPlainValTy τ₁ v₁ hv₁ := by
  cases h with | pair h₀ h₁ => exact ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

theorem inv_sum {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy (.sum τ₀ τ₁) v hv) :
    (∃ v₀ τ₁_llbc hv₀, v = .left v₀ τ₁_llbc ∧ hv = .inl hv₀ ∧
      τ₁_llbc.sizeof = τ₁.sizeof ∧ v₀.sizeof = τ₀.sizeof ∧ OwnPlainValTy τ₀ v₀ hv₀) ∨
    (∃ v₁ τ₀_llbc hv₁, v = .right v₁ τ₀_llbc ∧ hv = .inr hv₁ ∧
      τ₀_llbc.sizeof = τ₀.sizeof ∧ v₁.sizeof = τ₁.sizeof ∧ OwnPlainValTy τ₁ v₁ hv₁) := by
  cases h with
  | left h₀ hsz => exact Or.inl ⟨_, _, _, rfl, rfl, hsz, h₀.sizeof_eq, h₀⟩
  | right h₁ hsz => exact Or.inr ⟨_, _, _, rfl, rfl, hsz, h₁.sizeof_eq, h₁⟩

theorem inv_sum_left {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv₀ : DataVal}
    (h : OwnPlainValTy (.sum τ₀ τ₁) v (.inl hv₀)) :
    ∃ v₀ τ₁_llbc, v = .left v₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ OwnPlainValTy τ₀ v₀ hv₀ := by
  cases h with | left h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

theorem inv_sum_right {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv₀ : DataVal}
    (h : OwnPlainValTy (.sum τ₀ τ₁) v (.inr hv₀)) :
    ∃ v₀ τ₀_llbc, v = .right v₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ OwnPlainValTy τ₁ v₀ hv₀ := by
  cases h with | right h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

end OwnPlainValTy

/-- Type-indexed shared plain-value correspondence `ShrPlainValTy τ u_llbc hv`,
    matching `.unsafeCellShr` and `.adtShr` in shared payloads. -/
inductive ShrPlainValTy : LLBCSharp.Ty → LLBC.Val → DataVal → Prop where
  | bool (b : Bool) : ShrPlainValTy .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : ShrPlainValTy .int (.lit (.int n)) (.lit (.int n))
  | unit : ShrPlainValTy .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : LLBCSharp.Ty) :
      ShrPlainValTy (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell (τ : LLBCSharp.Ty) (cid : LLBC.CellId) (γ_sh : Nat) :
      ShrPlainValTy (.unsafeCell τ) (.unsafeCellShr (toLLBCTy τ) cid γ_sh) (.cellId cid)
  | adt {s : LLBC.AdtSpec} {mv shrAux : LLBC.ModelVal}
      (hmv : LLBC.ModelValHasTy mv s.model) :
      ShrPlainValTy (.adt s) (.adtShr s mv shrAux) (.adt s.name mv)
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal}
      (h₀ : ShrPlainValTy τ₀ v₀ hv₀) (h₁ : ShrPlainValTy τ₁ v₁ hv₁) :
      ShrPlainValTy (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv : DataVal}
      (h : ShrPlainValTy τ₀ v hv) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof) :
      ShrPlainValTy (.sum τ₀ τ₁) (.left v τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv : DataVal}
      (h : ShrPlainValTy τ₁ v hv) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof) :
      ShrPlainValTy (.sum τ₀ τ₁) (.right v τ₀_llbc) (.inr hv)

namespace ShrPlainValTy

theorem to_shrPlainVal {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : ShrPlainVal v hv := by
  induction h with
  | bool b => exact .lit (.bool b)
  | int n => exact .lit (.int n)
  | unit => exact .lit .unit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ _ _ => exact .unsafeCell _ _ _
  | adt _ => exact .adt _ _ _
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

theorem to_llbc {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal} :
    ShrPlainValTy τ v hv ↔ LLBC.ShrPlainValTyLLBC (toLLBCTy τ) v hv := by
  constructor
  · intro h
    induction h with
    | bool b => exact .bool b
    | int n => exact .int n
    | unit => exact .unit
    | rawPtr bi off τ => exact .rawPtr bi off (toLLBCTy τ)
    | unsafeCell τ cid γ_sh => exact .unsafeCell (toLLBCTy τ) cid γ_sh
    | adt hmv => exact .adt hmv
    | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
    | left _ hsz₁ ih => exact .left ih (by simpa [sizeof_toLLBCTy] using hsz₁)
    | right _ hsz₀ ih => exact .right ih (by simpa [sizeof_toLLBCTy] using hsz₀)
  · intro h
    induction τ generalizing v hv with
    | bool => cases h with | bool b => exact .bool b
    | int => cases h with | int n => exact .int n
    | unit => cases h; exact .unit
    | rawPtr τ => cases h with | rawPtr bi off _ => exact .rawPtr bi off τ
    | unsafeCell τ => cases h with | unsafeCell _ cid γ_sh => exact .unsafeCell τ cid γ_sh
    | adt s => cases h with | adt hmv => exact .adt hmv
    | ref _ _ | refMut _ _ => cases h
    | pair τ₀ τ₁ ih₀ ih₁ => cases h with | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
    | sum τ₀ τ₁ ih₀ ih₁ =>
      cases h with
      | left h₀ hsz₁ => exact .left (ih₀ h₀) (by simpa [sizeof_toLLBCTy] using hsz₁)
      | right h₁ hsz₀ => exact .right (ih₁ h₁) (by simpa [sizeof_toLLBCTy] using hsz₀)

theorem sizeof_eq {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : v.sizeof = τ.sizeof := by
  induction h <;> simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, *]

theorem isLLBC {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : v.isLLBC = Bool.true :=
  h.to_shrPlainVal.isLLBC

theorem hasNoLoanShr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : v.hasNoLoanShr = Bool.true :=
  h.to_shrPlainVal.hasNoLoanShr

theorem hasOuterLoan_false {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : v.hasOuterLoan = Bool.false :=
  h.to_shrPlainVal.hasOuterLoan_false

theorem stripShrLoans {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : v.stripShrLoans = v :=
  h.to_shrPlainVal.stripShrLoans

theorem valHasType {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : DataValHasTy hv (eraseTyData τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ _ _ => exact .cellId _
  | adt hmv => exact .adt rfl hmv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

theorem inv_int {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy .int v hv) : ∃ n : Int, v = .lit (.int n) ∧ hv = .lit (.int n) := by
  cases h with | int n => exact ⟨n, rfl, rfl⟩

theorem inv_bool {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy .bool v hv) : ∃ b : Bool, v = .lit (.bool b) ∧ hv = .lit (.bool b) := by
  cases h with | bool b => exact ⟨b, rfl, rfl⟩

theorem inv_unit {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy .unit v hv) : v = .lit .unit ∧ hv = .lit .unit := by
  cases h; exact ⟨rfl, rfl⟩

theorem inv_rawPtr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy (.rawPtr τ) v hv) :
    ∃ bi off : Nat, v = .rawPtr bi off ∧ hv = .rawPtr bi off := by
  cases h with | rawPtr bi off _ => exact ⟨bi, off, rfl, rfl⟩

theorem inv_unsafeCell {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy (.unsafeCell τ) v hv) :
    ∃ (cid : LLBC.CellId) (γ_sh : Nat),
      v = .unsafeCellShr (toLLBCTy τ) cid γ_sh ∧ hv = .cellId cid := by
  cases h with | unsafeCell _ cid γ_sh => exact ⟨cid, γ_sh, rfl, rfl⟩

theorem inv_adt {s : LLBC.AdtSpec} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy (.adt s) v hv) :
    ∃ (mv shrAux : LLBC.ModelVal),
      v = .adtShr s mv shrAux ∧ hv = .adt s.name mv ∧ LLBC.ModelValHasTy mv s.model := by
  cases h with | adt hmv => exact ⟨_, _, rfl, rfl, hmv⟩

theorem inv_pair {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy (.pair τ₀ τ₁) v hv) :
    ∃ v₀ v₁ hv₀ hv₁, v = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      ShrPlainValTy τ₀ v₀ hv₀ ∧ ShrPlainValTy τ₁ v₁ hv₁ := by
  cases h with | pair h₀ h₁ => exact ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

theorem inv_sum {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy (.sum τ₀ τ₁) v hv) :
    (∃ v₀ τ₁_llbc hv₀, v = .left v₀ τ₁_llbc ∧ hv = .inl hv₀ ∧
      τ₁_llbc.sizeof = τ₁.sizeof ∧ v₀.sizeof = τ₀.sizeof ∧ ShrPlainValTy τ₀ v₀ hv₀) ∨
    (∃ v₁ τ₀_llbc hv₁, v = .right v₁ τ₀_llbc ∧ hv = .inr hv₁ ∧
      τ₀_llbc.sizeof = τ₀.sizeof ∧ v₁.sizeof = τ₁.sizeof ∧ ShrPlainValTy τ₁ v₁ hv₁) := by
  cases h with
  | left h₀ hsz => exact Or.inl ⟨_, _, _, rfl, rfl, hsz, h₀.sizeof_eq, h₀⟩
  | right h₁ hsz => exact Or.inr ⟨_, _, _, rfl, rfl, hsz, h₁.sizeof_eq, h₁⟩

theorem inv_sum_left {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv₀ : DataVal}
    (h : ShrPlainValTy (.sum τ₀ τ₁) v (.inl hv₀)) :
    ∃ v₀ τ₁_llbc, v = .left v₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ ShrPlainValTy τ₀ v₀ hv₀ := by
  cases h with | left h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

theorem inv_sum_right {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {hv₀ : DataVal}
    (h : ShrPlainValTy (.sum τ₀ τ₁) v (.inr hv₀)) :
    ∃ v₀ τ₀_llbc, v = .right v₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ ShrPlainValTy τ₁ v₀ hv₀ := by
  cases h with | right h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

end ShrPlainValTy

theorem shareRel_ownPlainValTy_iff_shrPlainValTy {v_own u_shr : LLBC.Val}
    (h : LLBC.ShareRel v_own u_shr) {τ : LLBCSharp.Ty} {hv : DataVal} :
    OwnPlainValTy τ v_own hv ↔ ShrPlainValTy τ u_shr hv := by
  rw [OwnPlainValTy.to_llbc, ShrPlainValTy.to_llbc]
  exact LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy h

/-! ## Section 2: Shared-Loan Context (`ShrCtx`) and Fractional Accounting (`FracMap`) -/

/-- Canonical shared-loan target map: maps each active shared loan `ℓ : LLBCSharp.Loan`
    to `(u_pl, hv_s)`, the runtime `LLBC.Val` stored in `ℓ_pl ↦shr{q} u_pl` and its `DataVal`. -/
abbrev ShrCtx := LLBCSharp.Loan → Option (LLBC.Val × DataVal)

namespace ShrCtx

def put (S : ShrCtx) (ℓ : LLBCSharp.Loan) (v? : Option (LLBC.Val × DataVal)) : ShrCtx :=
  fun ℓ' => if ℓ' == ℓ then v? else S ℓ'

@[simp] theorem put_self (S : ShrCtx) (ℓ : LLBCSharp.Loan) (v? : Option (LLBC.Val × DataVal)) :
    (S.put ℓ v?) ℓ = v? := by
  simp [put]

@[simp] theorem put_ne (S : ShrCtx) {ℓ ℓ' : LLBCSharp.Loan} (v? : Option (LLBC.Val × DataVal))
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

@[simp] theorem zero_here : (0 : NFrac).here = 0 := rfl
@[simp] theorem zero_step (δ : LLBC.ValStep) : (0 : NFrac).step δ = 0 := by ext p; rfl

@[simp] theorem constQp_here (q : Qp) : (constQp q).here = Qnn.ofQp q := rfl
@[simp] theorem constQp_step (q : Qp) (δ : LLBC.ValStep) : (constQp q).step δ = constQp q := by
  ext p; rfl

@[simp] theorem add_here (F₁ F₂ : NFrac) : (F₁ + F₂).here = F₁.here + F₂.here := rfl
@[simp] theorem add_step (F₁ F₂ : NFrac) (δ : LLBC.ValStep) :
    (F₁ + F₂).step δ = F₁.step δ + F₂.step δ := by ext p; rfl
@[simp] theorem add_atHole (F₁ F₂ : NFrac) (vh : LLBC.ValHole) :
    (F₁ + F₂).atHole vh = F₁.atHole vh + F₂.atHole vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [atHole, ih]

@[simp] theorem embedStep_here (δ : LLBC.ValStep) (G : NFrac) : (embedStep δ G).here = 0 := rfl
@[simp] theorem embedStep_step_self (δ : LLBC.ValStep) (G : NFrac) :
    (embedStep δ G).step δ = G := by ext p; simp [embedStep]
@[simp] theorem embedStep_step_ne {δ δ' : LLBC.ValStep} (hne : δ' ≠ δ) (G : NFrac) :
    (embedStep δ G).step δ' = 0 := by ext p; simp [embedStep, beq_iff_eq, hne]

@[simp] theorem add_zero (F : NFrac) : F + 0 = F := by ext p; simp
@[simp] theorem zero_add (F : NFrac) : 0 + F = F := by ext p; simp
theorem add_comm (F₁ F₂ : NFrac) : F₁ + F₂ = F₂ + F₁ := by
  ext p; exact congrArg Subtype.val (Qnn.add_comm (F₁.fn p) (F₂.fn p))
theorem add_assoc (F₁ F₂ F₃ : NFrac) : (F₁ + F₂) + F₃ = F₁ + (F₂ + F₃) := by
  ext p; exact congrArg Subtype.val (Qnn.add_assoc (F₁.fn p) (F₂.fn p) (F₃.fn p))
@[simp] theorem half_add_half (F : NFrac) : F.half + F.half = F := by ext p; simp
@[simp] theorem sub_zero (F : NFrac) : sub F 0 = F := by ext p; simp
@[simp] theorem zero_sub (F : NFrac) : sub 0 F = 0 := by ext p; simp
theorem add_sub_cancel {F R : NFrac} (h : R.le F) : R + sub F R = F := by
  ext p; exact congrArg Subtype.val (Qnn.add_sub_cancel (h p))

theorem le_refl (F : NFrac) : F.le F := fun _ => Rat.le_refl
theorem le_trans {F₁ F₂ F₃ : NFrac} (h₁ : F₁.le F₂) (h₂ : F₂.le F₃) : F₁.le F₃ :=
  fun p => Rat.le_trans (h₁ p) (h₂ p)
theorem le_add_left (F₁ F₂ : NFrac) : F₁.le (F₁ + F₂) := fun p => by
  have := (F₂.fn p).property; simp; grind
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

@[simp] theorem half_add_half (f : ShrFrac) : f.half + f.half = f :=
  Subtype.ext (NFrac.half_add_half _)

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
@[simp] theorem half_toShrFrac (F : PosFrac) : F.half.toShrFrac = F.toShrFrac.half := rfl
theorem add_comm (F₁ F₂ : PosFrac) : F₁ + F₂ = F₂ + F₁ := Subtype.ext (NFrac.add_comm _ _)
theorem add_assoc (F₁ F₂ F₃ : PosFrac) : (F₁ + F₂) + F₃ = F₁ + (F₂ + F₃) :=
  Subtype.ext (NFrac.add_assoc _ _ _)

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

theorem add_sub_cancel {f r : FracMap} (h : ∀ ℓ, optQpLe (r ℓ) (f ℓ)) :
    add r (sub f r) = f := by
  funext ℓ; exact optQpAdd_optQpSub_cancel (h ℓ)

end FracMap
/-- Whether `v : LLBCSharp.Val` contains no `.loanShr` wrapper anywhere. -/
def valHasNoLoanShr : LLBCSharp.Val → Bool
  | .loanShr _ _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.true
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [valContainsBorrowShrRes] at h

/-- Navigate inside a `DataVal` along an `LLBCSharp.ValHole`. -/
def dataValLookup? (hv : DataVal) : LLBCSharp.ValHole → Option DataVal
  | .here => some hv
  | .step vh .fst =>
    match dataValLookup? hv vh with
    | some (.pair a _) => some a
    | _ => none
  | .step vh .snd =>
    match dataValLookup? hv vh with
    | some (.pair _ b) => some b
    | _ => none
  | .step vh .left =>
    match dataValLookup? hv vh with
    | some (.inl a) => some a
    | _ => none
  | .step vh .right =>
    match dataValLookup? hv vh with
    | some (.inr b) => some b
    | _ => none
  | .step vh .borrowMut | .step vh .loanShr => dataValLookup? hv vh

/-- Update a `DataVal` at an `LLBCSharp.ValHole`. -/
def dataValUpdate? (hv : DataVal) : LLBCSharp.ValHole → DataVal → Option DataVal
  | .here, hw => some hw
  | .step vh .fst, hw =>
    match dataValLookup? hv vh with
    | some (.pair _ b) => dataValUpdate? hv vh (.pair hw b)
    | _ => none
  | .step vh .snd, hw =>
    match dataValLookup? hv vh with
    | some (.pair a _) => dataValUpdate? hv vh (.pair a hw)
    | _ => none
  | .step vh .left, hw =>
    match dataValLookup? hv vh with
    | some (.inl _) => dataValUpdate? hv vh (.inl hw)
    | _ => none
  | .step vh .right, hw =>
    match dataValLookup? hv vh with
    | some (.inr _) => dataValUpdate? hv vh (.inr hw)
    | _ => none
  | .step vh .borrowMut, hw | .step vh .loanShr, hw => dataValUpdate? hv vh hw

theorem dataValUpdate?_self (hv : DataVal) (vh : LLBCSharp.ValHole) {hu : DataVal}
    (hlook : dataValLookup? hv vh = some hu) :
    dataValUpdate? hv vh hu = some hv := by
  induction vh generalizing hu with
  | here => simp [dataValLookup?] at hlook; subst hlook; rfl
  | step vh δ ih =>
    cases δ <;> simp only [dataValLookup?] at hlook <;> simp only [dataValUpdate?]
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
  | .loanMut _ _ | .loanShr _ _ | .ptr _
  | .unsafeCell _ _ _ | .adt _ _ _ _ | .unsafeCellShr _ _ _ | .adtShr _ _ _ =>
    decide (0 < (F.here).val)
  | .pair v₀ v₁ => valActive (F.step .fst) v₀ || valActive (F.step .snd) v₁
  | .left v _ => decide (0 < (F.here).val) || valActive (F.step .left) v
  | .right v _ => decide (0 < (F.here).val) || valActive (F.step .right) v
  | .borrowMut _ v => decide (0 < (F.here).val) || valActive (F.step .borrowMut) v
  | .loc _ v => decide (0 < (F.here).val) || valActive (F.step .loc) v

/-- Path-indexed fractional read-only physical cell ownership of `v : LLBC.Val` at `a : PL.Addr`. -/
def shrValCellsN (γt : LLBC.ThreadId) (F : NFrac) (a : PL.Addr) : LLBC.Val → IProp GF
  | .lit l => pointsToCellQnn a F.here (.lit (PL.compileLit l))
  | .rawPtr bi off => pointsToCellQnn a F.here (.ptr ⟨bi, off⟩)
  | .bot τ => pointsToSizedSliceQnn a F.here τ.sizeof
  | .unsafeCellShr τ cid γ_sh =>
      if h : 0 < (F.here).val then
        LLBC.Iris.shrValCells γt ⟨(F.here).val, h⟩ a (.unsafeCellShr τ cid γ_sh)
      else iprop(emp)
  | .adtShr s mv aux =>
      if h : 0 < (F.here).val then
        LLBC.Iris.shrValCells γt ⟨(F.here).val, h⟩ a (.adtShr s mv aux)
      else iprop(emp)
  | .pair v₀ v₁ =>
      iprop(shrValCellsN γt (F.step .fst) a v₀ ∗
        shrValCellsN γt (F.step .snd) (a.shift v₀.sizeof) v₁)
  | .left v τ₁ =>
      iprop(pointsToCellQnn a F.here .false ∗
        shrValCellsN γt (F.step .left) (a.shift 1) v ∗
        pointsToSizedSliceQnn (a.shift (1 + v.sizeof)) F.here (τ₁.sizeof - v.sizeof))
  | .right v τ₀ =>
      iprop(pointsToCellQnn a F.here .true ∗
        shrValCellsN γt (F.step .right) (a.shift 1) v ∗
        pointsToSizedSliceQnn (a.shift (1 + v.sizeof)) F.here (τ₀.sizeof - v.sizeof))
  | .loanMut ℓ _ => if 0 < (F.here).val then iprop(ℓ ↦addr a) else iprop(emp)
  | .loanShr ℓ _ => if 0 < (F.here).val then iprop(ℓ ↦addr a) else iprop(emp)
  | .borrowMut ℓ v =>
      if valActive F (.borrowMut ℓ v) then
        iprop(∃ a', (ℓ ↦addr a') ∗ pointsToCellQnn a F.here (.ptr a') ∗
          shrValCellsN γt (F.step .borrowMut) a' v)
      else iprop(emp)
  | .borrowShr ℓ =>
      if h : 0 < (F.here).val then iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own ⟨(F.here).val, h⟩} .ptr a'))
      else iprop(emp)
  | .borrowRes ℓ =>
      if h : 0 < (F.here).val then iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own ⟨(F.here).val, h⟩} .ptr a'))
      else iprop(emp)
  | .loc ℓ v =>
      if valActive F (.loc ℓ v) then iprop(False) else iprop(emp)
  | .unsafeCell _ _ _ | .adt _ _ _ _ | .ptr _ =>
      if 0 < (F.here).val then iprop(False) else iprop(emp)

/-- Detached path-indexed shared-loan token `shrLoanTokFrac γt ℓ f v`. -/
def shrLoanTokFrac (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (f : ShrFrac) (v : LLBC.Val) : IProp GF :=
  iprop(∃ a, (ℓ ↦addr a) ∗ shrValCellsN γt f.val a v)

instance instTimelessPointsToCellQnn (a : PL.Addr) (q : Qnn) (c : PL.Cell) :
    BI.Timeless (PROP := IProp GF) (pointsToCellQnn a q c) := by
  unfold pointsToCellQnn; split <;> infer_instance

instance instTimelessPointsToSizedSliceQnn (a : PL.Addr) (q : Qnn) (k : Nat) :
    BI.Timeless (PROP := IProp GF) (pointsToSizedSliceQnn a q k) := by
  unfold pointsToSizedSliceQnn; split <;> infer_instance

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
  | lit _ | rawPtr _ _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | ptr _
  | unsafeCell _ _ _ | adt _ _ _ _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    simp [valActive]
  | pair v₀ v₁ ih₀ ih₁ => simp [valActive, ih₀, ih₁]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih => simp [valActive, ih]

theorem shrValCellsN_of_valActive_false {γt : LLBC.ThreadId} {F : NFrac} {a : PL.Addr}
    {v : LLBC.Val} (h : valActive F v = Bool.false) :
    shrValCellsN (GF := GF) γt F a v ⊣⊢ iprop(emp) := by
  induction v generalizing F a with
  | lit _ | rawPtr _ _ | bot _ =>
    simp only [valActive, decide_eq_false_iff_not] at h
    have h0 : F.here = 0 := Qnn.eq_zero_of_not_pos h
    simp [shrValCellsN, h0]
  | loanMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ptr _
  | unsafeCell _ _ _ | adt _ _ _ _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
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

theorem shrValCellsN_zero (γt : LLBC.ThreadId) (a : PL.Addr) (v : LLBC.Val) :
    shrValCellsN (GF := GF) γt 0 a v ⊣⊢ iprop(emp) :=
  shrValCellsN_of_valActive_false (valActive_zero v)

theorem valActive_add (F₁ F₂ : NFrac) (v : LLBC.Val) :
    valActive (F₁ + F₂) v = (valActive F₁ v || valActive F₂ v) := by
  induction v generalizing F₁ F₂ with
  | lit _ | rawPtr _ _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | ptr _
  | unsafeCell _ _ _ | adt _ _ _ _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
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

theorem shrValCellsN_add (γt : LLBC.ThreadId) (F₁ F₂ : NFrac) (a : PL.Addr) (v : LLBC.Val) :
    shrValCellsN (GF := GF) γt (F₁ + F₂) a v ⊣⊢
      shrValCellsN γt F₁ a v ∗ shrValCellsN γt F₂ a v := by
  induction v generalizing F₁ F₂ a with
  | lit _ | rawPtr _ _ =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]; exact pointsToCellQnn_add _ _ _ _
  | bot τ =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]; exact pointsToSizedSliceQnn_add _ _ _ _
  | unsafeCellShr τ cid γ_sh | adtShr s mv aux =>
    dsimp only [shrValCellsN]; rw [NFrac.add_here]
    have hp1 := F₁.here.property; have hp2 := F₂.here.property
    by_cases h₁ : 0 < F₁.here.val <;> by_cases h₂ : 0 < F₂.here.val
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hsum, ↓reduceDIte]
      have hqp : (⟨(F₁.here + F₂.here).val, hsum⟩ : Qp) = ⟨F₁.here.val, h₁⟩ + ⟨F₂.here.val, h₂⟩ :=
        Subtype.ext rfl
      rw [hqp]
      exact Fractional.fractional (PROP := IProp GF)
        (Φ := fun q => LLBC.Iris.shrValCells γt q a _) ⟨F₁.here.val, h₁⟩ ⟨F₂.here.val, h₂⟩
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      have hq2 : F₂.here = 0 := Qnn.eq_zero_of_not_pos h₂
      have hqeq : (⟨(F₁.here + F₂.here).val, hsum⟩ : Qp) = ⟨F₁.here.val, h₁⟩ :=
        Subtype.ext (by simp [hq2])
      simp only [h₁, h₂, hsum, ↓reduceDIte, hqeq]
      exact BI.sep_emp.symm
    · have hsum : 0 < (F₁.here + F₂.here).val := by simp; grind
      have hq1 : F₁.here = 0 := Qnn.eq_zero_of_not_pos h₁
      have hqeq : (⟨(F₁.here + F₂.here).val, hsum⟩ : Qp) = ⟨F₂.here.val, h₂⟩ :=
        Subtype.ext (by simp [hq1])
      simp only [h₁, h₂, hsum, ↓reduceDIte, hqeq]
      exact BI.emp_sep.symm
    · have hnsum : ¬ 0 < (F₁.here + F₂.here).val := by simp; grind
      simp only [h₁, h₂, hnsum, ↓reduceDIte]
      exact BI.emp_sep.symm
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
  | unsafeCell _ _ _ | adt _ _ _ _ | ptr _ =>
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

theorem shrLoanTokFrac_split {γt : LLBC.ThreadId} {ℓ : LLBC.Loan} {f₁ f₂ : ShrFrac}
    {v : LLBC.Val} :
    shrLoanTokFrac (GF := GF) γt ℓ (f₁ + f₂) v ⊣⊢
      shrLoanTokFrac γt ℓ f₁ v ∗ shrLoanTokFrac γt ℓ f₂ v := by
  unfold shrLoanTokFrac; rw [ShrFrac.add_val]
  refine ⟨?_, ?_⟩
  · iintro ⟨%a, #Htok, Hv⟩
    icases (shrValCellsN_add γt f₁.val f₂.val a v).mp $$ Hv with ⟨H₁, H₂⟩
    isplitl [H₁] <;> (iexists a; iframe Htok; iframe)
  · iintro ⟨⟨%a₁, #Htok₁, H₁⟩, ⟨%a₂, #Htok₂, H₂⟩⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
    subst heq
    iexists a₁; iframe Htok₁
    iapply (shrValCellsN_add γt f₁.val f₂.val a₁ v).mpr; iframe H₁ H₂

theorem shrLoanTokFrac_half {γt : LLBC.ThreadId} {ℓ : LLBC.Loan} {f : ShrFrac} {v : LLBC.Val} :
    shrLoanTokFrac (GF := GF) γt ℓ f v ⊣⊢
      shrLoanTokFrac γt ℓ f.half v ∗ shrLoanTokFrac γt ℓ f.half v := by
  have h := shrLoanTokFrac_split (GF := GF) (γt := γt) (ℓ := ℓ) (f₁ := f.half) (f₂ := f.half) (v := v)
  rwa [ShrFrac.half_add_half] at h

theorem shrLoanTokFrac_addr_equiv {γt : LLBC.ThreadId} {ℓ : LLBC.Loan} {f : ShrFrac}
    {a : PL.Addr} {v : LLBC.Val} :
    (ℓ ↦addr a) ∗ shrLoanTokFrac (GF := GF) γt ℓ f v ⊣⊢
      (ℓ ↦addr a) ∗ shrValCellsN γt f.val a v := by
  unfold shrLoanTokFrac
  refine ⟨?_, ?_⟩
  · iintro ⟨#Htok, %a', #Htok', Hv⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok Htok' with %heq
    subst heq; iframe Htok Hv
  · iintro ⟨#Htok, Hv⟩
    isplit; · iexact Htok
    iexists a; iframe Htok Hv

theorem shrValCellsN_constQp (γt : LLBC.ThreadId) (q : Qp) (a : PL.Addr) (v : LLBC.Val) :
    shrValCellsN (GF := GF) γt (NFrac.constQp q) a v ⊣⊢ LLBC.Iris.shrValCells γt q a v := by
  induction v generalizing a with
  | lit _ | rawPtr _ _ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    rw [NFrac.constQp_here, pointsToCellQnn_ofQp]; exact .rfl
  | bot τ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    rw [NFrac.constQp_here, pointsToSizedSliceQnn_ofQp]; exact .rfl
  | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    dsimp only [shrValCellsN]
    simp [NFrac.constQp_here, q.property]
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    simp only [NFrac.constQp_step]
    exact BI.sep_congr (ih₀ a) (ih₁ (a.shift v₀.sizeof))
  | left v τ₁ ih | right v τ₀ ih =>
    dsimp only [shrValCellsN, LLBC.Iris.shrValCells]
    simp only [NFrac.constQp_here, NFrac.constQp_step,
      pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp]
    exact BI.sep_congr .rfl (BI.sep_congr (ih (a.shift 1)) .rfl)
  | loanMut ℓ _ | loanShr ℓ _ | unsafeCell _ _ _ | adt _ _ _ _ | ptr _ =>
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

theorem shrLoanTokFrac_const_equiv (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (q : Qp) (v : LLBC.Val) :
    shrLoanTokFrac (GF := GF) γt ℓ (ShrFrac.const q) v ⊣⊢ (ℓ ↦shr[γt]{q} v) := by
  unfold shrLoanTokFrac LLBC.Iris.shrLoanTok; rw [ShrFrac.const_val]
  refine ⟨?_, ?_⟩
  · iintro ⟨%a, #Htok, Hv⟩; iexists a; iframe Htok; iapply (shrValCellsN_constQp γt q a v).mp $$ Hv
  · iintro ⟨%a, #Htok, Hv⟩; iexists a; iframe Htok; iapply (shrValCellsN_constQp γt q a v).mpr $$ Hv

theorem shrLoanTokFrac_extract_uniform (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (F : PosFrac)
    (v : LLBC.Val) :
    shrLoanTokFrac (GF := GF) γt ℓ F.toShrFrac v ⊢
      ∃ q : Qp, (ℓ ↦shr[γt]{q} v) ∗ ((ℓ ↦shr[γt]{q} v) -∗ shrLoanTokFrac γt ℓ F.toShrFrac v) := by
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
  icases shrLoanTokFrac_const_equiv γt ℓ q v |>.mp $$ Hq with Hq'
  iexists q
  iframe Hq'
  iintro Hq''
  iapply shrLoanTokFrac_split.mpr
  iframe Hrem
  iapply (shrLoanTokFrac_const_equiv γt ℓ q v).mpr; iexact Hq''

private theorem shrValCellsN_lookup_self_acc_active {γt : LLBC.ThreadId} {F : NFrac} {a_root : PL.Addr}
    {v_root u : LLBC.Val} (vh : LLBC.ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl)
    (hact : valActive (F.atHole vh) u = Bool.true) :
    shrValCellsN (GF := GF) γt F a_root v_root ⊢
      ∃ a_sub, LLBC.Iris.HasShrHoleAddr a_root v_root vh a_sub ∗
        shrValCellsN γt (F.atHole vh) a_sub u ∗
        (shrValCellsN γt (F.atHole vh) a_sub u -∗ shrValCellsN γt F a_root v_root) := by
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

theorem shrValCellsN_lookup_self_acc_at {γt : LLBC.ThreadId} {F : NFrac} {a_root a_sub : PL.Addr}
    {v_root u : LLBC.Val} (vh : LLBC.ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBC.Iris.HasShrHoleAddr a_root v_root vh a_sub -∗
      shrValCellsN γt F a_root v_root -∗
      shrValCellsN γt (F.atHole vh) a_sub u ∗
        (shrValCellsN γt (F.atHole vh) a_sub u -∗ shrValCellsN γt F a_root v_root) := by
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

theorem shrValCellsN_embedStep_fst (γt : LLBC.ThreadId) (G : NFrac) (a : PL.Addr)
    (v₀ v₁ : LLBC.Val) :
    shrValCellsN (GF := GF) γt (NFrac.embedStep .fst G) a (.pair v₀ v₁) ⊣⊢
      shrValCellsN γt G a v₀ := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_step_self, NFrac.embedStep_step_ne (by decide)]
  exact (BI.sep_congr .rfl (shrValCellsN_zero _ _ _)).trans BI.sep_emp

theorem shrValCellsN_embedStep_snd (γt : LLBC.ThreadId) (G : NFrac) (a : PL.Addr)
    (v₀ v₁ : LLBC.Val) :
    shrValCellsN (GF := GF) γt (NFrac.embedStep .snd G) a (.pair v₀ v₁) ⊣⊢
      shrValCellsN γt G (a.shift v₀.sizeof) v₁ := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_step_ne (by decide), NFrac.embedStep_step_self]
  exact (BI.sep_congr (shrValCellsN_zero _ _ _) .rfl).trans BI.emp_sep

theorem shrValCellsN_embedStep_left (γt : LLBC.ThreadId) (G : NFrac) (a : PL.Addr)
    (v : LLBC.Val) (τ₁ : LLBC.Ty) :
    shrValCellsN (GF := GF) γt (NFrac.embedStep .left G) a (.left v τ₁) ⊣⊢
      shrValCellsN γt G (a.shift 1) v := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_here, NFrac.embedStep_step_self]
  simp only [pointsToCellQnn_zero, pointsToSizedSliceQnn_zero]
  exact BI.emp_sep.trans BI.sep_emp

theorem shrValCellsN_embedStep_right (γt : LLBC.ThreadId) (G : NFrac) (a : PL.Addr)
    (v : LLBC.Val) (τ₀ : LLBC.Ty) :
    shrValCellsN (GF := GF) γt (NFrac.embedStep .right G) a (.right v τ₀) ⊣⊢
      shrValCellsN γt G (a.shift 1) v := by
  dsimp only [shrValCellsN]
  rw [NFrac.embedStep_here, NFrac.embedStep_step_self]
  simp only [pointsToCellQnn_zero, pointsToSizedSliceQnn_zero]
  exact BI.emp_sep.trans BI.sep_emp

@[simp] theorem valActive_of_posFrac (F : PosFrac) (v : LLBC.Val) :
    valActive F.val v = Bool.true := by
  induction v generalizing F with
  | lit _ | rawPtr _ _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | ptr _
  | unsafeCell _ _ _ | adt _ _ _ _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    simp [valActive]; exact F.property []
  | pair v₀ v₁ ih₀ _ =>
    simp [valActive]; exact Or.inl (ih₀ (F.step .fst))
  | left v _ _ | right v _ _ | borrowMut _ v _ | loc _ v _ =>
    simp [valActive]; exact Or.inl (F.property [])

end ShrValCellsN

section ShrTokBag

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Optional fractional shared-borrow token for a single loan `ℓ`. -/
def optShrTok (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (ℓ : LLBCSharp.Loan) : Option ShrFrac → IProp GF
  | none => iprop(emp)
  | some q => iprop(∃ a_pl u_pl hv_s, ⌜S ℓ = some (u_pl, hv_s)⌝ ∗
      shrLoanTokFrac γt (L ℓ) q u_pl ∗ (L ℓ ↦addr a_pl))

theorem optShrTok_cells_equiv (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (S : ShrCtx) (ℓ : LLBCSharp.Loan)
    (a_pl : PL.Addr) (u_pl : LLBC.Val) (hv_s : DataVal) (oq : Option ShrFrac) :
    (L ℓ ↦addr a_pl) -∗
    ⌜S ℓ = some (u_pl, hv_s)⌝ -∗
    (optShrTok (GF := GF) γt L S ℓ oq ∗-∗ shrValCellsN γt (optToNFrac oq) a_pl u_pl) := by
  cases oq with
  | none =>
    dsimp only [optShrTok, optToNFrac]
    iintro _ _
    have hz := shrValCellsN_zero (GF := GF) γt a_pl u_pl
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

theorem optShrTok_split (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (ℓ : LLBCSharp.Loan) (oq₁ oq₂ : Option ShrFrac) :
    optShrTok (GF := GF) γt L S ℓ (optQpAdd oq₁ oq₂) ⊣⊢
      optShrTok γt L S ℓ oq₁ ∗ optShrTok γt L S ℓ oq₂ := by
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
        icases (shrLoanTokFrac_split (GF := GF) (γt := γt) (ℓ := L ℓ) (f₁ := q₁) (f₂ := q₂) (v := u_pl)).mp $$ Hshr
          with ⟨H₁, H₂⟩
        isplitl [H₁]
        · iexists a_pl, u_pl, hv_s; iframe H₁ Haddr; ipureintro; exact hS
        · iexists a_pl, u_pl, hv_s; iframe H₂ Haddr; ipureintro; exact hS
      · iintro ⟨⟨%a₁, %u₁, %hv₁, %hS₁, H₁, #Haddr₁⟩, ⟨%a₂, %u₂, %hv₂, %hS₂, H₂, #Haddr₂⟩⟩
        rw [hS₁] at hS₂; cases hS₂
        icases (shrLoanTokFrac_split (GF := GF) (γt := γt) (ℓ := L ℓ) (f₁ := q₁) (f₂ := q₂) (v := u₁)).mpr $$ [H₁ H₂]
          with Hsum
        · iframe H₁ H₂
        iexists a₁, u₁, hv₁; iframe Hsum Haddr₁; ipureintro; exact hS₁

/-- Separating conjunction of `optShrTok` across a duplicate-free loan list `ls`. -/
def shrTokBag (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap) :
    List LLBCSharp.Loan → IProp GF
  | [] => iprop(emp)
  | ℓ :: ls => iprop(optShrTok γt L S ℓ (f ℓ) ∗ shrTokBag γt L S f ls)

theorem shrTokBag_empty (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (ls : List LLBCSharp.Loan) :
    ⊢@{IProp GF} shrTokBag γt L S FracMap.empty ls := by
  induction ls with
  | nil => dsimp only [shrTokBag]; ipureintro; trivial
  | cons ℓ ls ih =>
    dsimp only [shrTokBag, optShrTok, FracMap.empty]
    isplitl; · ipureintro; trivial
    · exact ih

theorem shrTokBag_eq_emp_of_none (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (S : ShrCtx) (f : FracMap)
    {ls : List LLBCSharp.Loan} (hnone : ∀ ℓ ∈ ls, f ℓ = none) :
    shrTokBag (GF := GF) γt L S f ls ⊣⊢ iprop(emp) := by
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

theorem shrTokBag_add (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (f g : FracMap) (ls : List LLBCSharp.Loan) :
    shrTokBag (GF := GF) γt L S (FracMap.add f g) ls ⊣⊢
      shrTokBag γt L S f ls ∗ shrTokBag γt L S g ls := by
  induction ls with
  | nil =>
    dsimp only [shrTokBag]
    exact BI.emp_sep.symm
  | cons ℓ ls ih =>
    dsimp only [shrTokBag, FracMap.add_apply]
    refine ⟨?_, ?_⟩
    · iintro ⟨Hhd, Htl⟩
      icases (optShrTok_split γt L S ℓ (f ℓ) (g ℓ)).mp $$ Hhd with ⟨Hhd₁, Hhd₂⟩
      icases ih.mp $$ Htl with ⟨Htl₁, Htl₂⟩
      isplitl [Hhd₁ Htl₁]
      · iframe Hhd₁ Htl₁
      · iframe Hhd₂ Htl₂
    · iintro ⟨⟨Hhd₁, Htl₁⟩, ⟨Hhd₂, Htl₂⟩⟩
      isplitl [Hhd₁ Hhd₂]
      · iapply (optShrTok_split γt L S ℓ (f ℓ) (g ℓ)).mpr
        iframe Hhd₁ Hhd₂
      · iapply ih.mpr
        iframe Htl₁ Htl₂

theorem shrTokBag_single {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {q : ShrFrac} {ls : List LLBCSharp.Loan}
    (hmem : ℓ ∈ ls) (hnodup : ls.Nodup) :
    shrTokBag (GF := GF) γt L S (FracMap.single ℓ q) ls ⊣⊢ optShrTok γt L S ℓ (some q) := by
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
      have hbag := shrTokBag_eq_emp_of_none (GF := GF) γt L S _ htl_none
      refine ⟨?_, ?_⟩
      · iintro ⟨H₁, H₂⟩; icases hbag.mp $$ H₂ with _; iexact H₁
      · iintro H₁; iframe H₁; iapply hbag.mpr; ipureintro; trivial
    · dsimp only [shrTokBag]
      have hne : hd ≠ ℓ := fun heq => hnodup.1 (heq ▸ htl)
      simp only [FracMap.single_apply, beq_iff_eq, hne, ↓reduceIte]
      dsimp only [optShrTok]
      exact BI.emp_sep.trans (ih htl hnodup.2)

theorem shrTokBag_split_le (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    {f r : FracMap} (h : ∀ ℓ, optQpLe (r ℓ) (f ℓ)) (ls : List LLBCSharp.Loan) :
    shrTokBag (GF := GF) γt L S f ls ⊣⊢
      shrTokBag γt L S r ls ∗ shrTokBag γt L S (FracMap.sub f r) ls := by
  have heq : FracMap.add r (FracMap.sub f r) = f := FracMap.add_sub_cancel h
  simpa [heq] using shrTokBag_add (GF := GF) γt L S r (FracMap.sub f r) ls

end ShrTokBag

/-! ## Section 2b: Stage 1a Symbolic Representation & Keyed Projectors (`SymReal`, `ProjResShr`, `ProjResMut`) -/

section SymbolicProjectors

/-- Positional list of frozen concrete shared-borrow tokens `(ℓ_pl, q, u_pl)` aligned 1-to-1 with
    the shared-reference leaves of a symbolic `LLBC.Val`. -/
abbrev ShrList := List (LLBC.Loan × PosFrac × LLBC.Val)

/-- Positional splitter specialized to `ShrList` (`getVal x := x.2.2`). -/
abbrev splitShrFor := splitShrListFor (α := LLBC.Loan × PosFrac × LLBC.Val) (fun x => x.2.2)

/-- Concrete LLBC realization of a symbolic value `σ` (`owned` in normal/mut state, `shared` when
    the enclosing symbolic variable is currently shared under `.loanShr`). -/
inductive SymReal where
  | owned (lv : LLBC.Val) (shrOrig : ShrList)
  | shared (lv : LLBC.Val) (shrOrig : ShrList)

namespace SymReal

/-- Underlying concrete `LLBC.Val`. -/
def lv : SymReal → LLBC.Val
  | .owned lv _ | .shared lv _ => lv

/-- Positional shared-token metadata list. -/
def shrOrig : SymReal → ShrList
  | .owned _ shr | .shared _ shr => shr

/-- Whether this symbolic realization is currently in owned mode. -/
def isOwned : SymReal → Bool
  | .owned _ _ => Bool.true
  | .shared _ _ => Bool.false

@[simp] theorem lv_owned (v : LLBC.Val) (shr : ShrList) : (SymReal.owned v shr).lv = v := rfl
@[simp] theorem lv_shared (v : LLBC.Val) (shr : ShrList) : (SymReal.shared v shr).lv = v := rfl
@[simp] theorem shrOrig_owned (v : LLBC.Val) (shr : ShrList) : (SymReal.owned v shr).shrOrig = shr := rfl
@[simp] theorem shrOrig_shared (v : LLBC.Val) (shr : ShrList) : (SymReal.shared v shr).shrOrig = shr := rfl

end SymReal

/-- Symbolic realization map `S_sym : SymId → Option SymReal`. -/
abbrev SymCtx := LLBCSharp.SymId → Option SymReal

namespace SymCtx

/-- Empty symbolic realization context. -/
def empty : SymCtx := fun _ => none

/-- Pointwise update `S_sym[σ ↦ r]`. -/
def put (S_sym : SymCtx) (σ : LLBCSharp.SymId) (r : SymReal) : SymCtx :=
  fun σ' => if σ' == σ then some r else S_sym σ'

@[simp] theorem empty_apply (σ : LLBCSharp.SymId) : SymCtx.empty σ = none := rfl

@[simp] theorem put_self (S_sym : SymCtx) (σ : LLBCSharp.SymId) (r : SymReal) :
    (S_sym.put σ r) σ = some r := by simp [put]

@[simp] theorem put_ne (S_sym : SymCtx) {σ σ' : LLBCSharp.SymId} (hne : σ' ≠ σ) (r : SymReal) :
    (S_sym.put σ r) σ' = S_sym σ' := by simp [put, hne]

end SymCtx

/-- List of `.symB` identifiers occurring in `v : LLBCSharp.Val`, in left-to-right order. -/
def valAllSymBs : LLBCSharp.Val → List LLBCSharp.SymId
  | .symB σ _ => [σ]
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllSymBs v
  | .pair v₀ v₁ => valAllSymBs v₀ ++ valAllSymBs v₁

/-- Whether `.symB σ _` occurs anywhere in `v : LLBCSharp.Val`. -/
def valContainsSymB (σ : LLBCSharp.SymId) : LLBCSharp.Val → Bool
  | .symB σ' _ => σ == σ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valContainsSymB σ v
  | .pair v₀ v₁ => valContainsSymB σ v₀ || valContainsSymB σ v₁

/-- Whether `.symB σ _` occurs in an owned position (outside any `.loanShr`) in `v`. -/
def valContainsOwnedSymB (σ : LLBCSharp.SymId) : LLBCSharp.Val → Bool
  | .symB σ' _ => σ == σ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .ignored _ | .loanShr _ _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v => valContainsOwnedSymB σ v
  | .pair v₀ v₁ => valContainsOwnedSymB σ v₀ || valContainsOwnedSymB σ v₁

theorem valContainsOwnedSymB_imp {v : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    (h : valContainsOwnedSymB σ v = Bool.true) : valContainsSymB σ v = Bool.true := by
  induction v with
  | symB _ _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ | loanShr _ _ => cases h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsOwnedSymB, Bool.or_eq_true] at h
    simp only [valContainsSymB, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

theorem valContainsOwnedSymB_false_of_symB_false {v : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    (h : valContainsSymB σ v = Bool.false) : valContainsOwnedSymB σ v = Bool.false := by
  cases ho : valContainsOwnedSymB σ v
  · rfl
  · have := valContainsOwnedSymB_imp ho; rw [h] at this; cases this

theorem mem_valAllSymBs_iff {v : LLBCSharp.Val} {σ : LLBCSharp.SymId} :
    σ ∈ valAllSymBs v ↔ valContainsSymB σ v = Bool.true := by
  induction v with
  | symB σ' _ => simp only [valAllSymBs, valContainsSymB, List.mem_singleton, beq_iff_eq]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => simp [valAllSymBs, valContainsSymB]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [valAllSymBs, valContainsSymB] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [valAllSymBs, valContainsSymB, ih₀, ih₁]

theorem valContainsSym_of_valContainsSymB {v : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB σ' _ => simpa [valContainsSymB, LLBCSharp.Val.containsSym] using h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => simp [valContainsSymB] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymB, Bool.or_eq_true] at h
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Whether every `.symB` node in `v` carries a distinct identifier. -/
def valSymBLinear (v : LLBCSharp.Val) : Bool :=
  (valAllSymBs v).Nodup

theorem valSymBLinear_pair {v₀ v₁ : LLBCSharp.Val}
    (h : valSymBLinear (.pair v₀ v₁) = Bool.true) :
    valSymBLinear v₀ = Bool.true ∧ valSymBLinear v₁ = Bool.true ∧
      ∀ σ, valContainsSymB σ v₀ = Bool.true → valContainsSymB σ v₁ = Bool.false := by
  simp only [valSymBLinear, valAllSymBs, decide_eq_true_eq, List.nodup_append] at h
  refine ⟨by simp [valSymBLinear, h.1], by simp [valSymBLinear, h.2.1], fun σ hσ₀ => ?_⟩
  cases hσ₁ : valContainsSymB σ v₁
  · rfl
  · exact False.elim (h.2.2 σ (mem_valAllSymBs_iff.mpr hσ₀) σ (mem_valAllSymBs_iff.mpr hσ₁) rfl)

/-- Owned concrete `LLBC.Val` matching a symbolic type `τ` and data value `hv`
    (allowing `.borrowShr`, `.borrowMut`, and `.adt` up to `AdtSpec.EqUpToRegions`). -/
inductive SymTyMatchesOwn : LLBCSharp.Ty → LLBC.Val → DataVal → Prop where
  | bool (b : Bool) : SymTyMatchesOwn .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : SymTyMatchesOwn .int (.lit (.int n)) (.lit (.int n))
  | unit : SymTyMatchesOwn .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : LLBCSharp.Ty) :
      SymTyMatchesOwn (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell {τ : LLBCSharp.Ty} {τ_llbc : LLBC.Ty} {cid : LLBC.CellId} {vs : PL.PLVal}
      (hsz : τ_llbc.sizeof = τ.sizeof) (hlen : vs.length = τ.sizeof)
      (hnb : τ.hasBorrows = Bool.false → τ_llbc = toLLBCTy τ) :
      SymTyMatchesOwn (.unsafeCell τ) (.unsafeCell τ_llbc cid vs) (.cellId cid)
  | adt {s s_llbc : LLBC.AdtSpec} {mv ownAux : LLBC.ModelVal} {vs : PL.PLVal}
      (heq : LLBC.AdtSpec.EqUpToRegions s_llbc s)
      (hmv : LLBC.ModelValHasTy mv s_llbc.model)
      (hlen : vs.length = s_llbc.sizeof)
      (hnb : s.hasBorrows = Bool.false → s_llbc = s) :
      SymTyMatchesOwn (.adt s) (.adt s_llbc mv ownAux vs) (.adt s.name mv)
  | ref {ρ : LLBCSharp.RegionVar} {τ : LLBCSharp.Ty} {ℓ : LLBC.Loan} {hv : DataVal}
      (ht : DataValHasTy hv (eraseTyData τ)) :
      SymTyMatchesOwn (.ref ρ τ) (.borrowShr ℓ) hv
  | refMut {ρ : LLBCSharp.RegionVar} {τ : LLBCSharp.Ty} {ℓ : LLBC.Loan}
      {v_in : LLBC.Val} {hv : DataVal}
      (his : v_in.isLLBC = Bool.true)
      (houter : v_in.hasOuterLoan = Bool.false)
      (hnoshr : v_in.hasNoLoanShr = Bool.true)
      (hsz : v_in.sizeof = τ.sizeof)
      (ht : DataValHasTy hv (eraseTyData τ))
      (hplain : τ.hasBorrows = Bool.false → OwnPlainValTy τ v_in hv)
      (hbor : τ.hasBorrows = Bool.true → SymTyMatchesOwn τ v_in hv) :
      SymTyMatchesOwn (.refMut ρ τ) (.borrowMut ℓ v_in) hv
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal}
      (h₀ : SymTyMatchesOwn τ₀ v₀ hv₀) (h₁ : SymTyMatchesOwn τ₁ v₁ hv₁) :
      SymTyMatchesOwn (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv : DataVal}
      (h : SymTyMatchesOwn τ₀ v hv) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof) :
      SymTyMatchesOwn (.sum τ₀ τ₁) (.left v τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv : DataVal}
      (h : SymTyMatchesOwn τ₁ v hv) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof) :
      SymTyMatchesOwn (.sum τ₀ τ₁) (.right v τ₀_llbc) (.inr hv)

/-- Shared concrete `LLBC.Val` matching a symbolic type `τ` and data value `hv`
    (with `.unsafeCellShr` and `.adtShr`). -/
inductive SymTyMatchesShr : LLBCSharp.Ty → LLBC.Val → DataVal → Prop where
  | bool (b : Bool) : SymTyMatchesShr .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : SymTyMatchesShr .int (.lit (.int n)) (.lit (.int n))
  | unit : SymTyMatchesShr .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : LLBCSharp.Ty) :
      SymTyMatchesShr (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell {τ : LLBCSharp.Ty} {τ_llbc : LLBC.Ty} {cid : LLBC.CellId} {γ_sh : Nat}
      (hsz : τ_llbc.sizeof = τ.sizeof)
      (hnb : τ.hasBorrows = Bool.false → τ_llbc = toLLBCTy τ) :
      SymTyMatchesShr (.unsafeCell τ) (.unsafeCellShr τ_llbc cid γ_sh) (.cellId cid)
  | adt {s s_llbc : LLBC.AdtSpec} {mv shrAux : LLBC.ModelVal}
      (heq : LLBC.AdtSpec.EqUpToRegions s_llbc s)
      (hmv : LLBC.ModelValHasTy mv s_llbc.model)
      (hnb : s.hasBorrows = Bool.false → s_llbc = s) :
      SymTyMatchesShr (.adt s) (.adtShr s_llbc mv shrAux) (.adt s.name mv)
  | ref {ρ : LLBCSharp.RegionVar} {τ : LLBCSharp.Ty} {ℓ : LLBC.Loan} {hv : DataVal}
      (ht : DataValHasTy hv (eraseTyData τ)) :
      SymTyMatchesShr (.ref ρ τ) (.borrowShr ℓ) hv
  | refMut {ρ : LLBCSharp.RegionVar} {τ : LLBCSharp.Ty} {ℓ : LLBC.Loan}
      {u_in : LLBC.Val} {hv : DataVal}
      (his : u_in.isLLBC = Bool.true)
      (houter : u_in.hasOuterLoan = Bool.false)
      (hnoshr : u_in.hasNoLoanShr = Bool.true)
      (hsz : u_in.sizeof = τ.sizeof)
      (ht : DataValHasTy hv (eraseTyData τ))
      (hplain : τ.hasBorrows = Bool.false → ShrPlainValTy τ u_in hv)
      (hbor : τ.hasBorrows = Bool.true → SymTyMatchesShr τ u_in hv) :
      SymTyMatchesShr (.refMut ρ τ) (.borrowMut ℓ u_in) hv
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {u₀ u₁ : LLBC.Val} {hv₀ hv₁ : DataVal}
      (h₀ : SymTyMatchesShr τ₀ u₀ hv₀) (h₁ : SymTyMatchesShr τ₁ u₁ hv₁) :
      SymTyMatchesShr (.pair τ₀ τ₁) (.pair u₀ u₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : LLBCSharp.Ty} {u : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv : DataVal}
      (h : SymTyMatchesShr τ₀ u hv) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof) :
      SymTyMatchesShr (.sum τ₀ τ₁) (.left u τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {u : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv : DataVal}
      (h : SymTyMatchesShr τ₁ u hv) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof) :
      SymTyMatchesShr (.sum τ₀ τ₁) (.right u τ₀_llbc) (.inr hv)

private theorem adtSpec_eqUpToRegions_fields {s₁ s₂ : LLBC.AdtSpec}
    (h : LLBC.AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.name = s₂.name ∧ s₁.sizeof = s₂.sizeof ∧ s₁.model = s₂.model ∧
      s₁.flags = s₂.flags ∧ s₁.regionBackModels = s₂.regionBackModels ∧
      s₁.regionArgs.length = s₂.regionArgs.length := by
  cases h with
  | mk hlen _ => simp [LLBC.AdtSpec.name, LLBC.AdtSpec.sizeof, LLBC.AdtSpec.model,
      LLBC.AdtSpec.flags, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.regionArgs, hlen]

private theorem eqUpToRegions_sizeof_eq {τ₁ τ₂ : LLBCSharp.Ty}
    (h : LLBCSharp.EqUpToRegions τ₁ τ₂) : τ₁.sizeof = τ₂.sizeof := by
  induction h with
  | bool | int | unit | rawPtr _ | ref _ _ _ | refMut _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | unsafeCell _ ih => simp [LLBCSharp.Ty.sizeof, ih]
  | adt h => exact (adtSpec_eqUpToRegions_fields h).2.1

private theorem eqUpToRegions_eraseTyData {τ₁ τ₂ : LLBCSharp.Ty}
    (h : LLBCSharp.EqUpToRegions τ₁ τ₂) : eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | ref _ _ _ ih | refMut _ _ _ ih | unsafeCell _ ih => simp [eraseTyData, ih]
  | rawPtr _ _ => rfl
  | adt h =>
    have hf := adtSpec_eqUpToRegions_fields h
    simp [eraseTyData, hf.1, hf.2.2.1]

namespace SymTyMatchesOwn

theorem of_ownPlainValTy {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy τ v hv) : SymTyMatchesOwn τ v hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell hlen => exact .unsafeCell (sizeof_toLLBCTy _) hlen (fun _ => rfl)
  | adt hmv hlen => exact .adt (LLBC.AdtSpec.EqUpToRegions.refl _) hmv hlen (fun _ => rfl)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ hsz ih => exact .left ih hsz
  | right _ hsz ih => exact .right ih hsz

theorem to_ownPlainValTy {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) (hnb : τ.hasBorrows = Bool.false) :
    OwnPlainValTy τ v hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell hsz hlen fnb =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    rw [fnb hnb]
    exact .unsafeCell hlen
  | adt heq hmv hlen fnb =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    have hs := fnb hnb; subst hs
    exact .adt hmv hlen
  | ref _ | refMut _ _ _ _ _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | left _ hsz ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .left (ih hnb.1) hsz
  | right _ hsz ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .right (ih hnb.2) hsz

theorem sizeof_eq {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : v.sizeof = τ.sizeof := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | ref _ | refMut _ _ _ _ _ _ _ => rfl
  | unsafeCell hsz _ _ => simpa [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof] using hsz
  | adt heq _ _ _ =>
    have hf := adtSpec_eqUpToRegions_fields heq
    simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, hf.2.1]
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | left _ hsz₁ ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz₁]
  | right _ hsz₀ ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz₀]

theorem isLLBC {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : v.isLLBC = Bool.true := by
  induction h <;> simp [LLBC.Val.isLLBC, *]

theorem hasOuterLoan_false {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : v.hasOuterLoan = Bool.false := by
  induction h <;> simp [LLBC.Val.hasOuterLoan, *]

theorem hasNoLoanShr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : v.hasNoLoanShr = Bool.true := by
  induction h <;> simp [LLBC.Val.hasNoLoanShr, *]

theorem stripShrLoans {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : v.stripShrLoans = v :=
  LLBC.Val.stripShrLoans_eq_self h.hasNoLoanShr

theorem valHasType {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : DataValHasTy hv (eraseTyData τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ _ _ => exact .cellId _
  | adt heq hmv _ _ =>
    have hf := adtSpec_eqUpToRegions_fields heq
    exact .adt rfl (hf.2.2.1 ▸ hmv)
  | ref ht => exact ht
  | refMut _ _ _ _ ht _ _ => exact ht
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

end SymTyMatchesOwn

namespace SymTyMatchesShr

theorem of_shrPlainValTy {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : SymTyMatchesShr τ v hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell τ cid γ_sh => exact .unsafeCell (sizeof_toLLBCTy τ) (fun _ => rfl)
  | adt hmv => exact .adt (LLBC.AdtSpec.EqUpToRegions.refl _) hmv (fun _ => rfl)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ hsz ih => exact .left ih hsz
  | right _ hsz ih => exact .right ih hsz

theorem to_shrPlainValTy {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) (hnb : τ.hasBorrows = Bool.false) :
    ShrPlainValTy τ v hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell hsz fnb =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    rw [fnb hnb]
    exact .unsafeCell _ _ _
  | adt heq hmv fnb =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    have hs := fnb hnb; subst hs
    exact .adt hmv
  | ref _ | refMut _ _ _ _ _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | left _ hsz ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .left (ih hnb.1) hsz
  | right _ hsz ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .right (ih hnb.2) hsz

theorem sizeof_eq {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) : v.sizeof = τ.sizeof := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | ref _ | refMut _ _ _ _ _ _ _ => rfl
  | unsafeCell hsz _ => simpa [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof] using hsz
  | adt heq _ _ =>
    have hf := adtSpec_eqUpToRegions_fields heq
    simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, hf.2.1]
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | left _ hsz₁ ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz₁]
  | right _ hsz₀ ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz₀]

theorem isLLBC {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) : v.isLLBC = Bool.true := by
  induction h <;> simp [LLBC.Val.isLLBC, *]

theorem hasOuterLoan_false {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) : v.hasOuterLoan = Bool.false := by
  induction h <;> simp [LLBC.Val.hasOuterLoan, *]

theorem hasNoLoanShr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) : v.hasNoLoanShr = Bool.true := by
  induction h <;> simp [LLBC.Val.hasNoLoanShr, *]

theorem stripShrLoans {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) : v.stripShrLoans = v :=
  LLBC.Val.stripShrLoans_eq_self h.hasNoLoanShr

theorem valHasType {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) : DataValHasTy hv (eraseTyData τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ _ => exact .cellId _
  | adt heq hmv _ =>
    have hf := adtSpec_eqUpToRegions_fields heq
    exact .adt rfl (hf.2.2.1 ▸ hmv)
  | ref ht => exact ht
  | refMut _ _ _ _ ht _ _ => exact ht
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

end SymTyMatchesShr

/-- Number of top-level shared-reference leaves in `(τ, v_llbc)` (recursing through `.refMut`
    when the pointee type contains shared references). -/
def symShrLeafCount : LLBCSharp.Ty → LLBC.Val → Nat
  | .pair τ₀ τ₁, .pair v₀ v₁ => symShrLeafCount τ₀ v₀ + symShrLeafCount τ₁ v₁
  | .sum τ₀ _, .left v₀ _ => symShrLeafCount τ₀ v₀
  | .sum _ τ₁, .right v₁ _ => symShrLeafCount τ₁ v₁
  | .ref _ _, .borrowShr _ => 1
  | .refMut _ τ_in, .borrowMut _ v_in =>
      if τ_in.hasRef then symShrLeafCount τ_in v_in else 0
  | _, _ => 0

/-- Top-level list of shared-reference leaves `(ℓ_pl, τ_pointee, hv_pointee)` extracted from
    `(τ, v_llbc, hv)` (recursing through `.refMut` when the pointee type contains shared references). -/
def symShrLeaves : LLBCSharp.Ty → LLBC.Val → DataVal → List (LLBC.Loan × LLBCSharp.Ty × DataVal)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair hv₀ hv₁ =>
      symShrLeaves τ₀ v₀ hv₀ ++ symShrLeaves τ₁ v₁ hv₁
  | .sum τ₀ _, .left v₀ _, .inl hv₀ => symShrLeaves τ₀ v₀ hv₀
  | .sum _ τ₁, .right v₁ _, .inr hv₁ => symShrLeaves τ₁ v₁ hv₁
  | .ref _ τ', .borrowShr ℓ_pl, hv => [(ℓ_pl, τ', hv)]
  | .refMut _ τ_in, .borrowMut _ v_in, hv =>
      if τ_in.hasRef then symShrLeaves τ_in v_in hv else []
  | _, _, _ => []

theorem _root_.LeanDev.LLBCSharp.Ty.hasBorrows_of_hasRef {τ : LLBCSharp.Ty}
    (h : τ.hasRef = Bool.true) : τ.hasBorrows = Bool.true := by
  cases hnb : τ.hasBorrows
  · rw [LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb] at h
    cases h
  · rfl

theorem symShrLeaves_length_of_own {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : (symShrLeaves τ v hv).length = symShrLeafCount τ v := by
  induction h with
  | @refMut _ τ_in _ v_in hv _ _ _ _ _ _ _ ih_shr =>
      dsimp only [symShrLeaves, symShrLeafCount]
      cases hs : τ_in.hasRef
      · rfl
      · simp only [↓reduceIte]; exact ih_shr (LLBCSharp.Ty.hasBorrows_of_hasRef hs)
  | _ => simp [symShrLeaves, symShrLeafCount, *]

theorem symShrLeaves_length_of_shr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) : (symShrLeaves τ v hv).length = symShrLeafCount τ v := by
  induction h with
  | @refMut _ τ_in _ u_in hv _ _ _ _ _ _ _ ih_shr =>
      dsimp only [symShrLeaves, symShrLeafCount]
      cases hs : τ_in.hasRef
      · rfl
      · simp only [↓reduceIte]; exact ih_shr (LLBCSharp.Ty.hasBorrows_of_hasRef hs)
  | _ => simp [symShrLeaves, symShrLeafCount, *]

/-- Pre-order positional alignment between `shr : ShrList` and top-level
    `leaves : List (LLBC.Loan × LLBCSharp.Ty × DataVal)`, recursing via `splitShrFor` into
    pointed-to `u_pl` values when `τ'.hasRef = true`. -/
def SymShrTokMatch :
    ShrList → List (LLBC.Loan × LLBCSharp.Ty × DataVal) → Prop
  | [], [] => True
  | (ℓ_pl, _q, u_pl) :: rest, (ℓ_leaf, τ', hv') :: leaves =>
      ℓ_pl = ℓ_leaf ∧
      SymTyMatchesShr τ' u_pl hv' ∧
      u_pl.sizeof = τ'.sizeof ∧
      if τ'.hasRef then
        match _hsp : splitShrFor τ' u_pl rest with
        | some (shr_sub, shr_after) =>
            SymShrTokMatch shr_sub (symShrLeaves τ' u_pl hv') ∧
            SymShrTokMatch shr_after leaves
        | none => False
      else
        SymShrTokMatch rest leaves
  | _, _ => False
termination_by shr _ => shr.length
decreasing_by
  all_goals simp_wf
  · have hlen := (splitShrListFor_eq_some_append _ _hsp).1
    have hle : shr_sub.length ≤ rest.length := by rw [← hlen]; simp
    omega
  · have hlen := (splitShrListFor_eq_some_append _ _hsp).2
    omega

@[simp] theorem SymShrTokMatch_nil_nil : SymShrTokMatch [] [] = True := by
  rw [SymShrTokMatch]

@[simp] theorem SymShrTokMatch_nil_cons (x : LLBC.Loan × LLBCSharp.Ty × DataVal)
    (xs : List (LLBC.Loan × LLBCSharp.Ty × DataVal)) :
    SymShrTokMatch [] (x :: xs) = False := by
  rw [SymShrTokMatch]
  all_goals first | rfl | (intros; contradiction)

@[simp] theorem SymShrTokMatch_cons_nil (x : LLBC.Loan × PosFrac × LLBC.Val) (xs : ShrList) :
    SymShrTokMatch (x :: xs) [] = False := by
  rw [SymShrTokMatch]
  all_goals first | rfl | (intros; contradiction)

@[simp] theorem SymShrTokMatch_cons_cons (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val)
    (rest : ShrList) (ℓ_leaf : LLBC.Loan) (τ' : LLBCSharp.Ty) (hv' : DataVal)
    (leaves : List (LLBC.Loan × LLBCSharp.Ty × DataVal)) :
    SymShrTokMatch ((ℓ_pl, q, u_pl) :: rest) ((ℓ_leaf, τ', hv') :: leaves) =
      (ℓ_pl = ℓ_leaf ∧
      SymTyMatchesShr τ' u_pl hv' ∧
      u_pl.sizeof = τ'.sizeof ∧
      if τ'.hasRef then
        match splitShrFor τ' u_pl rest with
        | some (shr_sub, shr_after) =>
            SymShrTokMatch shr_sub (symShrLeaves τ' u_pl hv') ∧
            SymShrTokMatch shr_after leaves
        | none => False
      else
        SymShrTokMatch rest leaves) := by
  rw [SymShrTokMatch]
  cases hhs : τ'.hasRef
  · rfl
  · simp only [↓reduceIte]
    cases splitShrFor τ' u_pl rest <;> rfl

theorem SymShrTokMatch.nil_iff {shr : ShrList} : SymShrTokMatch shr [] ↔ shr = [] := by
  cases shr with
  | nil => simp
  | cons x xs => simp

private theorem symShrTokMatch_append_and_split_aux :
    ∀ (n : Nat),
      (∀ (shr : ShrList), shr.length ≤ n →
        ∀ (l₀ l₁ : List (LLBC.Loan × LLBCSharp.Ty × DataVal)),
          SymShrTokMatch shr (l₀ ++ l₁) →
          ∃ shr₀ shr₁, shr = shr₀ ++ shr₁ ∧ SymShrTokMatch shr₀ l₀ ∧ SymShrTokMatch shr₁ l₁) ∧
      (∀ (shr : ShrList), shr.length ≤ n →
        ∀ (τ : LLBCSharp.Ty) (v : LLBC.Val) (hv : DataVal),
          SymTyMatchesShr τ v hv →
          SymShrTokMatch shr (symShrLeaves τ v hv) →
          splitShrFor τ v shr = some (shr, [])) := by
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  have hpart1 : ∀ (shr : ShrList), shr.length ≤ n →
      ∀ (l₀ l₁ : List (LLBC.Loan × LLBCSharp.Ty × DataVal)),
        SymShrTokMatch shr (l₀ ++ l₁) →
        ∃ shr₀ shr₁, shr = shr₀ ++ shr₁ ∧ SymShrTokMatch shr₀ l₀ ∧ SymShrTokMatch shr₁ l₁ := by
    intro shr hlen l₀
    induction l₀ generalizing shr with
    | nil =>
        intro l₁ h
        exact ⟨[], shr, rfl, by simp, h⟩
    | cons hd l₀ ih₀ =>
        rcases hd with ⟨ℓ_leaf, τ', hv'⟩
        intro l₁ h
        cases shr with
        | nil => simp at h
        | cons x rest =>
            rcases x with ⟨ℓ_pl, q, u_pl⟩
            rw [List.cons_append, SymShrTokMatch_cons_cons] at h
            rcases h with ⟨hℓ, hmatch, hsz, htail⟩
            cases hhs : τ'.hasRef
            · simp only [hhs, Bool.false_eq_true, ↓reduceIte] at htail
              have hlt : rest.length ≤ n := by simp at hlen; omega
              obtain ⟨shr₀, shr₁, hrest, hs₀, hs₁⟩ := ih₀ rest hlt l₁ htail
              refine ⟨(ℓ_pl, q, u_pl) :: shr₀, shr₁, by simp [hrest], ?_, hs₁⟩
              simp [SymShrTokMatch_cons_cons, hℓ, hmatch, hsz, hhs, hs₀]
            · simp only [hhs, ↓reduceIte] at htail
              cases hsp : splitShrFor τ' u_pl rest with
              | none => rw [hsp] at htail; cases htail
              | some p =>
                  rcases p with ⟨shr_sub, shr_after⟩
                  rw [hsp] at htail
                  dsimp only at htail
                  rcases htail with ⟨hsub, hafter⟩
                  have hlt_n : rest.length < n := by simp at hlen; omega
                  have happ := splitShrListFor_eq_some_append _ hsp
                  have hsub_len : shr_sub.length ≤ rest.length := by rw [← happ.1]; simp
                  have hafter_len : shr_after.length ≤ rest.length := happ.2
                  have hsplit_sub := (ih_n rest.length hlt_n).2 shr_sub hsub_len τ' u_pl hv' hmatch hsub
                  obtain ⟨shr_after₀, shr₁, hafter_eq, ha₀, h₁⟩ :=
                    ih₀ shr_after (Nat.le_trans hafter_len (Nat.le_of_lt hlt_n)) l₁ hafter
                  refine ⟨(ℓ_pl, q, u_pl) :: (shr_sub ++ shr_after₀), shr₁, ?_, ?_, h₁⟩
                  · rw [List.cons_append, List.append_assoc, ← hafter_eq, happ.1]
                  · rw [SymShrTokMatch_cons_cons]
                    refine ⟨hℓ, hmatch, hsz, ?_⟩
                    simp only [hhs, ↓reduceIte]
                    dsimp only [splitShrFor] at hsplit_sub ⊢
                    rw [splitShrListFor_append_right _ hsplit_sub]
                    exact ⟨hsub, ha₀⟩
  refine ⟨hpart1, ?_⟩
  intro shr hlen τ v hv hm
  induction hm generalizing shr with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ | adt _ _ _ =>
      intro htok
      simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
      subst htok; simp
  | @ref ρ τ' ℓ hv' ht =>
      intro htok
      cases shr with
      | nil => simp [symShrLeaves] at htok
      | cons x rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
          rcases htok with ⟨_, _, _, htail⟩
          dsimp only [splitShrFor]
          rw [splitShrListFor_ref_borrowShr_cons]
          cases hhs : τ'.hasRef
          · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail ⊢
            subst htail; rfl
          · simp only [hhs, ↓reduceIte] at htail ⊢
            cases hsp : splitShrFor τ' u_pl rest with
            | none => rw [hsp] at htail; cases htail
            | some p =>
                rcases p with ⟨shr_sub, shr_after⟩
                rw [hsp] at htail
                dsimp only at htail
                rcases htail with ⟨_, hafter⟩
                rw [SymShrTokMatch.nil_iff] at hafter
                subst hafter
                have happ := (splitShrListFor_eq_some_append _ hsp).1
                rw [List.append_nil] at happ
                subst happ
                dsimp only [splitShrFor] at hsp
                rw [hsp]
                rfl
  | @refMut ρ τ_in ℓ u_in hv' _ _ _ _ _ _ fshr ih_shr =>
      intro htok
      dsimp only [symShrLeaves] at htok
      dsimp only [splitShrFor]
      rw [splitShrListFor_refMut_borrowMut]
      cases hhs : τ_in.hasRef
      · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok ⊢
        subst htok; rfl
      · simp only [hhs, ↓reduceIte] at htok ⊢
        exact ih_shr (LLBCSharp.Ty.hasBorrows_of_hasRef hhs) shr hlen htok
  | @pair τ₀ τ₁ u₀ u₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
      intro htok
      simp only [symShrLeaves] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ :=
        hpart1 shr hlen (symShrLeaves τ₀ u₀ hv₀) (symShrLeaves τ₁ u₁ hv₁) htok
      have hs₀ := ih₀ shr₀ (by simp at hlen; omega) htok₀
      have hs₁ := ih₁ shr₁ (by simp at hlen; omega) htok₁
      dsimp only [splitShrFor] at hs₀ hs₁ ⊢
      rw [splitShrListFor_pair, splitShrListFor_append_right _ hs₀]
      dsimp only
      rw [hs₁]
  | left hm₀ _ ih =>
      intro htok; dsimp only [splitShrFor]; rw [splitShrListFor_sum_left]; exact ih shr hlen htok
  | right hm₁ _ ih =>
      intro htok; dsimp only [splitShrFor]; rw [splitShrListFor_sum_right]; exact ih shr hlen htok

theorem SymShrTokMatch_splitShrFor_eq_some_of_shr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    {shr : ShrList} (hm : SymTyMatchesShr τ v hv)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv)) :
    splitShrFor τ v shr = some (shr, []) :=
  (symShrTokMatch_append_and_split_aux shr.length).2 shr (Nat.le_refl _) τ v hv hm htok

theorem SymShrTokMatch.append {shr₀ shr₁ : ShrList}
    {l₀ l₁ : List (LLBC.Loan × LLBCSharp.Ty × DataVal)}
    (h₀ : SymShrTokMatch shr₀ l₀) (h₁ : SymShrTokMatch shr₁ l₁) :
    SymShrTokMatch (shr₀ ++ shr₁) (l₀ ++ l₁) := by
  suffices hgen : ∀ (n : Nat) (shr₀ shr₁ : ShrList)
      (l₀ l₁ : List (LLBC.Loan × LLBCSharp.Ty × DataVal)),
      shr₀.length ≤ n →
      SymShrTokMatch shr₀ l₀ → SymShrTokMatch shr₁ l₁ →
      SymShrTokMatch (shr₀ ++ shr₁) (l₀ ++ l₁) from
    hgen shr₀.length shr₀ shr₁ l₀ l₁ (Nat.le_refl _) h₀ h₁
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro shr₀ shr₁ l₀ l₁ hlen h₀ h₁
  cases l₀ with
  | nil =>
      rw [SymShrTokMatch.nil_iff] at h₀
      subst h₀; exact h₁
  | cons hd l₀' =>
      rcases hd with ⟨ℓ_leaf, τ', hv'⟩
      cases shr₀ with
      | nil => simp at h₀
      | cons x rest₀ =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          rw [SymShrTokMatch_cons_cons] at h₀
          rcases h₀ with ⟨hℓ, hmatch, hsz, htail⟩
          rw [List.cons_append, List.cons_append, SymShrTokMatch_cons_cons]
          refine ⟨hℓ, hmatch, hsz, ?_⟩
          cases hhs : τ'.hasRef
          · simp only [hhs, Bool.false_eq_true, ↓reduceIte] at htail ⊢
            exact ih_n rest₀.length (by simp at hlen; omega) rest₀ shr₁ l₀' l₁ (Nat.le_refl _) htail h₁
          · simp only [hhs, ↓reduceIte] at htail ⊢
            cases hsp : splitShrFor τ' u_pl rest₀ with
            | none => rw [hsp] at htail; cases htail
            | some p =>
                rcases p with ⟨shr_sub, shr_after⟩
                rw [hsp] at htail
                dsimp only at htail
                rcases htail with ⟨hsub, hafter⟩
                dsimp only [splitShrFor] at hsp ⊢
                rw [splitShrListFor_append_extra _ hsp]
                dsimp only
                have hlt_n : shr_after.length < n := by
                  have hlen_after := (splitShrListFor_eq_some_append _ hsp).2
                  simp at hlen; omega
                exact ⟨hsub, ih_n shr_after.length hlt_n shr_after shr₁ l₀' l₁ (Nat.le_refl _) hafter h₁⟩

theorem symShrTokMatch_append_iff {shr : ShrList}
    {l₀ l₁ : List (LLBC.Loan × LLBCSharp.Ty × DataVal)} :
    SymShrTokMatch shr (l₀ ++ l₁) ↔
      ∃ shr₀ shr₁, shr = shr₀ ++ shr₁ ∧ SymShrTokMatch shr₀ l₀ ∧ SymShrTokMatch shr₁ l₁ :=
  ⟨fun h => (symShrTokMatch_append_and_split_aux shr.length).1 shr (Nat.le_refl _) l₀ l₁ h,
   fun ⟨_, _, heq, h₀, h₁⟩ => heq ▸ h₀.append h₁⟩

theorem SymShrTokMatch_splitShrFor_eq_some {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    {shr : ShrList} (hm : SymTyMatchesOwn τ v hv)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv)) :
    splitShrFor τ v shr = some (shr, []) := by
  induction hm generalizing shr with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ =>
      simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
      subst htok; simp
  | @ref ρ τ' ℓ hv' ht =>
      cases shr with
      | nil => simp [symShrLeaves] at htok
      | cons x rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
          rcases htok with ⟨_, _, _, htail⟩
          dsimp only [splitShrFor]
          rw [splitShrListFor_ref_borrowShr_cons]
          cases hhs : τ'.hasRef
          · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail ⊢
            subst htail; rfl
          · simp only [hhs, ↓reduceIte] at htail ⊢
            cases hsp : splitShrFor τ' u_pl rest with
            | none => rw [hsp] at htail; cases htail
            | some p =>
                rcases p with ⟨shr_sub, shr_after⟩
                rw [hsp] at htail
                dsimp only at htail
                rcases htail with ⟨_, hafter⟩
                rw [SymShrTokMatch.nil_iff] at hafter
                subst hafter
                have happ := (splitShrListFor_eq_some_append _ hsp).1
                rw [List.append_nil] at happ
                subst happ
                dsimp only [splitShrFor] at hsp
                rw [hsp]; rfl
  | @refMut ρ τ_in ℓ v_in hv' _ _ _ _ _ _ fshr ih_shr =>
      dsimp only [symShrLeaves] at htok
      dsimp only [splitShrFor]
      rw [splitShrListFor_refMut_borrowMut]
      cases hhs : τ_in.hasRef
      · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok ⊢
        subst htok; rfl
      · simp only [hhs, ↓reduceIte] at htok ⊢
        exact ih_shr (LLBCSharp.Ty.hasBorrows_of_hasRef hhs) htok
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
      simp only [symShrLeaves] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
      dsimp only [splitShrFor]
      rw [splitShrListFor_pair, splitShrListFor_append_right _ (ih₀ htok₀)]
      dsimp only
      have h1 := ih₁ htok₁
      dsimp only [splitShrFor] at h1
      rw [h1]
  | left _ _ ih => dsimp only [splitShrFor]; rw [splitShrListFor_sum_left]; exact ih htok
  | right _ _ ih => dsimp only [splitShrFor]; rw [splitShrListFor_sum_right]; exact ih htok

theorem SymShrTokMatch.length_ge :
    ∀ {shr : ShrList} {leaves : List (LLBC.Loan × LLBCSharp.Ty × DataVal)},
      SymShrTokMatch shr leaves → leaves.length ≤ shr.length := by
  intro shr leaves h
  induction leaves generalizing shr with
  | nil => simp
  | cons hd tl ih =>
      have h' : SymShrTokMatch shr ([hd] ++ tl) := h
      obtain ⟨shr₀, shr₁, rfl, h₀, h₁⟩ := symShrTokMatch_append_iff.mp h'
      have hne : shr₀ ≠ [] := fun he => by subst he; simp at h₀
      have hlen₀ : 1 ≤ shr₀.length := by cases shr₀ with | nil => exact absurd rfl hne | cons _ _ => simp
      have hlen₁ := ih h₁
      simp only [List.length_cons, List.length_append]
      omega

theorem SymShrTokMatch_iff_forall₂_of_noNestedRef :
    ∀ {shr : ShrList} {leaves : List (LLBC.Loan × LLBCSharp.Ty × DataVal)},
      (∀ l ∈ leaves, l.2.1.hasRef = Bool.false) →
      (SymShrTokMatch shr leaves ↔
        List.Forall₂ (fun x l =>
          x.1 = l.1 ∧ SymTyMatchesShr l.2.1 x.2.2 l.2.2 ∧ x.2.2.sizeof = l.2.1.sizeof) shr leaves) := by
  intro shr leaves hflat
  induction leaves generalizing shr with
  | nil =>
      cases shr with
      | nil => simp
      | cons _ _ => exact ⟨fun h => by simp at h, fun h => by cases h⟩
  | cons hd tl ih =>
      rcases hd with ⟨ℓ_leaf, τ', hv'⟩
      have hhd : τ'.hasRef = Bool.false := hflat _ (.head _)
      have htl : ∀ l ∈ tl, l.2.1.hasRef = Bool.false := fun l hl => hflat l (.tail _ hl)
      cases shr with
      | nil => exact ⟨fun h => by simp at h, fun h => by cases h⟩
      | cons x rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [SymShrTokMatch_cons_cons, hhd, Bool.false_eq_true, ↓reduceIte,
            List.forall₂_cons, ih htl, and_assoc]

theorem SymShrTokMatch_iff_forall₂_of_noNestedShr :
    ∀ {shr : ShrList} {leaves : List (LLBC.Loan × LLBCSharp.Ty × DataVal)},
      (∀ l ∈ leaves, l.2.1.hasShrBorrows = Bool.false) →
      (SymShrTokMatch shr leaves ↔
        List.Forall₂ (fun x l =>
          x.1 = l.1 ∧ SymTyMatchesShr l.2.1 x.2.2 l.2.2 ∧ x.2.2.sizeof = l.2.1.sizeof) shr leaves) :=
  fun hflat => SymShrTokMatch_iff_forall₂_of_noNestedRef
    (fun l hl => LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false (hflat l hl))

theorem SymShrTokMatch.length_eq_of_flat {shr : ShrList}
    {leaves : List (LLBC.Loan × LLBCSharp.Ty × DataVal)}
    (hflat : ∀ l ∈ leaves, l.2.1.hasRef = Bool.false)
    (h : SymShrTokMatch shr leaves) : shr.length = leaves.length :=
  ((SymShrTokMatch_iff_forall₂_of_noNestedRef hflat).mp h).length_eq

end SymbolicProjectors

section KeyedProjectors

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Key-preserving `ShareRel` relation pairing an owned `LLBC.Val` with its shared counterpart
    `u_shr`, additionally requiring `shrProjKeyOf mv shrAux = projKeyOf mv ownAux` on `.adt` nodes
    with `s.regionArgs ≠ []`. -/
inductive ShareKeysMatch (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : LLBC.Val → LLBC.Val → Prop where
  | lit (l : LLBC.Lit) : ShareKeysMatch adtEnv (.lit l) (.lit l)
  | bot (τ : LLBC.Ty) : ShareKeysMatch adtEnv (.bot τ) (.bot τ)
  | rawPtr (bi off : Nat) : ShareKeysMatch adtEnv (.rawPtr bi off) (.rawPtr bi off)
  | borrowShr (ℓ : LLBC.Loan) : ShareKeysMatch adtEnv (.borrowShr ℓ) (.borrowShr ℓ)
  | borrowRes (ℓ : LLBC.Loan) : ShareKeysMatch adtEnv (.borrowRes ℓ) (.borrowRes ℓ)
  | loanMut (ℓ : LLBC.Loan) (τ : LLBC.Ty) : ShareKeysMatch adtEnv (.loanMut ℓ τ) (.loanMut ℓ τ)
  | loanShr (ℓ : LLBC.Loan) (v : LLBC.Val) : ShareKeysMatch adtEnv (.loanShr ℓ v) (.loanShr ℓ v)
  | borrowMut {ℓ : LLBC.Loan} {v u : LLBC.Val} (h : ShareKeysMatch adtEnv v u) :
      ShareKeysMatch adtEnv (.borrowMut ℓ v) (.borrowMut ℓ u)
  | pair {v₀ v₁ u₀ u₁ : LLBC.Val}
      (h₀ : ShareKeysMatch adtEnv v₀ u₀) (h₁ : ShareKeysMatch adtEnv v₁ u₁) :
      ShareKeysMatch adtEnv (.pair v₀ v₁) (.pair u₀ u₁)
  | left {v u : LLBC.Val} {τ₁ : LLBC.Ty} (h : ShareKeysMatch adtEnv v u) :
      ShareKeysMatch adtEnv (.left v τ₁) (.left u τ₁)
  | right {v u : LLBC.Val} {τ₀ : LLBC.Ty} (h : ShareKeysMatch adtEnv v u) :
      ShareKeysMatch adtEnv (.right v τ₀) (.right u τ₀)
  | unsafeCell {τ : LLBC.Ty} {cid : LLBC.CellId} {vs : PL.PLVal} {γ_sh : Nat}
      (hlen : vs.length = τ.sizeof) :
      ShareKeysMatch adtEnv (.unsafeCell τ cid vs) (.unsafeCellShr τ cid γ_sh)
  | adt {s : LLBC.AdtSpec} {mv ownAux shrAux : LLBC.ModelVal} {vs : PL.PLVal}
      (hlen : vs.length = s.sizeof)
      (hkey : s.regionArgs ≠ [] →
        (LLBC.Iris.evalAdtSpecSem adtEnv s).shrProjKeyOf mv shrAux =
          (LLBC.Iris.evalAdtSpecSem adtEnv s).projKeyOf mv ownAux) :
      ShareKeysMatch adtEnv (.adt s mv ownAux vs) (.adtShr s mv shrAux)

namespace ShareKeysMatch

theorem to_shareRel {adtEnv : LLBC.Iris.SemAdtEnv hlc GF} {v_own u_shr : LLBC.Val}
    (h : ShareKeysMatch adtEnv v_own u_shr) : LLBC.ShareRel v_own u_shr := by
  induction h with
  | lit l => exact .lit l
  | bot τ => exact .bot τ
  | rawPtr bi off => exact .rawPtr bi off
  | borrowShr ℓ => exact .borrowShr ℓ
  | borrowRes ℓ => exact .borrowRes ℓ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | loanShr ℓ v => exact .loanShr ℓ v
  | borrowMut _ ih => exact .borrowMut ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | unsafeCell hlen => exact .unsafeCell hlen
  | adt hlen _ => exact .adt hlen

private theorem shareRel_preserves_props {v_own u_shr : LLBC.Val} (h : LLBC.ShareRel v_own u_shr) :
    v_own.isLLBC = u_shr.isLLBC ∧
      v_own.hasOuterLoan = u_shr.hasOuterLoan ∧
      v_own.hasNoLoanShr = u_shr.hasNoLoanShr := by
  induction h with
  | lit _ | bot _ | rawPtr _ _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _
  | unsafeCell _ | adt _ => exact ⟨rfl, rfl, rfl⟩
  | borrowMut _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, LLBC.Val.hasNoLoanShr, ih.1, ih.2.2]
  | pair _ _ ih₀ ih₁ =>
    simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, LLBC.Val.hasNoLoanShr,
      ih₀.1, ih₁.1, ih₀.2.1, ih₁.2.1, ih₀.2.2, ih₁.2.2]
  | left _ ih | right _ ih =>
    simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, LLBC.Val.hasNoLoanShr, ih.1, ih.2.1, ih.2.2]

theorem symTyMatches_iff {adtEnv : LLBC.Iris.SemAdtEnv hlc GF} {v_own u_shr : LLBC.Val}
    (h : ShareKeysMatch adtEnv v_own u_shr) :
    ∀ {τ : LLBCSharp.Ty} {hv : DataVal},
      SymTyMatchesOwn τ v_own hv ↔ SymTyMatchesShr τ u_shr hv := by
  induction h with
  | lit l =>
    intro τ hv
    constructor
    · intro ho; cases ho with
      | bool b => exact .bool b
      | int n => exact .int n
      | unit => exact .unit
    · intro hs; cases hs with
      | bool b => exact .bool b
      | int n => exact .int n
      | unit => exact .unit
  | bot _ =>
    intro τ hv; constructor <;> (intro h; cases h)
  | rawPtr bi off =>
    intro τ hv; constructor <;> (intro h; cases h with | rawPtr _ _ τ' => exact .rawPtr bi off τ')
  | borrowShr ℓ =>
    intro τ hv; constructor <;> (intro h; cases h with | ref ht => exact .ref ht)
  | borrowRes _ | loanMut _ _ | loanShr _ _ =>
    intro τ hv; constructor <;> (intro h; cases h)
  | unsafeCell hlen =>
    intro τ hv
    constructor
    · intro h; cases h with | unsafeCell hsz _ fnb => exact .unsafeCell hsz fnb
    · intro h; cases h with | unsafeCell hsz fnb => exact .unsafeCell hsz (hlen.trans hsz) fnb
  | adt hlen _ =>
    intro τ hv
    constructor
    · intro h; cases h with | adt heq hmv _ fnb => exact .adt heq hmv fnb
    · intro h; cases h with | adt heq hmv fnb => exact .adt heq hmv hlen fnb
  | borrowMut hsub ih =>
    intro τ hv
    have hrel := hsub.to_shareRel
    have hpr := shareRel_preserves_props hrel
    have hsz := hrel.sizeof_eq
    constructor
    · intro h; cases h with
      | refMut his ho hns hsz_v ht fplain fshr =>
        exact .refMut (hpr.1.symm.trans his) (hpr.2.1.symm.trans ho) (hpr.2.2.symm.trans hns)
          (hsz.trans hsz_v) ht
          (fun hnb => (shareRel_ownPlainValTy_iff_shrPlainValTy hrel).mp (fplain hnb))
          (fun hs => ih.mp (fshr hs))
    · intro h; cases h with
      | refMut his ho hns hsz_u ht fplain fshr =>
        exact .refMut (hpr.1.trans his) (hpr.2.1.trans ho) (hpr.2.2.trans hns)
          (hsz.symm.trans hsz_u) ht
          (fun hnb => (shareRel_ownPlainValTy_iff_shrPlainValTy hrel).mpr (fplain hnb))
          (fun hs => ih.mpr (fshr hs))
  | pair _ _ ih₀ ih₁ =>
    intro τ hv
    constructor
    · intro h; cases h with | pair h₀ h₁ => exact .pair ((ih₀).mp h₀) ((ih₁).mp h₁)
    · intro h; cases h with | pair h₀ h₁ => exact .pair ((ih₀).mpr h₀) ((ih₁).mpr h₁)
  | left _ ih =>
    intro τ hv
    constructor
    · intro h; cases h with | left h₀ hsz => exact .left ((ih).mp h₀) hsz
    · intro h; cases h with | left h₀ hsz => exact .left ((ih).mpr h₀) hsz
  | right _ ih =>
    intro τ hv
    constructor
    · intro h; cases h with | right h₀ hsz => exact .right ((ih).mp h₀) hsz
    · intro h; cases h with | right h₀ hsz => exact .right ((ih).mpr h₀) hsz

theorem splitShrFor_eq {adtEnv : LLBC.Iris.SemAdtEnv hlc GF} {v_own u_shr : LLBC.Val}
    (h : ShareKeysMatch adtEnv v_own u_shr) :
    ∀ (τ : LLBCSharp.Ty) (shr : ShrList), splitShrFor τ v_own shr = splitShrFor τ u_shr shr := by
  induction h with
  | pair _ _ ih₀ ih₁ =>
    intro τ shr
    cases τ with
    | pair τ₀ τ₁ =>
      have h0 : splitShrListFor (fun x => x.2.2) τ₀ _ shr = splitShrListFor (fun x => x.2.2) τ₀ _ shr :=
        ih₀ τ₀ shr
      dsimp only [splitShrFor]
      rw [splitShrListFor_pair, splitShrListFor_pair, h0]
      cases splitShrListFor (fun x => x.2.2) τ₀ _ shr with
      | none => rfl
      | some p =>
        have h1 := ih₁ τ₁ p.2
        dsimp only [splitShrFor] at h1
        dsimp only
        rw [h1]
    | _ =>
      simp only [splitShrFor, splitShrListFor, splitShrListForAux]
  | left _ ih =>
    intro τ shr
    cases τ with
    | sum τ₀ τ₁ => dsimp only [splitShrFor]; simp [ih τ₀ shr]
    | _ =>
      simp only [splitShrFor, splitShrListFor, splitShrListForAux]
  | right _ ih =>
    intro τ shr
    cases τ with
    | sum τ₀ τ₁ => dsimp only [splitShrFor]; simp [ih τ₁ shr]
    | _ =>
      simp only [splitShrFor, splitShrListFor, splitShrListForAux]
  | borrowMut _ ih =>
    intro τ shr
    cases τ with
    | refMut ρ τ_in =>
      dsimp only [splitShrFor]
      rw [splitShrListFor_refMut_borrowMut, splitShrListFor_refMut_borrowMut]
      split
      · exact ih τ_in shr
      · rfl
    | _ =>
      simp only [splitShrFor, splitShrListFor, splitShrListForAux]
  | borrowShr _ => intro τ shr; rfl
  | lit _ | bot _ | rawPtr _ _ | borrowRes _ | loanMut _ _ | loanShr _ _ =>
    intro τ shr; rfl
  | unsafeCell _ | adt _ _ =>
    intro τ shr
    cases τ <;> simp only [splitShrFor, splitShrListFor, splitShrListForAux]

theorem symShrLeafCount_eq {adtEnv : LLBC.Iris.SemAdtEnv hlc GF} {v_own u_shr : LLBC.Val}
    (h : ShareKeysMatch adtEnv v_own u_shr) :
    ∀ τ : LLBCSharp.Ty, symShrLeafCount τ v_own = symShrLeafCount τ u_shr := by
  induction h with
  | pair _ _ ih₀ ih₁ =>
    intro τ; cases τ <;> simp [symShrLeafCount, ih₀, ih₁]
  | left _ ih =>
    intro τ; cases τ <;> simp [symShrLeafCount, ih]
  | right _ ih =>
    intro τ; cases τ <;> simp [symShrLeafCount, ih]
  | borrowMut _ ih =>
    intro τ
    cases τ with
    | refMut _ τ_in =>
      dsimp only [symShrLeafCount]
      split
      · exact ih τ_in
      · rfl
    | _ => rfl
  | borrowShr _ => intro τ; cases τ <;> rfl
  | lit _ | bot _ | rawPtr _ _ | borrowRes _ | loanMut _ _ | loanShr _ _
  | unsafeCell _ | adt _ _ =>
    intro τ; cases τ <;> rfl

theorem symShrLeaves_eq {adtEnv : LLBC.Iris.SemAdtEnv hlc GF} {v_own u_shr : LLBC.Val}
    (h : ShareKeysMatch adtEnv v_own u_shr) :
    ∀ (τ : LLBCSharp.Ty) (hv : DataVal),
      symShrLeaves τ v_own hv = symShrLeaves τ u_shr hv := by
  induction h with
  | pair _ _ ih₀ ih₁ =>
    intro τ hv; cases τ <;> cases hv <;> simp [symShrLeaves, ih₀, ih₁]
  | left _ ih =>
    intro τ hv; cases τ <;> cases hv <;> simp [symShrLeaves, ih]
  | right _ ih =>
    intro τ hv; cases τ <;> cases hv <;> simp [symShrLeaves, ih]
  | borrowMut _ ih =>
    intro τ hv
    cases τ with
    | refMut _ τ_in =>
      dsimp only [symShrLeaves]
      split
      · exact ih τ_in hv
      · rfl
    | _ => rfl
  | borrowShr _ => intro τ hv; cases τ <;> rfl
  | lit _ | bot _ | rawPtr _ _ | borrowRes _ | loanMut _ _ | loanShr _ _
  | unsafeCell _ | adt _ _ =>
    intro τ hv; cases τ <;> rfl

end ShareKeysMatch

local instance instInvGS_keyedProj [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

/-- Concrete LLBC shared-loan token independent of `L`/`S` using `PosFrac`. -/
def symRawShrTok (γt : LLBC.ThreadId) (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) : IProp GF :=
  iprop(∃ a_pl, shrLoanTokFrac γt ℓ_pl q.toShrFrac u_pl ∗ (ℓ_pl ↦addr a_pl))

/-- Separating conjunction of `symRawShrTok` over a `ShrList`. -/
def symRawShrTokBag (γt : LLBC.ThreadId) : ShrList → IProp GF
  | [] => iprop(emp)
  | (ℓ_pl, q, u_pl) :: rest => iprop(symRawShrTok γt ℓ_pl q u_pl ∗ symRawShrTokBag γt rest)

theorem symRawShrTokBag_append (γt : LLBC.ThreadId) (xs ys : ShrList) :
    symRawShrTokBag (GF := GF) γt (xs ++ ys) ⊣⊢ symRawShrTokBag γt xs ∗ symRawShrTokBag γt ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons p xs ih =>
    dsimp only [List.cons_append, symRawShrTokBag]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

theorem symRawShrTok_to_optShrTok (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (S : ShrCtx) (ℓ : LLBCSharp.Loan) (ℓ_pl : LLBC.Loan) (q : PosFrac)
    (u_pl : LLBC.Val) (hv_s : DataVal)
    (hL : L ℓ = ℓ_pl) (hS : S ℓ = some (u_pl, hv_s)) :
    symRawShrTok (GF := GF) γt ℓ_pl q u_pl ⊢ optShrTok γt L S ℓ (some q.toShrFrac) := by
  dsimp only [symRawShrTok, optShrTok]
  iintro ⟨%a_pl, Hshr, #Haddr⟩
  iexists a_pl, u_pl, hv_s
  rw [hL]
  iframe Hshr Haddr
  ipureintro; exact hS

theorem optShrTok_to_symRawShrTok (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (S : ShrCtx) (ℓ : LLBCSharp.Loan) (ℓ_pl : LLBC.Loan) (q : PosFrac)
    (u_pl : LLBC.Val) (hv_s : DataVal)
    (hL : L ℓ = ℓ_pl) (hS : S ℓ = some (u_pl, hv_s)) :
    optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) ⊢ symRawShrTok γt ℓ_pl q u_pl := by
  dsimp only [symRawShrTok, optShrTok]
  iintro ⟨%a_pl, %u', %hv', %hS', Hshr, #Haddr⟩
  rw [hS] at hS'; cases hS'
  rw [← hL]
  iexists a_pl; iframe Hshr Haddr

/-- Shared-kind ADT region indices matching `R` (`regionBackModels[idx]? = some none`). -/
def adtShrBackIdxs (R : List LLBCSharp.RegionVar) (s : LLBC.AdtSpec) : List Nat :=
  (List.range s.regionArgs.length).filter fun idx =>
    match s.regionArgs[idx]?, s.regionBackModels[idx]? with
    | some ρ, some none => R.contains ρ
    | _, _ => Bool.false

/-- Separating conjunction of shared-kind `adtProj` atoms for `s` restricted to `R`. -/
def adtProjListShr (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar) (s : LLBC.AdtSpec)
    {s_llbc : LLBC.AdtSpec} (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc)
    (key : LLBC.ModelVal) : IProp GF :=
  iprop([∗list] idx ∈ adtShrBackIdxs R s, entry.adtProj idx γt key (.lit .unit))

/-- Shared-only projector residual `ProjResShrCore` for `(allowAdt, R, shr, τ, v_llbc)`:
    strictly shareable/duplicable across the pure-shared and full conjuncts of `InterpAbs`.
    Recurses via `splitShrFor` into nested shared references and mutable borrows with
    shared references inside. When `allowAdt = Bool.false` (inside `&'b` or `&'b mut`),
    `.adt` nodes produce `emp` (their region back-projections are not owned through `&'b`). -/
def ProjResShrCore (allowAdt : Bool) (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar) :
    ShrList → LLBCSharp.Ty → LLBC.Val → IProp GF
  | shr, .ref ρ τ', v_llbc =>
      if τ'.hasRef then
        match shr, v_llbc with
        | (ℓ_pl, q, u_pl) :: shr_rest, .borrowShr ℓ_pl' =>
          iprop((if R.contains ρ then iprop(⌜ℓ_pl = ℓ_pl'⌝ ∗ symRawShrTok γt ℓ_pl q u_pl) else iprop(emp)) ∗
            ProjResShrCore Bool.false γt R shr_rest τ' u_pl)
        | _, _ => iprop(False)
      else
        if R.contains ρ then
          match shr, v_llbc with
          | [(ℓ_pl, q, u_pl)], .borrowShr ℓ_pl' =>
            iprop(⌜ℓ_pl = ℓ_pl'⌝ ∗ symRawShrTok γt ℓ_pl q u_pl)
          | _, _ => iprop(False)
        else iprop(emp)
  | shr, .pair τ₀ τ₁, .pair v₀ v₁ =>
      match _hsp : splitShrFor τ₀ v₀ shr with
      | some (shr₀, shr₁) =>
          iprop(ProjResShrCore allowAdt γt R shr₀ τ₀ v₀ ∗ ProjResShrCore allowAdt γt R shr₁ τ₁ v₁)
      | none => iprop(False)
  | _, .pair _ _, _ => iprop(False)
  | shr, .sum τ₀ _, .left v₀ _ => ProjResShrCore allowAdt γt R shr τ₀ v₀
  | shr, .sum _ τ₁, .right v₁ _ => ProjResShrCore allowAdt γt R shr τ₁ v₁
  | _, .sum _ _, _ => iprop(False)
  | shr, .refMut _ τ_in, v_llbc =>
      if τ_in.hasRef then
        match v_llbc with
        | .borrowMut _ v_in => ProjResShrCore Bool.false γt R shr τ_in v_in
        | _ => iprop(False)
      else iprop(emp)
  | _, .adt s, v_llbc =>
      if !allowAdt || (adtShrBackIdxs R s).isEmpty then iprop(emp)
      else
        match v_llbc with
        | .adt s_llbc mv ownAux _ =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtProjListShr γt R s entry (entry.projKeyOf mv ownAux))
        | .adtShr s_llbc mv shrAux =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtProjListShr γt R s entry (entry.shrProjKeyOf mv shrAux))
        | _ => iprop(False)
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _ | _, .unsafeCell _, _ =>
      iprop(emp)
termination_by shr τ _ => (shr.length, sizeOf τ)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · have hsp' := splitShrListFor_eq_some_append _ _hsp
    have hle₀ : shr₀.length ≤ shr.length := by rw [← hsp'.1]; simp
    rcases Nat.lt_or_eq_of_le hle₀ with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · have hsp' := splitShrListFor_eq_some_append _ _hsp
    rcases Nat.lt_or_eq_of_le hsp'.2 with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)

abbrev ProjResShr (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar) :
    ShrList → LLBCSharp.Ty → LLBC.Val → IProp GF :=
  ProjResShrCore (GF := GF) Bool.true γt R

@[simp] theorem ProjResShrCore_bool (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (v : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr .bool v = iprop(emp) := by
  rw [ProjResShrCore]

@[simp] theorem ProjResShrCore_int (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (v : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr .int v = iprop(emp) := by
  rw [ProjResShrCore]

@[simp] theorem ProjResShrCore_unit (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (v : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr .unit v = iprop(emp) := by
  rw [ProjResShrCore]

@[simp] theorem ProjResShrCore_rawPtr (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ : LLBCSharp.Ty) (v : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.rawPtr τ) v = iprop(emp) := by
  rw [ProjResShrCore]

@[simp] theorem ProjResShrCore_unsafeCell (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ : LLBCSharp.Ty) (v : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.unsafeCell τ) v = iprop(emp) := by
  rw [ProjResShrCore]

@[simp] theorem ProjResShrCore_pair (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v₀ v₁ : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.pair τ₀ τ₁) (.pair v₀ v₁) =
      match splitShrFor τ₀ v₀ shr with
      | some (shr₀, shr₁) =>
          iprop(ProjResShrCore allowAdt γt R shr₀ τ₀ v₀ ∗ ProjResShrCore allowAdt γt R shr₁ τ₁ v₁)
      | none => iprop(False) := by
  rw [ProjResShrCore]
  cases splitShrFor τ₀ v₀ shr <;> rfl

@[simp] theorem ProjResShrCore_sum_left (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v₀ : LLBC.Val)
    (t : LLBC.Ty) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.sum τ₀ τ₁) (.left v₀ t) =
      ProjResShrCore allowAdt γt R shr τ₀ v₀ := by
  rw [ProjResShrCore]

@[simp] theorem ProjResShrCore_sum_right (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v₁ : LLBC.Val)
    (t : LLBC.Ty) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.sum τ₀ τ₁) (.right v₁ t) =
      ProjResShrCore allowAdt γt R shr τ₁ v₁ := by
  rw [ProjResShrCore]

@[simp] theorem ProjResShrCore_ref (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (ρ : LLBCSharp.RegionVar) (τ' : LLBCSharp.Ty)
    (v_llbc : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.ref ρ τ') v_llbc =
      if τ'.hasRef then
        match shr, v_llbc with
        | (ℓ_pl, q, u_pl) :: shr_rest, .borrowShr ℓ_pl' =>
          iprop((if R.contains ρ then iprop(⌜ℓ_pl = ℓ_pl'⌝ ∗ symRawShrTok γt ℓ_pl q u_pl) else iprop(emp)) ∗
            ProjResShrCore Bool.false γt R shr_rest τ' u_pl)
        | _, _ => iprop(False)
      else
        if R.contains ρ then
          match shr, v_llbc with
          | [(ℓ_pl, q, u_pl)], .borrowShr ℓ_pl' =>
            iprop(⌜ℓ_pl = ℓ_pl'⌝ ∗ symRawShrTok γt ℓ_pl q u_pl)
          | _, _ => iprop(False)
        else iprop(emp) := by
  cases shr with
  | nil => rw [ProjResShrCore]; simp; all_goals first | rfl | (intros; contradiction)
  | cons x xs =>
      cases xs with
      | nil => cases v_llbc <;> rw [ProjResShrCore] <;> simp
      | cons _ _ => cases v_llbc <;> rw [ProjResShrCore] <;> simp

@[simp] theorem ProjResShrCore_refMut (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (ρ : LLBCSharp.RegionVar)
    (τ_in : LLBCSharp.Ty) (v_llbc : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.refMut ρ τ_in) v_llbc =
      if τ_in.hasRef then
        match v_llbc with
        | .borrowMut _ v_in => ProjResShrCore Bool.false γt R shr τ_in v_in
        | _ => iprop(False)
      else iprop(emp) := by
  cases v_llbc <;> rw [ProjResShrCore] <;> simp

@[simp] theorem ProjResShrCore_adt (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (s : LLBC.AdtSpec) (v_llbc : LLBC.Val) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.adt s) v_llbc =
      if !allowAdt || (adtShrBackIdxs R s).isEmpty then iprop(emp)
      else
        match v_llbc with
        | .adt s_llbc mv ownAux _ =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtProjListShr γt R s entry (entry.projKeyOf mv ownAux))
        | .adtShr s_llbc mv shrAux =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtProjListShr γt R s entry (entry.shrProjKeyOf mv shrAux))
        | _ => iprop(False) := by
  cases v_llbc <;> rw [ProjResShrCore] <;> simp

private theorem ProjResShrCore_pair_mismatch (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val)
    (h : ∀ v₀ v₁, v ≠ .pair v₀ v₁) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.pair τ₀ τ₁) v = iprop(False) := by
  cases v with
  | pair v₀ v₁ => exact absurd rfl (h v₀ v₁)
  | _ => rw [ProjResShrCore]; all_goals first | rfl | (intros; contradiction)

private theorem ProjResShrCore_sum_mismatch (allowAdt : Bool) (γt : LLBC.ThreadId)
    (R : List LLBCSharp.RegionVar) (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val)
    (hl : ∀ v₀ t, v ≠ .left v₀ t) (hr : ∀ v₁ t, v ≠ .right v₁ t) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.sum τ₀ τ₁) v = iprop(False) := by
  cases v with
  | left v₀ t => exact absurd rfl (hl v₀ t)
  | right v₁ t => exact absurd rfl (hr v₁ t)
  | _ => rw [ProjResShrCore]; all_goals first | rfl | (intros; contradiction)

@[simp] theorem ProjResShr_bool (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (v : LLBC.Val) : ProjResShr (GF := GF) γt R shr .bool v = iprop(emp) :=
  ProjResShrCore_bool Bool.true γt R shr v

@[simp] theorem ProjResShr_int (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (v : LLBC.Val) : ProjResShr (GF := GF) γt R shr .int v = iprop(emp) :=
  ProjResShrCore_int Bool.true γt R shr v

@[simp] theorem ProjResShr_unit (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (v : LLBC.Val) : ProjResShr (GF := GF) γt R shr .unit v = iprop(emp) :=
  ProjResShrCore_unit Bool.true γt R shr v

@[simp] theorem ProjResShr_rawPtr (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (τ : LLBCSharp.Ty) (v : LLBC.Val) :
    ProjResShr (GF := GF) γt R shr (.rawPtr τ) v = iprop(emp) :=
  ProjResShrCore_rawPtr Bool.true γt R shr τ v

@[simp] theorem ProjResShr_unsafeCell (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (τ : LLBCSharp.Ty) (v : LLBC.Val) :
    ProjResShr (GF := GF) γt R shr (.unsafeCell τ) v = iprop(emp) :=
  ProjResShrCore_unsafeCell Bool.true γt R shr τ v

@[simp] theorem ProjResShr_pair (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v₀ v₁ : LLBC.Val) :
    ProjResShr (GF := GF) γt R shr (.pair τ₀ τ₁) (.pair v₀ v₁) =
      match splitShrFor τ₀ v₀ shr with
      | some (shr₀, shr₁) =>
          iprop(ProjResShr γt R shr₀ τ₀ v₀ ∗ ProjResShr γt R shr₁ τ₁ v₁)
      | none => iprop(False) :=
  ProjResShrCore_pair Bool.true γt R shr τ₀ τ₁ v₀ v₁

@[simp] theorem ProjResShr_sum_left (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v₀ : LLBC.Val) (t : LLBC.Ty) :
    ProjResShr (GF := GF) γt R shr (.sum τ₀ τ₁) (.left v₀ t) =
      ProjResShr γt R shr τ₀ v₀ :=
  ProjResShrCore_sum_left Bool.true γt R shr τ₀ τ₁ v₀ t

@[simp] theorem ProjResShr_sum_right (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v₁ : LLBC.Val) (t : LLBC.Ty) :
    ProjResShr (GF := GF) γt R shr (.sum τ₀ τ₁) (.right v₁ t) =
      ProjResShr γt R shr τ₁ v₁ :=
  ProjResShrCore_sum_right Bool.true γt R shr τ₀ τ₁ v₁ t

@[simp] theorem ProjResShr_ref (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (ρ : LLBCSharp.RegionVar) (τ' : LLBCSharp.Ty) (v_llbc : LLBC.Val) :
    ProjResShr (GF := GF) γt R shr (.ref ρ τ') v_llbc =
      if τ'.hasRef then
        match shr, v_llbc with
        | (ℓ_pl, q, u_pl) :: shr_rest, .borrowShr ℓ_pl' =>
          iprop((if R.contains ρ then iprop(⌜ℓ_pl = ℓ_pl'⌝ ∗ symRawShrTok γt ℓ_pl q u_pl) else iprop(emp)) ∗
            ProjResShrCore Bool.false γt R shr_rest τ' u_pl)
        | _, _ => iprop(False)
      else
        if R.contains ρ then
          match shr, v_llbc with
          | [(ℓ_pl, q, u_pl)], .borrowShr ℓ_pl' =>
            iprop(⌜ℓ_pl = ℓ_pl'⌝ ∗ symRawShrTok γt ℓ_pl q u_pl)
          | _, _ => iprop(False)
        else iprop(emp) :=
  ProjResShrCore_ref Bool.true γt R shr ρ τ' v_llbc

@[simp] theorem ProjResShr_refMut (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (ρ : LLBCSharp.RegionVar) (τ_in : LLBCSharp.Ty) (v_llbc : LLBC.Val) :
    ProjResShr (GF := GF) γt R shr (.refMut ρ τ_in) v_llbc =
      if τ_in.hasRef then
        match v_llbc with
        | .borrowMut _ v_in => ProjResShrCore Bool.false γt R shr τ_in v_in
        | _ => iprop(False)
      else iprop(emp) :=
  ProjResShrCore_refMut Bool.true γt R shr ρ τ_in v_llbc

@[simp] theorem ProjResShr_adt (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (s : LLBC.AdtSpec) (v_llbc : LLBC.Val) :
    ProjResShr (GF := GF) γt R shr (.adt s) v_llbc =
      if (adtShrBackIdxs R s).isEmpty then iprop(emp)
      else
        match v_llbc with
        | .adt s_llbc mv ownAux _ =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtProjListShr γt R s entry (entry.projKeyOf mv ownAux))
        | .adtShr s_llbc mv shrAux =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtProjListShr γt R s entry (entry.shrProjKeyOf mv shrAux))
        | _ => iprop(False) := by
  simp [ProjResShrCore_adt]

private theorem ProjResShr_pair_mismatch (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val)
    (h : ∀ v₀ v₁, v ≠ .pair v₀ v₁) :
    ProjResShr (GF := GF) γt R shr (.pair τ₀ τ₁) v = iprop(False) :=
  ProjResShrCore_pair_mismatch Bool.true γt R shr τ₀ τ₁ v h

private theorem ProjResShr_sum_mismatch (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar)
    (shr : ShrList) (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val)
    (hl : ∀ v₀ t, v ≠ .left v₀ t) (hr : ∀ v₁ t, v ≠ .right v₁ t) :
    ProjResShr (GF := GF) γt R shr (.sum τ₀ τ₁) v = iprop(False) :=
  ProjResShrCore_sum_mismatch Bool.true γt R shr τ₀ τ₁ v hl hr

/-- Mutable-kind ADT region indices matching `R` (`regionBackModels[idx]? = some (some m)`). -/
def adtMutBackIdxs (R : List LLBCSharp.RegionVar) (s : LLBC.AdtSpec) : List Nat :=
  (List.range s.regionArgs.length).filter fun idx =>
    match s.regionArgs[idx]?, s.regionBackModels[idx]? with
    | some ρ, some (some _) => R.contains ρ
    | _, _ => Bool.false

private def peelAdtGBRev : List Nat → DataVal → Option (List (Nat × DataVal))
  | [], _ => none
  | [i], gb => some [(i, gb)]
  | i :: rest, .pair gb_rest gb_last =>
      (peelAdtGBRev rest gb_rest).map (fun l => l ++ [(i, gb_last)])
  | _ :: _, _ => none

/-- Peel left-nested `.pair`s of a give-back `DataVal` along `idxs : List Nat`. -/
def peelAdtGB (idxs : List Nat) (gb : DataVal) : Option (List (Nat × DataVal)) :=
  peelAdtGBRev idxs.reverse gb

/-- Separating conjunction of mutable-kind `adtProj` atoms for `s` restricted to `R`. -/
def adtMutProjList (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar) (s : LLBC.AdtSpec)
    {s_llbc : LLBC.AdtSpec} (entry : LLBC.Iris.SemAdtEntry hlc GF s_llbc)
    (key : LLBC.ModelVal) (gb : DataVal) : IProp GF :=
  match peelAdtGB (adtMutBackIdxs R s) gb with
  | some pairs => iprop([∗list] p ∈ pairs, entry.adtProj p.1 γt key p.2)
  | none => iprop(False)

/-- Mutable-borrow / give-back projector residual `ProjResMut` for `(R, τ, v_llbc, gb)`. -/
def ProjResMut (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar) :
    LLBCSharp.Ty → LLBC.Val → DataVal → IProp GF
  | .refMut ρ τ_in, v_llbc, gb =>
      if R.contains ρ then
        match v_llbc with
        | .borrowMut ℓ_pl _ =>
          if τ_in.hasBorrows then
            iprop(∃ (v_in_llbc : LLBC.Val) (shr_in : ShrList),
              (ℓ_pl ↦mut[γt] v_in_llbc) ∗
              symRawShrTokBag γt shr_in ∗
              ⌜SymTyMatchesOwn τ_in v_in_llbc gb ∧
               SymShrTokMatch shr_in (symShrLeaves τ_in v_in_llbc gb)⌝)
          else
            iprop(∃ v_in_llbc : LLBC.Val,
              ⌜τ_in.hasBorrows = Bool.false ∧ OwnPlainValTy τ_in v_in_llbc gb⌝ ∗
              (ℓ_pl ↦mut[γt] v_in_llbc))
        | _ => iprop(False)
      else
        match giveBackDataTy? R τ_in with
        | none => iprop(⌜gb = .lit .unit⌝)
        | some _ =>
          match v_llbc with
          | .borrowMut _ v_snap => ProjResMut γt R τ_in v_snap gb
          | _ => iprop(False)
  | .pair τ₀ τ₁, v_llbc, gb =>
      match giveBackDataTy? R τ₀, giveBackDataTy? R τ₁ with
      | none, none => iprop(⌜gb = .lit .unit⌝)
      | some _, none =>
        match v_llbc with
        | .pair v₀ _ => ProjResMut γt R τ₀ v₀ gb
        | _ => iprop(False)
      | none, some _ =>
        match v_llbc with
        | .pair _ v₁ => ProjResMut γt R τ₁ v₁ gb
        | _ => iprop(False)
      | some _, some _ =>
        match v_llbc, gb with
        | .pair v₀ v₁, .pair gb₀ gb₁ =>
          iprop(ProjResMut γt R τ₀ v₀ gb₀ ∗ ProjResMut γt R τ₁ v₁ gb₁)
        | _, _ => iprop(False)
  | .sum τ₀ τ₁, v_llbc, gb =>
      match giveBackDataTy? R (.sum τ₀ τ₁) with
      | none => iprop(⌜gb = .lit .unit⌝)
      | some _ =>
        match v_llbc, gb with
        | .left v₀ _, .inl gb₀ => ProjResMut γt R τ₀ v₀ gb₀
        | .right v₁ _, .inr gb₁ => ProjResMut γt R τ₁ v₁ gb₁
        | _, _ => iprop(False)
  | .adt s, v_llbc, gb =>
      if (adtMutBackIdxs R s).isEmpty && (giveBackDataTyList? R s.typeArgs).isNone then
        iprop(⌜gb = .lit .unit⌝)
      else if (giveBackDataTyList? R s.typeArgs).isNone then
        match v_llbc with
        | .adt s_llbc mv ownAux _ =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtMutProjList γt R s entry (entry.projKeyOf mv ownAux) gb)
        | .adtShr s_llbc mv shrAux =>
          let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
          iprop(⌜LLBC.AdtSpec.EqUpToRegions s_llbc s⌝ ∗
            adtMutProjList γt R s entry (entry.shrProjKeyOf mv shrAux) gb)
        | _ => iprop(False)
      else iprop(False)
  | .bool, _, gb | .int, _, gb | .unit, _, gb | .rawPtr _, _, gb
  | .unsafeCell _, _, gb | .ref _ _, _, gb =>
      iprop(⌜gb = .lit .unit⌝)

/-- Key-preserving plain-`fupd` sharing of `ownValCells γt a v` using `SemAdtEntry.share_keyed`. -/
theorem shareValCells_keyed {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {v : LLBC.Val}
    (hisLLBC : v.isLLBC = Bool.true) :
    ⊢@{IProp GF} LLBC.Iris.ownValCells γt a v ={E}=∗
      ∃ u_shr, ⌜ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v u_shr⌝ ∗
        LLBC.Iris.shrValCells γt 1 a u_shr := by
  induction v generalizing a with
  | lit l =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; imodintro; iexists (.lit l); dsimp only [LLBC.Iris.shrValCells]; iframe H
    ipureintro; exact .lit l
  | bot τ =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; imodintro; iexists (.bot τ); dsimp only [LLBC.Iris.shrValCells]; iframe H
    ipureintro; exact .bot τ
  | rawPtr bi off =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; imodintro; iexists (.rawPtr bi off); dsimp only [LLBC.Iris.shrValCells]; iframe H
    ipureintro; exact .rawPtr bi off
  | borrowShr ℓ =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; imodintro; iexists (.borrowShr ℓ); dsimp only [LLBC.Iris.shrValCells]; iframe H
    ipureintro; exact .borrowShr ℓ
  | borrowRes ℓ =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; imodintro; iexists (.borrowRes ℓ); dsimp only [LLBC.Iris.shrValCells]; iframe H
    ipureintro; exact .borrowRes ℓ
  | loanMut ℓ τ =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; imodintro; iexists (.loanMut ℓ τ); dsimp only [LLBC.Iris.shrValCells]; iframe H
    ipureintro; exact .loanMut ℓ τ
  | loanShr ℓ v₀ =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; imodintro; iexists (.loanShr ℓ v₀); dsimp only [LLBC.Iris.shrValCells]; iframe H
    ipureintro; exact .loanShr ℓ v₀
  | borrowMut ℓ v ih =>
    simp only [LLBC.Val.isLLBC] at hisLLBC
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%a', #Htok, Hptr, Hv⟩
    imod ih hisLLBC $$ Hv with ⟨%u, %hrel, Hs⟩
    imodintro
    iexists (.borrowMut ℓ u)
    isplit; · ipureintro; exact .borrowMut hrel
    dsimp only [LLBC.Iris.shrValCells]
    iexists a'; iframe Htok Hptr Hs
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at hisLLBC
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Hv₀, Hv₁⟩
    imod ih₀ hisLLBC.1 $$ Hv₀ with ⟨%u₀, %hrel₀, Hs₀⟩
    imod ih₁ hisLLBC.2 $$ Hv₁ with ⟨%u₁, %hrel₁, Hs₁⟩
    imodintro
    iexists (.pair u₀ u₁)
    isplit; · ipureintro; exact .pair hrel₀ hrel₁
    dsimp only [LLBC.Iris.shrValCells]
    rw [hrel₀.to_shareRel.sizeof_eq]
    iframe Hs₀ Hs₁
  | left v τ₁ ih =>
    simp only [LLBC.Val.isLLBC] at hisLLBC
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    imod ih hisLLBC $$ Hv with ⟨%u, %hrel, Hs⟩
    imodintro
    iexists (.left u τ₁)
    isplit; · ipureintro; exact .left hrel
    dsimp only [LLBC.Iris.shrValCells]
    rw [hrel.to_shareRel.sizeof_eq]
    iframe Htag Hs
    iexists pad; iframe Hpad; ipureintro; exact hpad
  | right v τ₀ ih =>
    simp only [LLBC.Val.isLLBC] at hisLLBC
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    imod ih hisLLBC $$ Hv with ⟨%u, %hrel, Hs⟩
    imodintro
    iexists (.right u τ₀)
    isplit; · ipureintro; exact .right hrel
    dsimp only [LLBC.Iris.shrValCells]
    rw [hrel.to_shareRel.sizeof_eq]
    iframe Htag Hs
    iexists pad; iframe Hpad; ipureintro; exact hpad
  | unsafeCell τ cid vs =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%hlen, Hsl, Hauth, Hpark⟩
    imod LLBC.Iris.pcell_share $$ Hsl [] Hauth Hpark with ⟨%γ_sh, #Hcinv, Hown1⟩
    · ipureintro; exact hlen
    imodintro
    iexists (.unsafeCellShr τ cid γ_sh)
    isplit; · ipureintro; exact .unsafeCell hlen
    dsimp only [LLBC.Iris.shrValCells]
    iframe Hcinv Hown1
  | adt s mv aux vs =>
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%hlen, Hsl, Hadt⟩
    imod (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).share_keyed hlen
      $$ [Hsl Hadt] with ⟨%shrAux, %hkey, Hshr⟩
    · iframe Hsl Hadt
    imodintro
    iexists (.adtShr s mv shrAux)
    isplit; · ipureintro; exact .adt hlen hkey
    dsimp only [LLBC.Iris.shrValCells]
    iexact Hshr
  | loc _ _ | ptr _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    dsimp only [LLBC.Iris.ownValCells]; iintro Hfalse; iexfalso; iexact Hfalse

/-- Key-preserving plain-`fupd` unsharing under `↑LLBC.Iris.syncN ⊆ E` using `SemAdtEntry.unshare_keyed`. -/
theorem unshareValCells_keyed {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {u_shr : LLBC.Val}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    ⊢@{IProp GF} LLBC.Iris.shrValCells γt 1 a u_shr ={E}=∗
      ∃ v_own,
        ⌜ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr ∧
          v_own.isLLBC = u_shr.isLLBC ∧
          v_own.hasOuterLoan = u_shr.hasOuterLoan ∧
          v_own.hasNoLoanShr = u_shr.hasNoLoanShr⌝ ∗
        LLBC.Iris.ownValCells γt a v_own := by
  induction u_shr generalizing a with
  | lit l =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro H; imodintro; iexists (.lit l); dsimp only [LLBC.Iris.ownValCells]; iframe H
    ipureintro; exact ⟨.lit l, rfl, rfl, rfl⟩
  | bot τ =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro H; imodintro; iexists (.bot τ); dsimp only [LLBC.Iris.ownValCells]; iframe H
    ipureintro; exact ⟨.bot τ, rfl, rfl, rfl⟩
  | rawPtr bi off =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro H; imodintro; iexists (.rawPtr bi off); dsimp only [LLBC.Iris.ownValCells]; iframe H
    ipureintro; exact ⟨.rawPtr bi off, rfl, rfl, rfl⟩
  | borrowShr ℓ =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro H; imodintro; iexists (.borrowShr ℓ); dsimp only [LLBC.Iris.ownValCells]; iframe H
    ipureintro; exact ⟨.borrowShr ℓ, rfl, rfl, rfl⟩
  | borrowRes ℓ =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro H; imodintro; iexists (.borrowRes ℓ); dsimp only [LLBC.Iris.ownValCells]; iframe H
    ipureintro; exact ⟨.borrowRes ℓ, rfl, rfl, rfl⟩
  | loanMut ℓ τ =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro H; imodintro; iexists (.loanMut ℓ τ); dsimp only [LLBC.Iris.ownValCells]; iframe H
    ipureintro; exact ⟨.loanMut ℓ τ, rfl, rfl, rfl⟩
  | loanShr ℓ v₀ =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro H; imodintro; iexists (.loanShr ℓ v₀); dsimp only [LLBC.Iris.ownValCells]; iframe H
    ipureintro; exact ⟨.loanShr ℓ v₀, rfl, rfl, rfl⟩
  | borrowMut ℓ u ih =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro ⟨%a', #Htok, Hptr, Hs⟩
    imod ih $$ Hs with ⟨%v_own, %hp, Hv⟩
    imodintro
    iexists (.borrowMut ℓ v_own)
    isplit
    · ipureintro
      refine ⟨.borrowMut hp.1, by simp [LLBC.Val.isLLBC, hp.2.1], rfl,
        by simp [LLBC.Val.hasNoLoanShr, hp.2.2.2]⟩
    dsimp only [LLBC.Iris.ownValCells]
    iexists a'; iframe Htok Hptr Hv
  | pair u₀ u₁ ih₀ ih₁ =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro ⟨Hs₀, Hs₁⟩
    imod ih₀ $$ Hs₀ with ⟨%v₀, %hp₀, Hv₀⟩
    imod ih₁ $$ Hs₁ with ⟨%v₁, %hp₁, Hv₁⟩
    imodintro
    iexists (.pair v₀ v₁)
    isplit
    · ipureintro
      refine ⟨.pair hp₀.1 hp₁.1,
        by simp [LLBC.Val.isLLBC, hp₀.2.1, hp₁.2.1],
        by simp [LLBC.Val.hasOuterLoan, hp₀.2.2.1, hp₁.2.2.1],
        by simp [LLBC.Val.hasNoLoanShr, hp₀.2.2.2, hp₁.2.2.2]⟩
    dsimp only [LLBC.Iris.ownValCells]
    rw [hp₀.1.to_shareRel.sizeof_eq]
    iframe Hv₀ Hv₁
  | left u τ₁ ih =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro ⟨Htag, Hs, %pad, %hpad, Hpad⟩
    imod ih $$ Hs with ⟨%v_own, %hp, Hv⟩
    imodintro
    iexists (.left v_own τ₁)
    isplit
    · ipureintro
      refine ⟨.left hp.1, by simp [LLBC.Val.isLLBC, hp.2.1],
        by simp [LLBC.Val.hasOuterLoan, hp.2.2.1], by simp [LLBC.Val.hasNoLoanShr, hp.2.2.2]⟩
    dsimp only [LLBC.Iris.ownValCells]
    rw [hp.1.to_shareRel.sizeof_eq]
    iframe Htag Hv
    iexists pad; iframe Hpad; ipureintro; simpa [hp.1.to_shareRel.sizeof_eq] using hpad
  | right u τ₀ ih =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro ⟨Htag, Hs, %pad, %hpad, Hpad⟩
    imod ih $$ Hs with ⟨%v_own, %hp, Hv⟩
    imodintro
    iexists (.right v_own τ₀)
    isplit
    · ipureintro
      refine ⟨.right hp.1, by simp [LLBC.Val.isLLBC, hp.2.1],
        by simp [LLBC.Val.hasOuterLoan, hp.2.2.1], by simp [LLBC.Val.hasNoLoanShr, hp.2.2.2]⟩
    dsimp only [LLBC.Iris.ownValCells]
    rw [hp.1.to_shareRel.sizeof_eq]
    iframe Htag Hv
    iexists pad; iframe Hpad; ipureintro; simpa [hp.1.to_shareRel.sizeof_eq] using hpad
  | unsafeCellShr τ cid γ_sh =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro ⟨#Hcinv, Hown1⟩
    imod LLBC.Iris.pcell_unshare hsub $$ Hcinv Hown1 with ⟨%vs, %hlen, Hsl, Hauth, Hpark⟩
    imodintro
    iexists (.unsafeCell τ cid vs)
    isplit; · ipureintro; exact ⟨.unsafeCell hlen, rfl, rfl, rfl⟩
    dsimp only [LLBC.Iris.ownValCells]
    isplit; · ipureintro; exact hlen
    iframe Hsl Hauth Hpark
  | adtShr s mv shrAux =>
    dsimp only [LLBC.Iris.shrValCells]
    iintro Hshr
    imod (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).unshare_keyed hsub
      $$ Hshr with ⟨%ownAux', %vs', %hp, Hsl, Hadt⟩
    imodintro
    iexists (.adt s mv ownAux' vs')
    isplit; · ipureintro; exact ⟨.adt hp.1 (fun h => (hp.2 h).symm), rfl, rfl, rfl⟩
    dsimp only [LLBC.Iris.ownValCells]
    isplit; · ipureintro; exact hp.1
    iframe Hsl Hadt
  | loc _ _ | ptr _ | unsafeCell _ _ _ | adt _ _ _ _ =>
    dsimp only [LLBC.Iris.shrValCells]; iintro Hfalse; iexfalso; iexact Hfalse

private theorem adtShrBackIdxs_nonempty_regionArgs {R : List LLBCSharp.RegionVar}
    {s s_llbc : LLBC.AdtSpec}
    (heq : LLBC.AdtSpec.EqUpToRegions s_llbc s)
    (hne : (adtShrBackIdxs R s).isEmpty = Bool.false) :
    s_llbc.regionArgs ≠ [] := by
  have hlen : s_llbc.regionArgs.length = s.regionArgs.length := (adtSpec_eqUpToRegions_fields heq).2.2.2.2.2
  intro hnil
  have hnil' : s.regionArgs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hnil]; rfl)
  simp [adtShrBackIdxs, hnil'] at hne

private theorem adtMutBackIdxs_nonempty_regionArgs {R : List LLBCSharp.RegionVar}
    {s s_llbc : LLBC.AdtSpec}
    (heq : LLBC.AdtSpec.EqUpToRegions s_llbc s)
    (hne : (adtMutBackIdxs R s).isEmpty = Bool.false) :
    s_llbc.regionArgs ≠ [] := by
  have hlen : s_llbc.regionArgs.length = s.regionArgs.length := (adtSpec_eqUpToRegions_fields heq).2.2.2.2.2
  intro hnil
  have hnil' : s.regionArgs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hnil]; rfl)
  simp [adtMutBackIdxs, hnil'] at hne

theorem ShareKeysMatch.projResShrCore_equiv {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {shr : ShrList} {τ : LLBCSharp.Ty} {v_own u_shr : LLBC.Val}
    (h : ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr) :
    ProjResShrCore (GF := GF) allowAdt γt R shr τ v_own ⊣⊢
      ProjResShrCore allowAdt γt R shr τ u_shr := by
  suffices hgen : ∀ (n : Nat) (allowAdt : Bool) (shr : ShrList) (τ : LLBCSharp.Ty)
      (v_own u_shr : LLBC.Val),
      shr.length ≤ n →
      ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr →
      ProjResShrCore (GF := GF) allowAdt γt R shr τ v_own ⊣⊢
        ProjResShrCore allowAdt γt R shr τ u_shr from
    hgen shr.length allowAdt shr τ v_own u_shr (Nat.le_refl _) h
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro allowAdt shr τ
  induction τ generalizing allowAdt shr with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
      intro v_own u_shr _ _; simp
  | ref ρ τ' _ =>
      intro v_own u_shr hlen h
      rw [ProjResShrCore_ref, ProjResShrCore_ref]
      cases h <;> simp <;> split <;> exact .rfl
  | refMut ρ τ_in ih =>
      intro v_own u_shr hlen h
      rw [ProjResShrCore_refMut, ProjResShrCore_refMut]
      cases hhs : τ_in.hasRef
      · simp
      · simp only [↓reduceIte]
        cases h with
        | borrowMut hsub => exact ih Bool.false shr _ _ hlen hsub
        | _ => exact .rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      intro v_own u_shr hlen h
      cases h with
      | pair h₀ h₁ =>
        rw [ProjResShrCore_pair, ProjResShrCore_pair, h₀.splitShrFor_eq]
        cases hsp : splitShrFor τ₀ _ shr with
        | none => exact .rfl
        | some p =>
            rcases p with ⟨shr₀, shr₁⟩
            dsimp only
            dsimp only [splitShrFor] at hsp
            have hhapp := splitShrListFor_eq_some_append _ hsp
            have hle₀_shr : shr₀.length ≤ shr.length := by rw [← hhapp.1]; simp
            have hle₀ : shr₀.length ≤ n := Nat.le_trans hle₀_shr hlen
            have hle₁ : shr₁.length ≤ n := Nat.le_trans hhapp.2 hlen
            exact BI.sep_congr (ih₀ allowAdt shr₀ _ _ hle₀ h₀) (ih₁ allowAdt shr₁ _ _ hle₁ h₁)
      | _ =>
        try rw [ProjResShrCore_pair_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he)]
        try rw [ProjResShrCore_pair_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he)]
        exact .rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
      intro v_own u_shr hlen h
      cases h with
      | left h₀ =>
        rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left]
        exact ih₀ allowAdt shr _ _ hlen h₀
      | right h₁ =>
        rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right]
        exact ih₁ allowAdt shr _ _ hlen h₁
      | _ =>
        try rw [ProjResShrCore_sum_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he) (fun _ _ he => by cases he)]
        try rw [ProjResShrCore_sum_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he) (fun _ _ he => by cases he)]
        exact .rfl
  | adt s =>
    intro v_own u_shr _ h
    rw [ProjResShrCore_adt, ProjResShrCore_adt]
    by_cases hempty : (!allowAdt || (adtShrBackIdxs R s).isEmpty) = Bool.true
    · simp [hempty]
    · have hempty' : (!allowAdt || (adtShrBackIdxs R s).isEmpty) = Bool.false :=
        Bool.eq_false_iff.mpr hempty
      have hne : (adtShrBackIdxs R s).isEmpty = Bool.false := by
        cases allowAdt <;> simp at hempty' ⊢
        exact hempty'
      simp only [hempty', Bool.false_eq_true, ↓reduceIte]
      cases h with
      | adt _ hkey =>
        dsimp only
        constructor
        · iintro ⟨%heq, Hlist⟩
          isplit; · ipureintro; exact heq
          rw [hkey (adtShrBackIdxs_nonempty_regionArgs heq hne)]
          iexact Hlist
        · iintro ⟨%heq, Hlist⟩
          isplit; · ipureintro; exact heq
          rw [← hkey (adtShrBackIdxs_nonempty_regionArgs heq hne)]
          iexact Hlist
      | _ => simp

theorem ShareKeysMatch.projResShr_equiv {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {shr : ShrList} {τ : LLBCSharp.Ty} {v_own u_shr : LLBC.Val}
    (h : ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr) :
    ProjResShr (GF := GF) γt R shr τ v_own ⊣⊢ ProjResShr γt R shr τ u_shr :=
  h.projResShrCore_equiv

theorem ShareKeysMatch.projResMut_equiv {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {v_own u_shr : LLBC.Val} {gb : DataVal}
    (h : ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr) :
    ProjResMut (GF := GF) γt R τ v_own gb ⊣⊢ ProjResMut γt R τ u_shr gb := by
  induction τ generalizing v_own u_shr gb with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => exact .rfl
  | refMut ρ τ_in ih =>
    dsimp only [ProjResMut]
    by_cases hR : R.contains ρ = Bool.true
    · simp only [hR, ↓reduceIte]
      cases h <;> exact .rfl
    · have hRf : R.contains ρ = Bool.false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      cases giveBackDataTy? R τ_in with
      | none => exact .rfl
      | some _ =>
        cases h with
        | borrowMut hsub => exact ih hsub
        | _ => exact .rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    dsimp only [ProjResMut]
    cases giveBackDataTy? R τ₀ <;> cases giveBackDataTy? R τ₁
    · exact .rfl
    · cases h with
      | pair _ h₁ => exact ih₁ h₁
      | _ => simp
    · cases h with
      | pair h₀ _ => exact ih₀ h₀
      | _ => simp
    · cases gb with
      | pair gb₀ gb₁ =>
        cases h with
        | pair h₀ h₁ => exact BI.sep_congr (ih₀ h₀) (ih₁ h₁)
        | _ => exact .rfl
      | _ => cases h <;> exact .rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
    dsimp only [ProjResMut]
    cases giveBackDataTy? R (.sum τ₀ τ₁)
    · exact .rfl
    · cases gb with
      | inl gb₀ =>
        cases h with
        | left h₀ => exact ih₀ h₀
        | _ => exact .rfl
      | inr gb₁ =>
        cases h with
        | right h₁ => exact ih₁ h₁
        | _ => exact .rfl
      | _ => cases h <;> exact .rfl
  | adt s =>
    dsimp only [ProjResMut]
    by_cases h1 : ((adtMutBackIdxs R s).isEmpty && (giveBackDataTyList? R s.typeArgs).isNone) = Bool.true
    · simp [h1]
    · have h1' : ((adtMutBackIdxs R s).isEmpty && (giveBackDataTyList? R s.typeArgs).isNone) = Bool.false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1', Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (giveBackDataTyList? R s.typeArgs).isNone = Bool.true
      · simp only [h2, ↓reduceIte]
        have hne : (adtMutBackIdxs R s).isEmpty = Bool.false := by
          simp only [h2, Bool.and_true] at h1'; exact h1'
        cases h with
        | adt _ hkey =>
          dsimp only
          constructor
          · iintro ⟨%heq, Hlist⟩
            isplit; · ipureintro; exact heq
            rw [hkey (adtMutBackIdxs_nonempty_regionArgs heq hne)]
            iexact Hlist
          · iintro ⟨%heq, Hlist⟩
            isplit; · ipureintro; exact heq
            rw [← hkey (adtMutBackIdxs_nonempty_regionArgs heq hne)]
            iexact Hlist
        | _ => simp
      · have h2' : (giveBackDataTyList? R s.typeArgs).isNone = Bool.false := Bool.eq_false_iff.mpr h2
        simp [h2']

mutual

private theorem tyList_allRegions_length_of_eq : ∀ {l l' : LLBC.TyList},
    LLBC.TyList.EqUpToRegions l l' → l.allRegions.length = l'.allRegions.length
  | _, _, .nil => rfl
  | _, _, .cons hhd htl => by
    simp [LLBC.TyList.allRegions, ty_allRegions_length_of_eq hhd,
      tyList_allRegions_length_of_eq htl]

private theorem adtSpec_allRegions_length_of_eq : ∀ {s s' : LLBC.AdtSpec},
    LLBC.AdtSpec.EqUpToRegions s s' → s.allRegions.length = s'.allRegions.length
  | _, _, .mk hlen hargs => by
    simp [LLBC.AdtSpec.allRegions, hlen, tyList_allRegions_length_of_eq hargs]

private theorem ty_allRegions_length_of_eq : ∀ {τ τ' : LLBC.Ty},
    LLBC.Ty.EqUpToRegions τ τ' → τ.allRegions.length = τ'.allRegions.length
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _ => rfl
  | _, _, .pair h₀ h₁ | _, _, .sum h₀ h₁ => by
    simp [LLBC.Ty.allRegions, ty_allRegions_length_of_eq h₀, ty_allRegions_length_of_eq h₁]
  | _, _, .ref _ _ h | _, _, .refMut _ _ h | _, _, .unsafeCell h => by
    simp [LLBC.Ty.allRegions, ty_allRegions_length_of_eq h]
  | _, _, .adt hadt => adtSpec_allRegions_length_of_eq hadt

end

private theorem eqUpToRegions_allRegions_length {τ τ' : LLBCSharp.Ty}
    (h : LLBCSharp.EqUpToRegions τ τ') : τ.allRegions.length = τ'.allRegions.length := by
  induction h with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.Ty.allRegions, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.Ty.allRegions, ih₀, ih₁]
  | ref _ _ _ ih | refMut _ _ _ ih => simp [LLBCSharp.Ty.allRegions, ih]
  | unsafeCell _ ih => simp [LLBCSharp.Ty.allRegions, ih]
  | adt hadt => exact adtSpec_allRegions_length_of_eq hadt

private theorem symShrLeafCount_eq_of_eqUpToRegions {τ τ' : LLBCSharp.Ty}
    (h : LLBCSharp.EqUpToRegions τ τ') (v : LLBC.Val) :
    symShrLeafCount τ v = symShrLeafCount τ' v := by
  induction h generalizing v with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | ref _ _ _ =>
    cases v <;> rfl
  | refMut _ _ h_in ih =>
    cases v with
    | borrowMut _ v_in =>
      simp only [symShrLeafCount, LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h_in]
      split
      · exact ih v_in
      · rfl
    | _ => rfl
  | pair _ _ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ => simp [symShrLeafCount, ih₀ v₀, ih₁ v₁]
    | _ => rfl
  | sum _ _ ih₀ ih₁ =>
    cases v with
    | left v₀ _ => exact ih₀ v₀
    | right v₁ _ => exact ih₁ v₁
    | _ => rfl

private theorem list_map_append_eq {α β : Type} {f g : α → β} {l₁ l₂ r₁ r₂ : List α}
    (h : l₁.map f ++ l₂.map f = r₁.map g ++ r₂.map g)
    (hlen : l₁.length = r₁.length) :
    l₁.map f = r₁.map g ∧ l₂.map f = r₂.map g := by
  have h1 := congrArg (List.take l₁.length) h
  have h2 := congrArg (List.drop l₁.length) h
  rw [List.take_left' (List.length_map ..), List.take_left' (by simp [hlen])] at h1
  rw [List.drop_left' (List.length_map ..), List.drop_left' (by simp [hlen])] at h2
  exact ⟨h1, h2⟩

private theorem projMaskMatch_pair {τ₀ τ₁ τ₀' τ₁' : LLBCSharp.Ty}
    {R R' : List LLBCSharp.RegionVar}
    (h : LLBCSharp.projMaskMatch (.pair τ₀ τ₁) R (.pair τ₀' τ₁') R' = Bool.true) :
    LLBCSharp.projMaskMatch τ₀ R τ₀' R' = Bool.true ∧
    LLBCSharp.projMaskMatch τ₁ R τ₁' R' = Bool.true := by
  simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    LLBCSharp.Ty.allRegions, List.map_append] at h ⊢
  cases h.1 with | pair h₀ h₁ =>
  have hlen : τ₀.allRegions.length = τ₀'.allRegions.length := eqUpToRegions_allRegions_length h₀
  have hsplit := list_map_append_eq (l₁ := τ₀.allRegions) (r₁ := τ₀'.allRegions) h.2 hlen
  exact ⟨⟨h₀, hsplit.1⟩, ⟨h₁, hsplit.2⟩⟩

private theorem projMaskMatch_sum {τ₀ τ₁ τ₀' τ₁' : LLBCSharp.Ty}
    {R R' : List LLBCSharp.RegionVar}
    (h : LLBCSharp.projMaskMatch (.sum τ₀ τ₁) R (.sum τ₀' τ₁') R' = Bool.true) :
    LLBCSharp.projMaskMatch τ₀ R τ₀' R' = Bool.true ∧
    LLBCSharp.projMaskMatch τ₁ R τ₁' R' = Bool.true := by
  simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    LLBCSharp.Ty.allRegions, List.map_append] at h ⊢
  cases h.1 with | sum h₀ h₁ =>
  have hlen : τ₀.allRegions.length = τ₀'.allRegions.length := eqUpToRegions_allRegions_length h₀
  have hsplit := list_map_append_eq (l₁ := τ₀.allRegions) (r₁ := τ₀'.allRegions) h.2 hlen
  exact ⟨⟨h₀, hsplit.1⟩, ⟨h₁, hsplit.2⟩⟩

private theorem adtShrBackIdxs_eq_of_projMaskMatch {s s' : LLBC.AdtSpec}
    {R R' : List LLBCSharp.RegionVar}
    (heq : LLBC.AdtSpec.EqUpToRegions s s')
    (hmap : s.allRegions.map (fun ρ => R.contains ρ) = s'.allRegions.map (fun ρ => R'.contains ρ)) :
    adtShrBackIdxs R s = adtShrBackIdxs R' s' := by
  have hf := adtSpec_eqUpToRegions_fields heq
  have hlen : s.regionArgs.length = s'.regionArgs.length := hf.2.2.2.2.2
  rw [LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.allRegions_eq, List.map_append, List.map_append] at hmap
  have hsplit := (list_map_append_eq hmap hlen).1
  dsimp only [adtShrBackIdxs]
  rw [hlen]
  congr 1
  funext idx
  by_cases hlt : idx < s'.regionArgs.length
  · have hlt1 : idx < s.regionArgs.length := hlen ▸ hlt
    have hget : R.contains s.regionArgs[idx] = R'.contains s'.regionArgs[idx] := by
      have hg := congrArg (fun l => l[idx]?) hsplit
      have hm1 : idx < (s.regionArgs.map (fun ρ => R.contains ρ)).length := by simpa using hlt1
      have hm2 : idx < (s'.regionArgs.map (fun ρ => R'.contains ρ)).length := by simpa using hlt
      simp only [List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2,
        List.getElem_map, Option.some.injEq] at hg
      exact hg
    simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt, hf.2.2.2.2.1]
    cases s'.regionBackModels[idx]? with
    | none => rfl
    | some bm =>
      cases bm with
      | none => exact hget
      | some _ => rfl
  · have hlt1 : ¬(idx < s.regionArgs.length) := by omega
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hlt1),
      List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

private theorem adtMutBackIdxs_eq_of_projMaskMatch {s s' : LLBC.AdtSpec}
    {R R' : List LLBCSharp.RegionVar}
    (heq : LLBC.AdtSpec.EqUpToRegions s s')
    (hmap : s.allRegions.map (fun ρ => R.contains ρ) = s'.allRegions.map (fun ρ => R'.contains ρ)) :
    adtMutBackIdxs R s = adtMutBackIdxs R' s' := by
  have hf := adtSpec_eqUpToRegions_fields heq
  have hlen : s.regionArgs.length = s'.regionArgs.length := hf.2.2.2.2.2
  rw [LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.allRegions_eq, List.map_append, List.map_append] at hmap
  have hsplit := (list_map_append_eq hmap hlen).1
  dsimp only [adtMutBackIdxs]
  rw [hlen]
  congr 1
  funext idx
  by_cases hlt : idx < s'.regionArgs.length
  · have hlt1 : idx < s.regionArgs.length := hlen ▸ hlt
    have hget : R.contains s.regionArgs[idx] = R'.contains s'.regionArgs[idx] := by
      have hg := congrArg (fun l => l[idx]?) hsplit
      have hm1 : idx < (s.regionArgs.map (fun ρ => R.contains ρ)).length := by simpa using hlt1
      have hm2 : idx < (s'.regionArgs.map (fun ρ => R'.contains ρ)).length := by simpa using hlt
      simp only [List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2,
        List.getElem_map, Option.some.injEq] at hg
      exact hg
    simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt, hf.2.2.2.2.1]
    cases s'.regionBackModels[idx]? with
    | none => rfl
    | some bm =>
      cases bm with
      | none => rfl
      | some _ => exact hget
  · have hlt1 : ¬(idx < s.regionArgs.length) := by omega
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hlt1),
      List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

private theorem projMaskMatch_ref {ρ ρ' : LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty}
    {R R' : List LLBCSharp.RegionVar}
    (h : LLBCSharp.projMaskMatch (.ref ρ τ) R (.ref ρ' τ') R' = Bool.true) :
    R.contains ρ = R'.contains ρ' ∧ LLBCSharp.EqUpToRegions τ τ' ∧
      LLBCSharp.projMaskMatch τ R τ' R' = Bool.true := by
  simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    LLBCSharp.Ty.allRegions, List.map_cons, List.cons.injEq] at h ⊢
  cases h.1 with | ref _ _ h_in =>
  exact ⟨h.2.1, h_in, h_in, h.2.2⟩

private theorem projMaskMatch_refMut {ρ ρ' : LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty}
    {R R' : List LLBCSharp.RegionVar}
    (h : LLBCSharp.projMaskMatch (.refMut ρ τ) R (.refMut ρ' τ') R' = Bool.true) :
    LLBCSharp.EqUpToRegions τ τ' ∧ LLBCSharp.projMaskMatch τ R τ' R' = Bool.true := by
  simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    LLBCSharp.Ty.allRegions, List.map_cons, List.cons.injEq] at h ⊢
  cases h.1 with | refMut _ _ h_in =>
  exact ⟨h_in, h_in, h.2.2⟩

theorem ProjResShrCore_eq_of_projMaskMatch {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R R' : List LLBCSharp.RegionVar} {shr : ShrList} {τ τ' : LLBCSharp.Ty} {v_llbc : LLBC.Val}
    (h : LLBCSharp.projMaskMatch τ R τ' R' = Bool.true) :
    ProjResShrCore (GF := GF) allowAdt γt R shr τ v_llbc ⊣⊢
      ProjResShrCore allowAdt γt R' shr τ' v_llbc := by
  suffices hgen : ∀ (n : Nat) (allowAdt : Bool) (shr : ShrList) (τ τ' : LLBCSharp.Ty)
      (v_llbc : LLBC.Val),
      shr.length ≤ n →
      LLBCSharp.projMaskMatch τ R τ' R' = Bool.true →
      ProjResShrCore (GF := GF) allowAdt γt R shr τ v_llbc ⊣⊢
        ProjResShrCore allowAdt γt R' shr τ' v_llbc from
    hgen shr.length allowAdt shr τ τ' v_llbc (Nat.le_refl _) h
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro allowAdt shr τ
  induction τ generalizing allowAdt shr with
  | bool =>
    intro τ' v_llbc _ h
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; simp
  | int =>
    intro τ' v_llbc _ h
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; simp
  | unit =>
    intro τ' v_llbc _ h
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; simp
  | rawPtr _ =>
    intro τ' v_llbc _ h
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; simp
  | unsafeCell _ =>
    intro τ' v_llbc _ h
    simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    cases h.1; simp
  | refMut ρ τ_in ih =>
    intro τ' v_llbc hlen h
    cases τ' with
    | refMut ρ' τ_in' =>
      obtain ⟨heq_in, hm_in⟩ := projMaskMatch_refMut h
      rw [ProjResShrCore_refMut, ProjResShrCore_refMut, LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions heq_in]
      split
      · cases v_llbc with
        | borrowMut _ v_in => exact ih Bool.false shr τ_in' v_in hlen hm_in
        | _ => exact .rfl
      · exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1
  | ref ρ τ_in _ =>
    intro τ' v_llbc hlen h
    cases τ' with
    | ref ρ' τ_in' =>
      obtain ⟨hR, heq_in, hm_in⟩ := projMaskMatch_ref h
      rw [ProjResShrCore_ref, ProjResShrCore_ref, LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions heq_in, hR]
      cases hhs : τ_in'.hasRef
      · simp
      · simp only [↓reduceIte]
        cases shr with
        | nil => exact .rfl
        | cons x rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          cases v_llbc with
          | borrowShr ℓ_pl' =>
            have hlt : rest.length < n := by simp at hlen; omega
            exact BI.sep_congr .rfl (ih_n rest.length hlt Bool.false rest τ_in τ_in' u_pl (Nat.le_refl _) hm_in)
          | _ => exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro τ' v_llbc hlen h
    cases τ' with
    | pair τ₀' τ₁' =>
      obtain ⟨h₀, h₁⟩ := projMaskMatch_pair h
      have heq₀ : LLBCSharp.EqUpToRegions τ₀ τ₀' := by
        simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h₀
        exact h₀.1
      cases v_llbc with
      | pair v₀ v₁ =>
        rw [ProjResShrCore_pair, ProjResShrCore_pair]
        dsimp only [splitShrFor]
        rw [splitShrListFor_eq_of_eqUpToRegions _ heq₀ v₀ shr]
        cases hsp : splitShrListFor (fun x => x.2.2) τ₀' v₀ shr with
        | none => exact .rfl
        | some p =>
          rcases p with ⟨shr₀, shr₁⟩
          dsimp only
          have hhapp := splitShrListFor_eq_some_append _ hsp
          have hle₀_shr : shr₀.length ≤ shr.length := by rw [← hhapp.1]; simp
          have hle₀ : shr₀.length ≤ n := Nat.le_trans hle₀_shr hlen
          have hle₁ : shr₁.length ≤ n := Nat.le_trans hhapp.2 hlen
          exact BI.sep_congr (ih₀ allowAdt shr₀ τ₀' v₀ hle₀ h₀) (ih₁ allowAdt shr₁ τ₁' v₁ hle₁ h₁)
      | _ =>
        try rw [ProjResShrCore_pair_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he)]
        try rw [ProjResShrCore_pair_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he)]
        exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro τ' v_llbc hlen h
    cases τ' with
    | sum τ₀' τ₁' =>
      obtain ⟨h₀, h₁⟩ := projMaskMatch_sum h
      cases v_llbc with
      | left v₀ _ =>
        rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left]
        exact ih₀ allowAdt shr τ₀' v₀ hlen h₀
      | right v₁ _ =>
        rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right]
        exact ih₁ allowAdt shr τ₁' v₁ hlen h₁
      | _ =>
        try rw [ProjResShrCore_sum_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he) (fun _ _ he => by cases he)]
        try rw [ProjResShrCore_sum_mismatch _ _ _ _ _ _ _ (fun _ _ he => by cases he) (fun _ _ he => by cases he)]
        exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1
  | adt s =>
    intro τ' v_llbc _ h
    cases τ' with
    | adt s' =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        LLBCSharp.Ty.allRegions] at h
      cases h.1 with | adt hadt =>
      have hidxs := adtShrBackIdxs_eq_of_projMaskMatch hadt h.2
      rw [ProjResShrCore_adt, ProjResShrCore_adt, hidxs]
      by_cases hempty : (!allowAdt || (adtShrBackIdxs R' s').isEmpty) = Bool.true
      · simp [hempty]
      · have hempty' : (!allowAdt || (adtShrBackIdxs R' s').isEmpty) = Bool.false :=
          Bool.eq_false_iff.mpr hempty
        simp only [hempty', Bool.false_eq_true, ↓reduceIte]
        cases v_llbc with
        | adt s_llbc mv ownAux vs =>
          dsimp only [adtProjListShr]
          rw [hidxs]
          constructor
          · iintro ⟨%h1, H⟩; isplit; · ipureintro; exact h1.trans hadt
            iexact H
          · iintro ⟨%h1, H⟩; isplit; · ipureintro; exact h1.trans hadt.symm
            iexact H
        | adtShr s_llbc mv shrAux =>
          dsimp only [adtProjListShr]
          rw [hidxs]
          constructor
          · iintro ⟨%h1, H⟩; isplit; · ipureintro; exact h1.trans hadt
            iexact H
          · iintro ⟨%h1, H⟩; isplit; · ipureintro; exact h1.trans hadt.symm
            iexact H
        | _ => exact .rfl
    | _ =>
      simp only [LLBCSharp.projMaskMatch, Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.1

theorem ProjResShr_eq_of_projMaskMatch {γt : LLBC.ThreadId} {R R' : List LLBCSharp.RegionVar}
    {shr : ShrList} {τ τ' : LLBCSharp.Ty} {v_llbc : LLBC.Val}
    (h : LLBCSharp.projMaskMatch τ R τ' R' = Bool.true) :
    ProjResShr (GF := GF) γt R shr τ v_llbc ⊣⊢ ProjResShr γt R' shr τ' v_llbc :=
  ProjResShrCore_eq_of_projMaskMatch h

/-- Key-preservation across `adtMutProjList`: updating `mv`/`ownAux` while keeping
    `projKeyOf` equal leaves `adtMutProjList` identical (`=`). -/
theorem adtMutProjList_keyPres {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {s s_llbc : LLBC.AdtSpec} {mv_old ownAux_old mv_new ownAux_new : LLBC.ModelVal} {gb : DataVal}
    (hkey : (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_new ownAux_new =
      (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_old ownAux_old) :
    adtMutProjList (GF := GF) γt R s (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc)
      ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_new ownAux_new) gb =
    adtMutProjList (GF := GF) γt R s (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc)
      ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_old ownAux_old) gb := by
  rw [hkey]

/-- Key-preservation across `ProjResShrCore` for `.adt s`: updating `mv`/`ownAux` while preserving
    `projKeyOf` leaves `ProjResShrCore` identical (`=`). -/
theorem ProjResShrCore_keyPres_adt {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {shr : ShrList} {s s_llbc : LLBC.AdtSpec}
    {mv_old ownAux_old mv_new ownAux_new : LLBC.ModelVal} {vs_old vs_new : PL.PLVal}
    (hkey : (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_new ownAux_new =
      (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_old ownAux_old) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.adt s) (.adt s_llbc mv_new ownAux_new vs_new) =
    ProjResShrCore (GF := GF) allowAdt γt R shr (.adt s) (.adt s_llbc mv_old ownAux_old vs_old) := by
  rw [ProjResShrCore_adt, ProjResShrCore_adt]
  split
  · rfl
  · dsimp only [adtProjListShr]
    rw [hkey]

/-- Key-preservation across `ProjResShr` for `.adt s`: updating `mv`/`ownAux` while preserving
    `projKeyOf` leaves `ProjResShr` identical (`=`). -/
theorem ProjResShr_keyPres_adt {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {shr : ShrList} {s s_llbc : LLBC.AdtSpec}
    {mv_old ownAux_old mv_new ownAux_new : LLBC.ModelVal} {vs_old vs_new : PL.PLVal}
    (hkey : (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_new ownAux_new =
      (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_old ownAux_old) :
    ProjResShr (GF := GF) γt R shr (.adt s) (.adt s_llbc mv_new ownAux_new vs_new) =
    ProjResShr (GF := GF) γt R shr (.adt s) (.adt s_llbc mv_old ownAux_old vs_old) :=
  ProjResShrCore_keyPres_adt hkey

/-- Key-preservation across `ProjResMut` for `.adt s`: updating `mv`/`ownAux` while preserving
    `projKeyOf` leaves `ProjResMut` identical (`=`). -/
theorem ProjResMut_keyPres_adt {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {s s_llbc : LLBC.AdtSpec}
    {mv_old ownAux_old mv_new ownAux_new : LLBC.ModelVal} {vs_old vs_new : PL.PLVal} {gb : DataVal}
    (hkey : (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_new ownAux_new =
      (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).projKeyOf mv_old ownAux_old) :
    ProjResMut (GF := GF) γt R (.adt s) (.adt s_llbc mv_new ownAux_new vs_new) gb =
    ProjResMut (GF := GF) γt R (.adt s) (.adt s_llbc mv_old ownAux_old vs_old) gb := by
  dsimp only [ProjResMut]
  split
  · rfl
  · split
    · dsimp only [adtMutProjList]
      rw [hkey]
    · rfl

/-- Structural predicate ensuring `τ` contains no ADT nodes with shared back-projection regions
    selected by `R`. -/
def noAdtShrMask (R : List LLBCSharp.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ => noAdtShrMask R τ₀ && noAdtShrMask R τ₁
  | .sum τ₀ τ₁ => noAdtShrMask R τ₀ && noAdtShrMask R τ₁
  | .ref _ τ' => noAdtShrMask R τ'
  | .refMut _ τ_in => noAdtShrMask R τ_in
  | .adt s => (adtShrBackIdxs R s).isEmpty
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ => Bool.true

private theorem symRawShrTok_projResShr_ref_step {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R₀ R₁ : List LLBCSharp.RegionVar}
    (hdisj : ∀ ρ, R₀.contains ρ = Bool.true → R₁.contains ρ = Bool.false)
    (ρ : RegionVar) (τ' : LLBCSharp.Ty) (hv' : DataVal)
    (ℓ_pl ℓ_leaf : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (rest : ShrList)
    (hℓ : ℓ_pl = ℓ_leaf)
    (htail :
      if τ'.hasRef then
        match splitShrFor τ' u_pl rest with
        | some (shr_sub, shr_after) =>
            SymShrTokMatch shr_sub (symShrLeaves τ' u_pl hv') ∧ SymShrTokMatch shr_after []
        | none => False
      else SymShrTokMatch rest [])
    (hrec : τ'.hasRef = Bool.true →
      ∀ shr_sub, splitShrFor τ' u_pl rest = some (shr_sub, []) → rest = shr_sub →
      symRawShrTokBag (GF := GF) γt rest ⊢
        ProjResShrCore Bool.false γt R₀ rest τ' u_pl ∗
          ProjResShrCore Bool.false γt R₁ rest τ' u_pl) :
    symRawShrTokBag (GF := GF) γt ((ℓ_pl, q, u_pl) :: rest) ⊢
      ProjResShrCore allowAdt γt R₀ ((ℓ_pl, q, u_pl) :: rest) (.ref ρ τ') (.borrowShr ℓ_leaf) ∗
      ProjResShrCore allowAdt γt R₁ ((ℓ_pl, q, u_pl) :: rest) (.ref ρ τ') (.borrowShr ℓ_leaf) := by
  subst hℓ
  dsimp only [symRawShrTokBag]
  rw [ProjResShrCore_ref, ProjResShrCore_ref]
  cases hhs : τ'.hasRef
  · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail ⊢
    subst htail
    dsimp only [symRawShrTokBag]
    by_cases h0 : R₀.contains ρ = Bool.true
    · have h1 := hdisj ρ h0
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Htok, Hemp⟩
      isplitl [Htok]
      · isplit
        · ipureintro; trivial
        · iexact Htok
      · iexact Hemp
    · have h0f : R₀.contains ρ = Bool.false := Bool.eq_false_iff.mpr h0
      by_cases h1 : R₁.contains ρ = Bool.true
      · simp only [h0f, h1, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Htok, Hemp⟩
        isplitl [Hemp]
        · iexact Hemp
        · isplit
          · ipureintro; trivial
          · iexact Htok
      · have h1f : R₁.contains ρ = Bool.false := Bool.eq_false_iff.mpr h1
        simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨_, Hemp⟩
        isplitl [Hemp]
        · iexact Hemp
        · iempintro
  · simp only [hhs, ↓reduceIte] at htail ⊢
    cases hsp : splitShrFor τ' u_pl rest with
    | none => rw [hsp] at htail; cases htail
    | some p =>
      rcases p with ⟨shr_sub, shr_after⟩
      rw [hsp] at htail
      dsimp only at htail
      rcases htail with ⟨_, hafter⟩
      rw [SymShrTokMatch.nil_iff] at hafter
      subst hafter
      have happ := (splitShrListFor_eq_some_append _ hsp).1
      rw [List.append_nil] at happ
      have hsub_bag := hrec hhs shr_sub hsp happ.symm
      by_cases h0 : R₀.contains ρ = Bool.true
      · have h1 := hdisj ρ h0
        simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Htok, Hrest⟩
        icases hsub_bag $$ Hrest with ⟨Hp₀, Hp₁⟩
        isplitl [Htok Hp₀]
        · isplitl [Htok]
          · isplit
            · ipureintro; trivial
            · iexact Htok
          · iexact Hp₀
        · isplitl []
          · iempintro
          · iexact Hp₁
      · have h0f : R₀.contains ρ = Bool.false := Bool.eq_false_iff.mpr h0
        by_cases h1 : R₁.contains ρ = Bool.true
        · simp only [h0f, h1, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨Htok, Hrest⟩
          icases hsub_bag $$ Hrest with ⟨Hp₀, Hp₁⟩
          isplitl [Hp₀]
          · isplitl []
            · iempintro
            · iexact Hp₀
          · isplitl [Htok]
            · isplit
              · ipureintro; trivial
              · iexact Htok
            · iexact Hp₁
        · have h1f : R₁.contains ρ = Bool.false := Bool.eq_false_iff.mpr h1
          simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨_, Hrest⟩
          icases hsub_bag $$ Hrest with ⟨Hp₀, Hp₁⟩
          isplitl [Hp₀]
          · isplitl []
            · iempintro
            · iexact Hp₀
          · isplitl []
            · iempintro
            · iexact Hp₁

private theorem symRawShrTokBag_to_projResShr_partition_aux
    {γt : LLBC.ThreadId} {R₀ R₁ : List LLBCSharp.RegionVar}
    (hdisj : ∀ ρ, R₀.contains ρ = Bool.true → R₁.contains ρ = Bool.false) :
    ∀ (n : Nat),
      (∀ (allowAdt : Bool) (shr : ShrList) (τ : LLBCSharp.Ty) (v : LLBC.Val) (hv : DataVal),
        shr.length ≤ n →
        SymTyMatchesOwn τ v hv →
        SymShrTokMatch shr (symShrLeaves τ v hv) →
        (allowAdt = Bool.true → noAdtShrMask R₀ τ = Bool.true) →
        (allowAdt = Bool.true → noAdtShrMask R₁ τ = Bool.true) →
        symRawShrTokBag (GF := GF) γt shr ⊢
          ProjResShrCore allowAdt γt R₀ shr τ v ∗ ProjResShrCore allowAdt γt R₁ shr τ v) ∧
      (∀ (allowAdt : Bool) (shr : ShrList) (τ : LLBCSharp.Ty) (v : LLBC.Val) (hv : DataVal),
        shr.length ≤ n →
        SymTyMatchesShr τ v hv →
        SymShrTokMatch shr (symShrLeaves τ v hv) →
        (allowAdt = Bool.true → noAdtShrMask R₀ τ = Bool.true) →
        (allowAdt = Bool.true → noAdtShrMask R₁ τ = Bool.true) →
        symRawShrTokBag (GF := GF) γt shr ⊢
          ProjResShrCore allowAdt γt R₀ shr τ v ∗ ProjResShrCore allowAdt γt R₁ shr τ v) := by
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  have hshr_part : ∀ (allowAdt : Bool) (shr : ShrList) (τ : LLBCSharp.Ty)
      (v : LLBC.Val) (hv : DataVal),
      shr.length ≤ n →
      SymTyMatchesShr τ v hv →
      SymShrTokMatch shr (symShrLeaves τ v hv) →
      (allowAdt = Bool.true → noAdtShrMask R₀ τ = Bool.true) →
      (allowAdt = Bool.true → noAdtShrMask R₁ τ = Bool.true) →
      symRawShrTokBag (GF := GF) γt shr ⊢
        ProjResShrCore allowAdt γt R₀ shr τ v ∗ ProjResShrCore allowAdt γt R₁ shr τ v := by
    intro allowAdt shr τ v hv hlen hm
    induction hm generalizing allowAdt shr with
    | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ =>
      intro htok _ _
      simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
      subst htok; simp; exact (BI.emp_sep (P := iprop(emp))).mpr
    | adt s _ _ =>
      intro htok hno₀ hno₁
      simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
      subst htok
      rw [ProjResShrCore_adt, ProjResShrCore_adt]
      cases allowAdt with
      | false =>
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        exact (BI.emp_sep (P := iprop(emp))).mpr
      | true =>
        have hn₀ := hno₀ rfl
        have hn₁ := hno₁ rfl
        simp only [noAdtShrMask] at hn₀ hn₁
        simp only [Bool.not_true, Bool.false_or, hn₀, hn₁, ↓reduceIte]
        exact (BI.emp_sep (P := iprop(emp))).mpr
    | @ref ρ τ' ℓ hv' _ =>
      intro htok _ _
      cases shr with
      | nil => simp [symShrLeaves] at htok
      | cons x rest =>
        rcases x with ⟨ℓ_pl, q, u_pl⟩
        simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
        rcases htok with ⟨hℓ, hshr_u, _, htail⟩
        refine symRawShrTok_projResShr_ref_step hdisj ρ τ' hv' ℓ_pl ℓ q u_pl rest hℓ htail ?_
        intro hhs shr_sub hsp happ
        rw [hsp] at htail
        simp only [hhs, ↓reduceIte] at htail
        have hlt : rest.length < n := by simp at hlen; omega
        exact (ih_n rest.length hlt).2 Bool.false rest τ' u_pl hv' (Nat.le_refl _) hshr_u
          (happ ▸ htail.1) (fun h => by cases h) (fun h => by cases h)
    | @refMut ρ τ_in ℓ u_in hv' _ _ _ _ _ _ fshr ih_shr =>
      intro htok _ _
      rw [ProjResShrCore_refMut, ProjResShrCore_refMut]
      dsimp only [symShrLeaves] at htok
      cases hhs : τ_in.hasRef
      · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok ⊢
        subst htok; exact (BI.emp_sep (P := iprop(emp))).mpr
      · simp only [hhs, ↓reduceIte] at htok ⊢
        exact ih_shr (LLBCSharp.Ty.hasBorrows_of_hasRef hhs) Bool.false shr hlen htok (fun h => by cases h) (fun h => by cases h)
    | @pair τ₀ τ₁ u₀ u₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
      intro htok hno₀ hno₁
      have hno₀' : allowAdt = Bool.true →
          noAdtShrMask R₀ τ₀ = Bool.true ∧ noAdtShrMask R₀ τ₁ = Bool.true := by
        intro ha; simpa [noAdtShrMask, Bool.and_eq_true] using hno₀ ha
      have hno₁' : allowAdt = Bool.true →
          noAdtShrMask R₁ τ₀ = Bool.true ∧ noAdtShrMask R₁ τ₁ = Bool.true := by
        intro ha; simpa [noAdtShrMask, Bool.and_eq_true] using hno₁ ha
      simp only [symShrLeaves] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
      have hsp₀ := SymShrTokMatch_splitShrFor_eq_some_of_shr hm₀ htok₀
      dsimp only [splitShrFor] at hsp₀
      have hsplit := splitShrListFor_append_extra (extra := shr₁) _ hsp₀
      rw [List.nil_append] at hsplit
      rw [ProjResShrCore_pair, ProjResShrCore_pair]
      dsimp only [splitShrFor]
      rw [hsplit]
      dsimp only
      have hs₀ := ih₀ allowAdt shr₀ (by simp at hlen; omega) htok₀
        (fun ha => (hno₀' ha).1) (fun ha => (hno₁' ha).1)
      have hs₁ := ih₁ allowAdt shr₁ (by simp at hlen; omega) htok₁
        (fun ha => (hno₀' ha).2) (fun ha => (hno₁' ha).2)
      iintro Hbag
      icases (symRawShrTokBag_append (GF := GF) γt shr₀ shr₁).mp $$ Hbag with ⟨H₀, H₁⟩
      icases hs₀ $$ H₀ with ⟨Hp₀₀, Hp₁₀⟩
      icases hs₁ $$ H₁ with ⟨Hp₀₁, Hp₁₁⟩
      isplitl [Hp₀₀ Hp₀₁]
      · isplitl [Hp₀₀]
        · iexact Hp₀₀
        · iexact Hp₀₁
      · isplitl [Hp₁₀]
        · iexact Hp₁₀
        · iexact Hp₁₁
    | left _ _ ih =>
      intro htok hno₀ hno₁
      rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left]
      exact ih allowAdt shr hlen htok
        (fun ha => by have h := hno₀ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.1)
        (fun ha => by have h := hno₁ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.1)
    | right _ _ ih =>
      intro htok hno₀ hno₁
      rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right]
      exact ih allowAdt shr hlen htok
        (fun ha => by have h := hno₀ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.2)
        (fun ha => by have h := hno₁ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.2)
  refine ⟨?_, hshr_part⟩
  intro allowAdt shr τ v hv hlen hm
  induction hm generalizing allowAdt shr with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ =>
    intro htok _ _
    simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
    subst htok; simp; exact (BI.emp_sep (P := iprop(emp))).mpr
  | adt s _ _ _ =>
    intro htok hno₀ hno₁
    simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
    subst htok
    rw [ProjResShrCore_adt, ProjResShrCore_adt]
    cases allowAdt with
    | false =>
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
      exact (BI.emp_sep (P := iprop(emp))).mpr
    | true =>
      have hn₀ := hno₀ rfl
      have hn₁ := hno₁ rfl
      simp only [noAdtShrMask] at hn₀ hn₁
      simp only [Bool.not_true, Bool.false_or, hn₀, hn₁, ↓reduceIte]
      exact (BI.emp_sep (P := iprop(emp))).mpr
  | @ref ρ τ' ℓ hv' _ =>
    intro htok _ _
    cases shr with
    | nil => simp [symShrLeaves] at htok
    | cons x rest =>
      rcases x with ⟨ℓ_pl, q, u_pl⟩
      simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
      rcases htok with ⟨hℓ, hshr_u, _, htail⟩
      refine symRawShrTok_projResShr_ref_step hdisj ρ τ' hv' ℓ_pl ℓ q u_pl rest hℓ htail ?_
      intro hhs shr_sub hsp happ
      rw [hsp] at htail
      simp only [hhs, ↓reduceIte] at htail
      have hlt : rest.length < n := by simp at hlen; omega
      exact (ih_n rest.length hlt).2 Bool.false rest τ' u_pl hv' (Nat.le_refl _) hshr_u
        (happ ▸ htail.1) (fun h => by cases h) (fun h => by cases h)
  | @refMut ρ τ_in ℓ v_in hv' _ _ _ _ _ _ fshr ih_shr =>
    intro htok _ _
    rw [ProjResShrCore_refMut, ProjResShrCore_refMut]
    dsimp only [symShrLeaves] at htok
    cases hhs : τ_in.hasRef
    · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok ⊢
      subst htok; exact (BI.emp_sep (P := iprop(emp))).mpr
    · simp only [hhs, ↓reduceIte] at htok ⊢
      exact ih_shr (LLBCSharp.Ty.hasBorrows_of_hasRef hhs) Bool.false shr hlen htok (fun h => by cases h) (fun h => by cases h)
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
    intro htok hno₀ hno₁
    have hno₀' : allowAdt = Bool.true →
        noAdtShrMask R₀ τ₀ = Bool.true ∧ noAdtShrMask R₀ τ₁ = Bool.true := by
      intro ha; simpa [noAdtShrMask, Bool.and_eq_true] using hno₀ ha
    have hno₁' : allowAdt = Bool.true →
        noAdtShrMask R₁ τ₀ = Bool.true ∧ noAdtShrMask R₁ τ₁ = Bool.true := by
      intro ha; simpa [noAdtShrMask, Bool.and_eq_true] using hno₁ ha
    simp only [symShrLeaves] at htok
    obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
    have hsp₀ := SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀
    dsimp only [splitShrFor] at hsp₀
    have hsplit := splitShrListFor_append_extra (extra := shr₁) _ hsp₀
    rw [List.nil_append] at hsplit
    rw [ProjResShrCore_pair, ProjResShrCore_pair]
    dsimp only [splitShrFor]
    rw [hsplit]
    dsimp only
    have hs₀ := ih₀ allowAdt shr₀ (by simp at hlen; omega) htok₀
      (fun ha => (hno₀' ha).1) (fun ha => (hno₁' ha).1)
    have hs₁ := ih₁ allowAdt shr₁ (by simp at hlen; omega) htok₁
      (fun ha => (hno₀' ha).2) (fun ha => (hno₁' ha).2)
    iintro Hbag
    icases (symRawShrTokBag_append (GF := GF) γt shr₀ shr₁).mp $$ Hbag with ⟨H₀, H₁⟩
    icases hs₀ $$ H₀ with ⟨Hp₀₀, Hp₁₀⟩
    icases hs₁ $$ H₁ with ⟨Hp₀₁, Hp₁₁⟩
    isplitl [Hp₀₀ Hp₀₁]
    · isplitl [Hp₀₀]
      · iexact Hp₀₀
      · iexact Hp₀₁
    · isplitl [Hp₁₀]
      · iexact Hp₁₀
      · iexact Hp₁₁
  | left _ _ ih =>
    intro htok hno₀ hno₁
    rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left]
    exact ih allowAdt shr hlen htok
      (fun ha => by have h := hno₀ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.1)
      (fun ha => by have h := hno₁ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.1)
  | right _ _ ih =>
    intro htok hno₀ hno₁
    rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right]
    exact ih allowAdt shr hlen htok
      (fun ha => by have h := hno₀ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.2)
      (fun ha => by have h := hno₁ ha; simp only [noAdtShrMask, Bool.and_eq_true] at h; exact h.2)

theorem symRawShrTokBag_to_projResShr_partition_of_own
    {allowAdt : Bool} {γt : LLBC.ThreadId} {R₀ R₁ : List LLBCSharp.RegionVar}
    {shr : ShrList} {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hmatch : SymTyMatchesOwn τ v hv)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv))
    (hdisj : ∀ ρ, R₀.contains ρ = Bool.true → R₁.contains ρ = Bool.false)
    (hnoAdt₀ : allowAdt = Bool.true → noAdtShrMask R₀ τ = Bool.true)
    (hnoAdt₁ : allowAdt = Bool.true → noAdtShrMask R₁ τ = Bool.true) :
    symRawShrTokBag (GF := GF) γt shr ⊢
      ProjResShrCore allowAdt γt R₀ shr τ v ∗ ProjResShrCore allowAdt γt R₁ shr τ v :=
  (symRawShrTokBag_to_projResShr_partition_aux hdisj shr.length).1
    allowAdt shr τ v hv (Nat.le_refl _) hmatch htok hnoAdt₀ hnoAdt₁

theorem symRawShrTokBag_to_projResShr_partition_of_shr
    {allowAdt : Bool} {γt : LLBC.ThreadId} {R₀ R₁ : List LLBCSharp.RegionVar}
    {shr : ShrList} {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hmatch : SymTyMatchesShr τ v hv)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv))
    (hdisj : ∀ ρ, R₀.contains ρ = Bool.true → R₁.contains ρ = Bool.false)
    (hnoAdt₀ : allowAdt = Bool.true → noAdtShrMask R₀ τ = Bool.true)
    (hnoAdt₁ : allowAdt = Bool.true → noAdtShrMask R₁ τ = Bool.true) :
    symRawShrTokBag (GF := GF) γt shr ⊢
      ProjResShrCore allowAdt γt R₀ shr τ v ∗ ProjResShrCore allowAdt γt R₁ shr τ v :=
  (symRawShrTokBag_to_projResShr_partition_aux hdisj shr.length).2
    allowAdt shr τ v hv (Nat.le_refl _) hmatch htok hnoAdt₀ hnoAdt₁

end KeyedProjectors

/-! ## Section 3: Value-Level Ownership (`OwnShrPayload`, `OwnValLoanFrac`, `OwnValFrac`, `OwnVal`) -/

section OwnVal

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Retained-fraction in-place shared-loan payload ownership at physical address `a` with ambient
    positive fraction tree `q_amb : PosFrac`, tracking outgoing shared-borrow permissions
    `f_bor : FracMap` and issued shared-loan fractions `f_loan : FracMap`. -/
def OwnShrPayload (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv)
    (q_amb : PosFrac) (a : PL.Addr) (f_bor f_loan : FracMap)
    (v : LLBCSharp.Val) (v_llbc : LLBC.Val) (hv : DataVal)
    (S_sym : SymCtx := SymCtx.empty) : IProp GF :=
  match v, v_llbc, hv with
  | .lit l, v_llbc, hv =>
      iprop(⌜v_llbc = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l) ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN γt q_amb.val a v_llbc)
  | .rawPtr bi off _, v_llbc, hv =>
      iprop(⌜v_llbc = .rawPtr bi off ∧ hv = .rawPtr bi off ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN γt q_amb.val a v_llbc)
  | .pair v₀ v₁, v_llbc, hv =>
      iprop(∃ v_llbc₀ v_llbc₁ hv₀ hv₁ fb₀ fb₁ fl₀ fl₁,
        ⌜v_llbc = .pair v_llbc₀ v_llbc₁ ∧ hv = .pair hv₀ hv₁ ∧
          f_bor = FracMap.add fb₀ fb₁ ∧ f_loan = FracMap.add fl₀ fl₁⌝ ∗
        OwnShrPayload γt L S ρ (q_amb.step .fst) a fb₀ fl₀ v₀ v_llbc₀ hv₀ S_sym ∗
        OwnShrPayload γt L S ρ (q_amb.step .snd) (a.shift v_llbc₀.sizeof) fb₁ fl₁ v₁ v_llbc₁ hv₁ S_sym)
  | .left v τ₁, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₁_llbc hv₀,
        ⌜v_llbc = .left v_llbc₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ hv = .inl hv₀⌝ ∗
        (a ↦cell{.own q_amb.here} .false) ∗
        OwnShrPayload γt L S ρ (q_amb.step .left) (a.shift 1) f_bor f_loan v v_llbc₀ hv₀ S_sym ∗
        (∃ pad, ⌜pad.length = τ₁_llbc.sizeof - v_llbc₀.sizeof⌝ ∗
          (a.shift (1 + v_llbc₀.sizeof) ↦slice{.own q_amb.here} pad)))
  | .right v τ₀, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₀_llbc hv₀,
        ⌜v_llbc = .right v_llbc₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ hv = .inr hv₀⌝ ∗
        (a ↦cell{.own q_amb.here} .true) ∗
        OwnShrPayload γt L S ρ (q_amb.step .right) (a.shift 1) f_bor f_loan v v_llbc₀ hv₀ S_sym ∗
        (∃ pad, ⌜pad.length = τ₀_llbc.sizeof - v_llbc₀.sizeof⌝ ∗
          (a.shift (1 + v_llbc₀.sizeof) ↦slice{.own q_amb.here} pad)))
  | .bot τ, v_llbc, _ =>
      iprop(∃ τ_llbc,
        ⌜v_llbc = .bot τ_llbc ∧ τ_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN γt q_amb.val a v_llbc)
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
        OwnShrPayload γt L S ρ (q_amb.step .borrowMut) a' f_bor f_loan v v_in_llbc hv S_sym)
  | .loanShr ℓ v, v_llbc, hv =>
      iprop(∃ (q_keep q_out : PosFrac) (v_in_llbc : LLBC.Val) (f_loan_in : FracMap),
        ⌜q_amb = q_keep + q_out ∧
          v_llbc = .loanShr (L ℓ) v_in_llbc ∧
          S ℓ = some (v_in_llbc.stripShrLoans, hv) ∧
          f_loan = FracMap.add (FracMap.single ℓ q_out.toShrFrac) f_loan_in⌝ ∗
        (L ℓ ↦addr a) ∗
        OwnShrPayload γt L S ρ q_keep a f_bor f_loan_in v v_in_llbc hv S_sym)
  | .borrowShr ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac γt (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl) ∗
        shrValCellsN γt q_amb.val a v_llbc)
  | .borrowRes ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac γt (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl) ∗
        shrValCellsN γt q_amb.val a v_llbc)
  | .sym σ τ, v_llbc, hv =>
      iprop(⌜ρ.lookup? (.sym σ) = some hv ∧
        ShrPlainValTy τ v_llbc hv ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN γt q_amb.val a v_llbc)
  | .symB σ τ, v_llbc, hv =>
      iprop(∃ shrOrig,
        ⌜ρ.lookup? (.sym σ) = some hv ∧
          S_sym σ = some (.shared v_llbc shrOrig) ∧
          SymTyMatchesShr τ v_llbc hv ∧
          SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv) ∧
          v_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN γt q_amb.val a v_llbc)
  | .ignored τ, v_llbc, _ =>
      iprop(⌜v_llbc.isLLBC = Bool.true ∧ v_llbc.hasOuterLoan = Bool.false ∧
        v_llbc.hasNoLoanShr = Bool.true ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        shrValCellsN γt q_amb.val a v_llbc)

/-- Value-level ownership with explicit shared-borrow fraction map `f_bor : FracMap` and
    issued shared-loan fraction map `f_loan : FracMap`, bridging `v : LLBCSharp.Val`,
    `v_llbc : LLBC.Val`, and `hv : DataVal`. -/
def OwnValLoanFrac (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv)
    (f_bor f_loan : FracMap) (v : LLBCSharp.Val) (v_llbc : LLBC.Val) (hv : DataVal)
    (S_sym : SymCtx := SymCtx.empty) : IProp GF :=
  match v, v_llbc, hv with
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
        OwnValLoanFrac γt L S ρ fb₀ fl₀ v₀ v_llbc₀ hv₀ S_sym ∗
        OwnValLoanFrac γt L S ρ fb₁ fl₁ v₁ v_llbc₁ hv₁ S_sym)
  | .left v τ₁, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₁_llbc hv₀,
        ⌜v_llbc = .left v_llbc₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ hv = .inl hv₀⌝ ∗
        OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc₀ hv₀ S_sym)
  | .right v τ₀, v_llbc, hv =>
      iprop(∃ v_llbc₀ τ₀_llbc hv₀,
        ⌜v_llbc = .right v_llbc₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ hv = .inr hv₀⌝ ∗
        OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc₀ hv₀ S_sym)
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
        OwnValLoanFrac γt L S ρ f_bor f_loan v v_in_llbc hv S_sym)
  | .loanShr ℓ v, v_llbc, hv =>
      iprop(∃ (q_keep q_out : PosFrac) (a : PL.Addr) (v_in_llbc : LLBC.Val) (f_loan_in : FracMap),
        ⌜(1 : PosFrac) = q_keep + q_out ∧
          v_llbc = .loanShr (L ℓ) v_in_llbc ∧
          S ℓ = some (v_in_llbc.stripShrLoans, hv) ∧
          f_loan = FracMap.add (FracMap.single ℓ q_out.toShrFrac) f_loan_in⌝ ∗
        (L ℓ ↦addr a) ∗
        OwnShrPayload γt L S ρ q_keep a f_bor f_loan_in v v_in_llbc hv S_sym)
  | .borrowShr ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac γt (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl))
  | .borrowRes ℓ _, v_llbc, hv =>
      iprop(∃ (q : PosFrac), ∃ a_pl u_pl hv_s,
        ⌜v_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hv = hv_s ∧
          f_bor = FracMap.single ℓ q.toShrFrac ∧ f_loan = FracMap.empty⌝ ∗
        shrLoanTokFrac γt (L ℓ) q.toShrFrac u_pl ∗ (L ℓ ↦addr a_pl))
  | .sym σ τ, v_llbc, hv =>
      iprop(⌜ρ.lookup? (.sym σ) = some hv ∧
        OwnPlainValTy τ v_llbc hv ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)
  | .symB σ τ, v_llbc, hv =>
      iprop(∃ shrOrig,
        ⌜ρ.lookup? (.sym σ) = some hv ∧
          S_sym σ = some (.owned v_llbc shrOrig) ∧
          SymTyMatchesOwn τ v_llbc hv ∧
          SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv) ∧
          v_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)
  | .ignored τ, v_llbc, _ =>
      iprop(⌜v_llbc.isLLBC = Bool.true ∧ v_llbc.hasOuterLoan = Bool.false ∧
        v_llbc.hasNoLoanShr = Bool.true ∧ v_llbc.sizeof = τ.sizeof ∧
        f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝)

/-- Value-level ownership with explicit fractional shared-borrow accounting `f : FracMap`
    (existentially quantifying the issued shared-loan fraction map `f_loan`). -/
def OwnValFrac (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv)
    (f : FracMap) (v : LLBCSharp.Val) (v_llbc : LLBC.Val) (hv : DataVal)
    (S_sym : SymCtx := SymCtx.empty) : IProp GF :=
  iprop(∃ f_loan, OwnValLoanFrac γt L S ρ f f_loan v v_llbc hv S_sym)

private theorem pointsToCell_split (q₁ q₂ : Qp) (a : PL.Addr) (c : PL.Cell) :
    (a ↦cell{.own (q₁ + q₂)} c) ⊣⊢@{IProp GF}
      (a ↦cell{.own q₁} c) ∗ (a ↦cell{.own q₂} c) :=
  Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} c) q₁ q₂

private theorem sized_slice_split (q₁ q₂ : Qp) (a : PL.Addr) (k : Nat) :
    iprop(∃ pad : PL.PLVal, ⌜pad.length = k⌝ ∗ (a ↦slice{.own (q₁ + q₂)} pad)) ⊣⊢@{IProp GF}
      iprop((∃ pad : PL.PLVal, ⌜pad.length = k⌝ ∗ (a ↦slice{.own q₁} pad)) ∗
        (∃ pad : PL.PLVal, ⌜pad.length = k⌝ ∗ (a ↦slice{.own q₂} pad))) :=
  (LLBC.Iris.fractional_sized_slice (GF := GF) a k).fractional q₁ q₂

theorem shareRel_isLLBC_eq {v_own u_shr : LLBC.Val} (h : LLBC.ShareRel v_own u_shr) :
    u_shr.isLLBC = v_own.isLLBC := by
  induction h <;> simp [LLBC.Val.isLLBC, *]

theorem shareRel_hasOuterLoan_eq {v_own u_shr : LLBC.Val} (h : LLBC.ShareRel v_own u_shr) :
    u_shr.hasOuterLoan = v_own.hasOuterLoan := by
  induction h <;> simp [LLBC.Val.hasOuterLoan, *]

theorem shareRel_hasNoLoanShr_eq {v_own u_shr : LLBC.Val} (h : LLBC.ShareRel v_own u_shr) :
    u_shr.hasNoLoanShr = v_own.hasNoLoanShr := by
  induction h <;> simp [LLBC.Val.hasNoLoanShr, *]

private theorem OwnShrPayload.isLLBC_keep {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {u_shr : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v u_shr hv S_sym ⊢
      ⌜u_shr.isLLBC = Bool.true⌝ ∗ OwnShrPayload γt L S ρ q_amb a f_bor f_loan v u_shr hv S_sym := by
  induction v generalizing q_amb a f_bor f_loan u_shr hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨rfl, hhv, hfb, hfl⟩
    isplit; · ipureintro; rfl
    isplitl []; · ipureintro; exact ⟨rfl, hhv, hfb, hfl⟩
    iexact Hc
  | bot _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%τ_llbc, %hp, Hc⟩
    rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    isplit; · ipureintro; rfl
    iexists τ_llbc; iframe Hc; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
  | loanMut ℓ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%τ_llbc, %hp, #Haddr⟩
    rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    isplit; · ipureintro; rfl
    iexists τ_llbc; iframe Haddr; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr, Hc⟩
    rcases hp with ⟨rfl, hS, hhv, hfb, hfl⟩
    isplit; · ipureintro; rfl
    iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr Hc
    ipureintro; exact ⟨rfl, hS, hhv, hfb, hfl⟩
  | sym _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hlook, hplain, hsz, hfb, hfl⟩
    isplit; · ipureintro; exact hplain.isLLBC
    isplitl []; · ipureintro; exact ⟨hlook, hplain, hsz, hfb, hfl⟩
    iexact Hc
  | symB _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%shrOrig, %hp, Hc⟩
    rcases hp with ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
    isplit; · ipureintro; exact hmatch.isLLBC
    iexists shrOrig; isplitl []; · ipureintro; exact ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
    iexact Hc
  | ignored _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hl, ho, hns, hsz, hfb, hfl⟩
    isplit; · ipureintro; exact hl
    isplitl []; · ipureintro; exact ⟨hl, ho, hns, hsz, hfb, hfl⟩
    iexact Hc
  | borrowMut ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
    subst heq
    icases ih $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists a', v_in; iframe Haddr Hptr Hsub; ipureintro; rfl
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ $$ H₀ with ⟨%hl₀, H₀⟩
    icases ih₁ $$ H₁ with ⟨%hl₁, H₁⟩
    isplit; · ipureintro; simp [LLBC.Val.isLLBC, hl₀, hl₁]
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    iframe H₀ H₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | left _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists u₀, τ', h₀; iframe Htag Hsub Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | right _ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists u₀, τ', h₀; iframe Htag Hsub Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | loanShr ℓ _ ih =>
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    icases ih $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists q_k, q_o, v_in, fl_in; iframe Haddr Hsub
    ipureintro; exact ⟨hq, rfl, hS, hfl⟩

private theorem OwnValLoanFrac.isLLBC_keep {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_own : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_own hv S_sym ⊢
      ⌜v_own.isLLBC = Bool.true⌝ ∗ OwnValLoanFrac γt L S ρ f_bor f_loan v v_own hv S_sym := by
  induction v generalizing f_bor f_loan v_own hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, hhv, hfb, hfl⟩
    isplit <;> ipureintro <;> first | rfl | exact ⟨rfl, hhv, hfb, hfl⟩
  | bot _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%τ_llbc, %hp⟩; rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    isplit; · ipureintro; rfl
    iexists τ_llbc; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
  | loanMut ℓ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%τ_llbc, %hp⟩; rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    isplit; · ipureintro; rfl
    iexists τ_llbc; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
    rcases hp with ⟨rfl, hS, hhv, hfb, hfl⟩
    isplit; · ipureintro; rfl
    iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr
    ipureintro; exact ⟨rfl, hS, hhv, hfb, hfl⟩
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨hlook, hplain, hsz, hfb, hfl⟩
    isplit; · ipureintro; exact hplain.to_ownPlainVal.isLLBC
    ipureintro; exact ⟨hlook, hplain, hsz, hfb, hfl⟩
  | symB _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%shrOrig, %hp⟩; rcases hp with ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
    isplit; · ipureintro; exact hmatch.isLLBC
    iexists shrOrig; ipureintro; exact ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
  | ignored _ =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨hl, ho, hns, hsz, hfb, hfl⟩
    isplit; · ipureintro; exact hl
    ipureintro; exact ⟨hl, ho, hns, hsz, hfb, hfl⟩
  | borrowMut ℓ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %heq, Hsub⟩
    subst heq
    icases ih $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists v_in; iframe Hsub; ipureintro; rfl
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ $$ H₀ with ⟨%hl₀, H₀⟩
    icases ih₁ $$ H₁ with ⟨%hl₁, H₁⟩
    isplit; · ipureintro; simp [LLBC.Val.isLLBC, hl₀, hl₁]
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    iframe H₀ H₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | left _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists u₀, τ', h₀; iframe Hsub; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | right _ _ ih =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists u₀, τ', h₀; iframe Hsub; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | loanShr ℓ _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    icases OwnShrPayload.isLLBC_keep $$ Hsub with ⟨%hl, Hsub⟩
    isplit; · ipureintro; exact hl
    iexists q_k, q_o, a, v_in, fl_in; iframe Haddr Hsub
    ipureintro; exact ⟨hq, rfl, hS, hfl⟩

/-- Synchronous upgrade at `q_amb = 1`: given `LLBC.ShareRel v_own u_shr`, `OwnValLoanFrac` for
    `v_own` combines with `shrValCells γt 1 a u_shr` to produce `OwnShrPayload γt ... 1 a ... u_shr`. -/
theorem OwnShrPayload.of_shareRel {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_own u_shr : LLBC.Val} {hv : DataVal}
    (hrel : LLBC.ShareRel v_own u_shr) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_own hv ∗
      LLBC.Iris.shrValCells γt 1 a u_shr ⊢
      OwnShrPayload γt L S ρ 1 a f_bor f_loan v u_shr hv := by
  induction v generalizing a f_bor f_loan v_own u_shr hv with
  | lit _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    cases hrel
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | rawPtr _ _ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    cases hrel
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | bot _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨⟨%τ_llbc, %hp⟩, Hc⟩
    rcases hp with ⟨rfl, hsz, rfl, rfl⟩
    cases hrel
    iexists τ_llbc; isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | loanMut ℓ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    iintro ⟨⟨%τ_llbc, %hp⟩, Hc⟩
    rcases hp with ⟨rfl, hsz, rfl, rfl⟩
    cases hrel
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    iexists τ_llbc; iframe Hc; ipureintro; exact ⟨rfl, hsz, rfl, rfl⟩
  | borrowShr ℓ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩, Hc⟩
    rcases hp with ⟨rfl, hS, rfl, rfl, rfl⟩
    cases hrel
    iexists q, a_pl, u_pl, hv; iframe Hshr Haddr
    isplitl []; · ipureintro; exact ⟨rfl, hS, rfl, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | borrowRes ℓ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩, Hc⟩
    rcases hp with ⟨rfl, hS, rfl, rfl, rfl⟩
    cases hrel
    iexists q, a_pl, u_pl, hv; iframe Hshr Haddr
    isplitl []; · ipureintro; exact ⟨rfl, hS, rfl, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | sym _ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hlook, hplain, hsz, rfl, rfl⟩
    have hplain_shr := (shareRel_ownPlainValTy_iff_shrPlainValTy hrel).mp hplain
    have hsz_shr : u_shr.sizeof = _ := hrel.sizeof_eq.trans hsz
    isplitl []; · ipureintro; exact ⟨hlook, hplain_shr, hsz_shr, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | symB _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨⟨%shrOrig, %_, %hsym, _⟩, _⟩
    simp [SymCtx.empty] at hsym
  | ignored _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hl, ho, hns, hsz, rfl, rfl⟩
    isplitl []
    · ipureintro
      refine ⟨(shareRel_isLLBC_eq hrel).trans hl, (shareRel_hasOuterLoan_eq hrel).trans ho,
        (shareRel_hasNoLoanShr_eq hrel).trans hns, hrel.sizeof_eq.trans hsz, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | borrowMut ℓ _ ih =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%v_in, %heq, Hv⟩, Hc⟩
    subst heq
    cases hrel with | borrowMut hrel_in =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨%a', #Haddr, Hptr, Hc_in⟩
    iexists a', _
    isplitl []; · ipureintro; rfl
    iframe Haddr Hptr
    iapply ih hrel_in; iframe Hv Hc_in
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_step, PosFrac.one_step]
    iintro ⟨⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, Hv₀, Hv₁⟩, Hc⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    cases hrel with | pair hrel₀ hrel₁ =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨Hc₀, Hc₁⟩
    iexists _, _, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    isplitl [Hv₀ Hc₀]
    · iapply ih₀ hrel₀; iframe Hv₀ Hc₀
    · iapply ih₁ hrel₁; iframe Hv₁ Hc₁
  | left _ _ ih =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%u₀, %τ', %h₀, %hp, Hv⟩, Hc⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hrel with | left hrel₀ =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨Htag, Hc_in, Hpad⟩
    iexists _, τ', h₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iframe Htag Hpad
    iapply ih hrel₀; iframe Hv Hc_in
  | right _ _ ih =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%u₀, %τ', %h₀, %hp, Hv⟩, Hc⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hrel with | right hrel₀ =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨Htag, Hc_in, Hpad⟩
    iexists _, τ', h₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iframe Htag Hpad
    iapply ih hrel₀; iframe Hv Hc_in
  | loanShr ℓ _ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    iintro ⟨⟨%q_k, %q_o, %a', %v_in, %fl_in, %hp, #Haddr', Hsub⟩, Hc⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    cases hrel
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr' Hc with %ha_eq
    subst ha_eq
    iexists q_k, q_o, v_in, fl_in
    iframe Haddr' Hsub
    ipureintro; exact ⟨hq, rfl, hS, hfl⟩

/-- Synchronous splitting at `q_amb = 1`: `OwnShrPayload γt ... 1 a ... u_shr` splits into
    `LLBC.Iris.shrValCells γt 1 a u_shr` and a continuation converting any `v_own` related by
    `LLBC.ShareRel v_own u_shr` into `OwnValLoanFrac γt ... v_own`. -/
theorem OwnShrPayload.split_shrValCells {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {u_shr : LLBC.Val} {hv : DataVal} :
    OwnShrPayload (GF := GF) γt L S ρ 1 a f_bor f_loan v u_shr hv ⊢
      LLBC.Iris.shrValCells γt 1 a u_shr ∗
        (∀ v_own : LLBC.Val, ⌜LLBC.ShareRel v_own u_shr⌝ -∗
          OwnValLoanFrac γt L S ρ f_bor f_loan v v_own hv) := by
  induction v generalizing a f_bor f_loan u_shr hv with
  | lit _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    isplitl [Hc]
    · iapply (shrValCellsN_constQp γt 1 a _).mp; iexact Hc
    · iintro %v_own %hrel; cases hrel; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    isplitl [Hc]
    · iapply (shrValCellsN_constQp γt 1 a _).mp; iexact Hc
    · iintro %v_own %hrel; cases hrel; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | bot _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    iintro ⟨%τ_llbc, %hp, Hc⟩
    rcases hp with ⟨rfl, hsz, rfl, rfl⟩
    isplitl [Hc]
    · iapply (shrValCellsN_constQp γt 1 a _).mp; iexact Hc
    · iintro %v_own %hrel; cases hrel; iexists τ_llbc; ipureintro; exact ⟨rfl, hsz, rfl, rfl⟩
  | loanMut ℓ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%τ_llbc, %hp, #Haddr⟩
    rcases hp with ⟨rfl, hsz, rfl, rfl⟩
    isplitr []
    · dsimp only [LLBC.Iris.shrValCells]; iexact Haddr
    · iintro %v_own %hrel; cases hrel; iexists τ_llbc; ipureintro; exact ⟨rfl, hsz, rfl, rfl⟩
  | borrowShr ℓ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr, Hc⟩
    rcases hp with ⟨rfl, hS, rfl, rfl, rfl⟩
    isplitl [Hc]
    · iapply (shrValCellsN_constQp γt 1 a _).mp; iexact Hc
    · iintro %v_own %hrel; cases hrel
      iexists q, a_pl, u_pl, hv; iframe Hshr Haddr; ipureintro; exact ⟨rfl, hS, rfl, rfl, rfl⟩
  | borrowRes ℓ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr, Hc⟩
    rcases hp with ⟨rfl, hS, rfl, rfl, rfl⟩
    isplitl [Hc]
    · iapply (shrValCellsN_constQp γt 1 a _).mp; iexact Hc
    · iintro %v_own %hrel; cases hrel
      iexists q, a_pl, u_pl, hv; iframe Hshr Haddr; ipureintro; exact ⟨rfl, hS, rfl, rfl, rfl⟩
  | sym _ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hlook, hplain, hsz, rfl, rfl⟩
    isplitl [Hc]
    · iapply (shrValCellsN_constQp γt 1 a _).mp; iexact Hc
    · iintro %v_own %hrel
      have hplain_own := (shareRel_ownPlainValTy_iff_shrPlainValTy hrel).mpr hplain
      have hsz_own : v_own.sizeof = _ := hrel.sizeof_eq.symm.trans hsz
      ipureintro; exact ⟨hlook, hplain_own, hsz_own, rfl, rfl⟩
  | symB _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%shrOrig, %hp, _⟩
    rcases hp with ⟨_, hsym, _⟩
    simp [SymCtx.empty] at hsym
  | ignored _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_val]
    iintro ⟨%hp, Hc⟩
    rcases hp with ⟨hl, ho, hns, hsz, rfl, rfl⟩
    isplitl [Hc]
    · iapply (shrValCellsN_constQp γt 1 a _).mp; iexact Hc
    · iintro %v_own %hrel
      ipureintro
      refine ⟨(shareRel_isLLBC_eq hrel).symm.trans hl,
        (shareRel_hasOuterLoan_eq hrel).symm.trans ho,
        (shareRel_hasNoLoanShr_eq hrel).symm.trans hns,
        hrel.sizeof_eq.symm.trans hsz, rfl, rfl⟩
  | borrowMut ℓ _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨%a', %u_in, %heq, #Haddr, Hptr, Hsub⟩
    subst heq
    icases ih $$ Hsub with ⟨Hc_in, Hwand⟩
    isplitl [Hptr Hc_in]
    · dsimp only [LLBC.Iris.shrValCells]; iexists a'; iframe Haddr Hptr Hc_in
    · iintro %v_own %hrel
      cases hrel with | borrowMut hrel_in =>
      iexists _; isplitl []; · ipureintro; rfl
      · iapply Hwand; ipureintro; exact hrel_in
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_step, PosFrac.one_step]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    icases ih₀ $$ H₀ with ⟨Hc₀, Hw₀⟩
    icases ih₁ $$ H₁ with ⟨Hc₁, Hw₁⟩
    isplitl [Hc₀ Hc₁]
    · dsimp only [LLBC.Iris.shrValCells]; iframe Hc₀ Hc₁
    · iintro %v_own %hrel
      cases hrel with | pair hrel₀ hrel₁ =>
      iexists _, _, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      isplitl [Hw₀]
      · iapply Hw₀; ipureintro; exact hrel₀
      · iapply Hw₁; ipureintro; exact hrel₁
  | left _ _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨Hc, Hw⟩
    isplitl [Htag Hc Hpad]
    · dsimp only [LLBC.Iris.shrValCells]; iframe Htag Hc Hpad
    · iintro %v_own %hrel
      cases hrel with | left hrel₀ =>
      iexists _, τ', h₀
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      · iapply Hw; ipureintro; exact hrel₀
  | right _ _ ih =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases ih $$ Hsub with ⟨Hc, Hw⟩
    isplitl [Htag Hc Hpad]
    · dsimp only [LLBC.Iris.shrValCells]; iframe Htag Hc Hpad
    · iintro %v_own %hrel
      cases hrel with | right hrel₀ =>
      iexists _, τ', h₀
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      · iapply Hw; ipureintro; exact hrel₀
  | loanShr ℓ _ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    isplitr [Hsub]
    · dsimp only [LLBC.Iris.shrValCells]; iexact Haddr
    · iintro %v_own %hrel
      cases hrel
      iexists q_k, q_o, a, v_in, fl_in; iframe Haddr Hsub
      ipureintro; exact ⟨hq, rfl, hS, hfl⟩

/-- Synchronous equivalence at `q_amb = 1` when `LLBC.ShareRel v_llbc v_llbc` holds
    (e.g., for `Freeze` / unshared values). -/
theorem OwnShrPayload.one_equiv_of_shareRel {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hrel : LLBC.ShareRel v_llbc v_llbc) :
    OwnShrPayload (GF := GF) γt L S ρ 1 a f_bor f_loan v v_llbc hv ⊣⊢
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv ∗ LLBC.Iris.shrValCells γt 1 a v_llbc := by
  refine ⟨?_, OwnShrPayload.of_shareRel hrel⟩
  iintro H
  icases OwnShrPayload.split_shrValCells $$ H with ⟨Hc, Hw⟩
  iframe Hc
  iapply Hw; ipureintro; exact hrel

/-- Plain-`fupd` sharing at ANY mask `M`: converts `OwnValLoanFrac γt ... v_own ∗ ownValCells γt a v_own`
    into `∃ u_shr, ⌜LLBC.ShareRel v_own u_shr⌝ ∗ OwnShrPayload γt ... 1 a ... u_shr`. -/
theorem OwnShrPayload.share_from_own {M : CoPset} {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_own : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_own hv ∗
      LLBC.Iris.ownValCells γt a v_own ={M}=∗
      ∃ u_shr, ⌜LLBC.ShareRel v_own u_shr⌝ ∗
        OwnShrPayload γt L S ρ 1 a f_bor f_loan v u_shr hv := by
  iintro ⟨Hv, Hcells⟩
  icases OwnValLoanFrac.isLLBC_keep $$ Hv with ⟨%hisLLBC, Hv⟩
  imod LLBC.Iris.shareValCells_gen (E := M) hisLLBC $$ Hcells with ⟨%u_shr, %hrel, Hshr⟩
  imodintro
  iexists u_shr
  isplit; · ipureintro; exact hrel
  iapply OwnShrPayload.of_shareRel hrel
  iframe Hv Hshr

/-- Plain-`fupd` unsharing under `↑LLBC.Iris.syncN ⊆ M`: converts `OwnShrPayload γt ... 1 a ... u_shr`
    back into `∃ v_own, ⌜LLBC.ShareRel v_own u_shr⌝ ∗ OwnValLoanFrac γt ... v_own ∗ ownValCells γt a v_own`. -/
theorem OwnShrPayload.unshare_to_own {M : CoPset} {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {u_shr : LLBC.Val} {hv : DataVal}
    (hsub : ↑LLBC.Iris.syncN ⊆ M) :
    OwnShrPayload (GF := GF) γt L S ρ 1 a f_bor f_loan v u_shr hv ={M}=∗
      ∃ v_own, ⌜LLBC.ShareRel v_own u_shr⌝ ∗
        OwnValLoanFrac γt L S ρ f_bor f_loan v v_own hv ∗
        LLBC.Iris.ownValCells γt a v_own := by
  iintro Hpay
  icases OwnShrPayload.split_shrValCells $$ Hpay with ⟨Hshr, Hw⟩
  imod LLBC.Iris.unshareValCells_gen (E := M) hsub $$ Hshr with ⟨%v_own, %hp, Hcells⟩
  imodintro
  iexists v_own
  isplit; · ipureintro; exact hp.1
  iframe Hcells
  iapply Hw; ipureintro; exact hp.1

theorem OwnShrPayload.congr_symCtx_of_symB {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym₀ S_sym₁ : SymCtx}
    (hsym : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym₀ ⊣⊢
      OwnShrPayload γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym₁ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    exact .rfl
  | symB σ _ =>
    have hσ := hsym σ (by simp [valContainsSymB])
    dsimp only [OwnShrPayload]; rw [hσ]; exact .rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    have hsym₀ : ∀ σ, valContainsSymB σ v₀ = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simp [valContainsSymB, h])
    have hsym₁ : ∀ σ, valContainsSymB σ v₁ = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simp [valContainsSymB, h])
    dsimp only [OwnShrPayload]
    constructor
    · iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact hp
      isplitl [H₀]
      · iapply (ih₀ hsym₀).mp; iexact H₀
      · iapply (ih₁ hsym₁).mp; iexact H₁
    · iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact hp
      isplitl [H₀]
      · iapply (ih₀ hsym₀).mpr; iexact H₀
      · iapply (ih₁ hsym₁).mpr; iexact H₁
  | left v _ ih =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnShrPayload]
    constructor
    · iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      iexists u₀, τ', h₀; iframe Htag Hpad; isplitl []; · ipureintro; exact hp
      iapply (ih h').mp; iexact Hsub
    · iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      iexists u₀, τ', h₀; iframe Htag Hpad; isplitl []; · ipureintro; exact hp
      iapply (ih h').mpr; iexact Hsub
  | right v _ ih =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnShrPayload]
    constructor
    · iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      iexists u₀, τ', h₀; iframe Htag Hpad; isplitl []; · ipureintro; exact hp
      iapply (ih h').mp; iexact Hsub
    · iintro ⟨%u₀, %τ', %h₀, %hp, Htag, Hsub, Hpad⟩
      iexists u₀, τ', h₀; iframe Htag Hpad; isplitl []; · ipureintro; exact hp
      iapply (ih h').mpr; iexact Hsub
  | borrowMut ℓ v ih =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnShrPayload]
    constructor
    · iintro ⟨%a', %u_in, %hp, #Haddr, Hptr, Hsub⟩
      iexists a', u_in; iframe Haddr Hptr; isplitl []; · ipureintro; exact hp
      iapply (ih h').mp; iexact Hsub
    · iintro ⟨%a', %u_in, %hp, #Haddr, Hptr, Hsub⟩
      iexists a', u_in; iframe Haddr Hptr; isplitl []; · ipureintro; exact hp
      iapply (ih h').mpr; iexact Hsub
  | loanShr ℓ v ih =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnShrPayload]
    constructor
    · iintro ⟨%qk, %qo, %u_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists qk, qo, u_in, fl_in; iframe Haddr; isplitl []; · ipureintro; exact hp
      iapply (ih h').mp; iexact Hsub
    · iintro ⟨%qk, %qo, %u_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists qk, qo, u_in, fl_in; iframe Haddr; isplitl []; · ipureintro; exact hp
      iapply (ih h').mpr; iexact Hsub

theorem OwnValLoanFrac.congr_symCtx_of_symB {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym₀ S_sym₁ : SymCtx}
    (hsym : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym₀ ⊣⊢
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym₁ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    exact .rfl
  | symB σ _ =>
    have hσ := hsym σ (by simp [valContainsSymB])
    dsimp only [OwnValLoanFrac]; rw [hσ]; exact .rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    have hsym₀ : ∀ σ, valContainsSymB σ v₀ = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simp [valContainsSymB, h])
    have hsym₁ : ∀ σ, valContainsSymB σ v₁ = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simp [valContainsSymB, h])
    dsimp only [OwnValLoanFrac]
    constructor
    · iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact hp
      isplitl [H₀]
      · iapply (ih₀ hsym₀).mp; iexact H₀
      · iapply (ih₁ hsym₁).mp; iexact H₁
    · iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
      iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
      isplitl []; · ipureintro; exact hp
      isplitl [H₀]
      · iapply (ih₀ hsym₀).mpr; iexact H₀
      · iapply (ih₁ hsym₁).mpr; iexact H₁
  | left v _ ih =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnValLoanFrac]
    constructor
    · iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact hp
      iapply (ih h').mp; iexact Hsub
    · iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact hp
      iapply (ih h').mpr; iexact Hsub
  | right v _ ih =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnValLoanFrac]
    constructor
    · iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact hp
      iapply (ih h').mp; iexact Hsub
    · iintro ⟨%u₀, %τ', %h₀, %hp, Hsub⟩
      iexists u₀, τ', h₀; isplitl []; · ipureintro; exact hp
      iapply (ih h').mpr; iexact Hsub
  | borrowMut ℓ v ih =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnValLoanFrac]
    constructor
    · iintro ⟨%u_in, %hp, Hsub⟩
      iexists u_in; isplitl []; · ipureintro; exact hp
      iapply (ih h').mp; iexact Hsub
    · iintro ⟨%u_in, %hp, Hsub⟩
      iexists u_in; isplitl []; · ipureintro; exact hp
      iapply (ih h').mpr; iexact Hsub
  | loanShr ℓ v _ =>
    have h' : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ :=
      fun σ h => hsym σ (by simpa [valContainsSymB] using h)
    dsimp only [OwnValLoanFrac]
    constructor
    · iintro ⟨%qk, %qo, %a, %u_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists qk, qo, a, u_in, fl_in; iframe Haddr; isplitl []; · ipureintro; exact hp
      iapply (OwnShrPayload.congr_symCtx_of_symB h').mp; iexact Hsub
    · iintro ⟨%qk, %qo, %a, %u_in, %fl_in, %hp, #Haddr, Hsub⟩
      iexists qk, qo, a, u_in, fl_in; iframe Haddr; isplitl []; · ipureintro; exact hp
      iapply (OwnShrPayload.congr_symCtx_of_symB h').mpr; iexact Hsub

/-- Context transition relation for sharing a value `v` containing owned `.symB` nodes:
    every `.symB σ _` outside `.loanShr` in `v` transitions `.owned v_own shr ↦ .shared u_shr shr`
    preserving `ShareKeysMatch` and `shr`, while outside owned `.symB` nodes of `v`, `S_sym` is unchanged. -/
def ShareSymRel (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) (v : LLBCSharp.Val)
    (S_sym S_sym' : SymCtx) : Prop :=
  (∀ σ, valContainsOwnedSymB σ v = Bool.true →
    ∃ v_own u_shr shr,
      S_sym σ = some (.owned v_own shr) ∧
      S_sym' σ = some (.shared u_shr shr) ∧
      ShareKeysMatch adtEnv v_own u_shr) ∧
  (∀ σ, valContainsOwnedSymB σ v = Bool.false → S_sym' σ = S_sym σ)

/-- Context transition relation for unsharing a value `v` containing owned `.symB` nodes:
    every `.symB σ _` outside `.loanShr` in `v` transitions `.shared u_shr shr ↦ .owned v_own shr`
    preserving `ShareKeysMatch` and `shr`, while outside owned `.symB` nodes of `v`, `S_sym` is unchanged. -/
def UnshareSymRel (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) (v : LLBCSharp.Val)
    (S_sym S_sym' : SymCtx) : Prop :=
  (∀ σ, valContainsOwnedSymB σ v = Bool.true →
    ∃ v_own u_shr shr,
      S_sym σ = some (.shared u_shr shr) ∧
      S_sym' σ = some (.owned v_own shr) ∧
      ShareKeysMatch adtEnv v_own u_shr) ∧
  (∀ σ, valContainsOwnedSymB σ v = Bool.false → S_sym' σ = S_sym σ)

theorem ShareSymRel.refl_of_noSymB {adtEnv : LLBC.Iris.SemAdtEnv hlc GF} {v : LLBCSharp.Val}
    {S_sym : SymCtx} (hnone : ∀ σ, valContainsOwnedSymB σ v = Bool.false) :
    ShareSymRel adtEnv v S_sym S_sym :=
  ⟨fun σ h => by simp [hnone σ] at h, fun _ _ => rfl⟩

theorem UnshareSymRel.refl_of_noSymB {adtEnv : LLBC.Iris.SemAdtEnv hlc GF} {v : LLBCSharp.Val}
    {S_sym : SymCtx} (hnone : ∀ σ, valContainsOwnedSymB σ v = Bool.false) :
    UnshareSymRel adtEnv v S_sym S_sym :=
  ⟨fun σ h => by simp [hnone σ] at h, fun _ _ => rfl⟩

theorem ShareSymRel.projResShrCore_equiv {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (sr : SymReal) (hS_sym : S_sym σ = some sr) :
    ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig ∧
      (ProjResShrCore (GF := GF) allowAdt γt R sr.shrOrig τ sr.lv ⊣⊢
        ProjResShrCore allowAdt γt R sr'.shrOrig τ sr'.lv) := by
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨v_own, u_shr, shr, h1, h2, hk⟩ := hrel.1 σ hc
    rw [h1] at hS_sym; cases hS_sym
    exact ⟨.shared u_shr shr, h2, rfl, hk.projResShrCore_equiv⟩
  · have hf : valContainsOwnedSymB σ v = Bool.false := Bool.eq_false_iff.mpr hc
    exact ⟨sr, (hrel.2 σ hf).trans hS_sym, rfl, .rfl⟩

theorem ShareSymRel.projResShr_equiv {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (sr : SymReal) (hS_sym : S_sym σ = some sr) :
    ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig ∧
      (ProjResShr (GF := GF) γt R sr.shrOrig τ sr.lv ⊣⊢
        ProjResShr γt R sr'.shrOrig τ sr'.lv) :=
  hrel.projResShrCore_equiv σ τ sr hS_sym

theorem ShareSymRel.projResMut_equiv {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (sr : SymReal) (gb : DataVal)
    (hS_sym : S_sym σ = some sr) :
    ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig ∧
      (ProjResMut (GF := GF) γt R τ sr.lv gb ⊣⊢
        ProjResMut γt R τ sr'.lv gb) := by
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨v_own, u_shr, shr, h1, h2, hk⟩ := hrel.1 σ hc
    rw [h1] at hS_sym; cases hS_sym
    exact ⟨.shared u_shr shr, h2, rfl, hk.projResMut_equiv⟩
  · have hf : valContainsOwnedSymB σ v = Bool.false := Bool.eq_false_iff.mpr hc
    exact ⟨sr, (hrel.2 σ hf).trans hS_sym, rfl, .rfl⟩

theorem UnshareSymRel.projResShrCore_equiv {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (sr : SymReal) (hS_sym : S_sym σ = some sr) :
    ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig ∧
      (ProjResShrCore (GF := GF) allowAdt γt R sr.shrOrig τ sr.lv ⊣⊢
        ProjResShrCore allowAdt γt R sr'.shrOrig τ sr'.lv) := by
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨v_own, u_shr, shr, h1, h2, hk⟩ := hrel.1 σ hc
    rw [h1] at hS_sym; cases hS_sym
    exact ⟨.owned v_own shr, h2, rfl, hk.projResShrCore_equiv.symm⟩
  · have hf : valContainsOwnedSymB σ v = Bool.false := Bool.eq_false_iff.mpr hc
    exact ⟨sr, (hrel.2 σ hf).trans hS_sym, rfl, .rfl⟩

theorem UnshareSymRel.projResShr_equiv {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (sr : SymReal) (hS_sym : S_sym σ = some sr) :
    ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig ∧
      (ProjResShr (GF := GF) γt R sr.shrOrig τ sr.lv ⊣⊢
        ProjResShr γt R sr'.shrOrig τ sr'.lv) :=
  hrel.projResShrCore_equiv σ τ sr hS_sym

theorem UnshareSymRel.projResMut_equiv {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (sr : SymReal) (gb : DataVal)
    (hS_sym : S_sym σ = some sr) :
    ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig ∧
      (ProjResMut (GF := GF) γt R τ sr.lv gb ⊣⊢
        ProjResMut γt R τ sr'.lv gb) := by
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨v_own, u_shr, shr, h1, h2, hk⟩ := hrel.1 σ hc
    rw [h1] at hS_sym; cases hS_sym
    exact ⟨.owned v_own shr, h2, rfl, hk.projResMut_equiv.symm⟩
  · have hf : valContainsOwnedSymB σ v = Bool.false := Bool.eq_false_iff.mpr hc
    exact ⟨sr, (hrel.2 σ hf).trans hS_sym, rfl, .rfl⟩

/-- Symbolic-aware plain-`fupd` sharing at ANY mask `M` using `shareValCells_keyed`:
    transitions every `.symB σ _` in `v` from `.owned v_own shr` to `.shared u_shr shr`
    preserving `ShareKeysMatch` and `ProjResShr`/`ProjResMut`. -/
theorem OwnShrPayload.share_from_own_sym {M : CoPset} {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_own : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hlin : valSymBLinear v = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_own hv S_sym ∗
      LLBC.Iris.ownValCells γt a v_own ={M}=∗
      ∃ u_shr S_sym',
        ⌜ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr ∧
          ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym'⌝ ∗
        OwnShrPayload γt L S ρ 1 a f_bor f_loan v u_shr hv S_sym' := by
  induction v generalizing a f_bor f_loan v_own hv S_sym with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    iintro ⟨Hv, Hcells⟩
    icases OwnValLoanFrac.isLLBC_keep $$ Hv with ⟨%hisLLBC, Hv⟩
    imod shareValCells_keyed (E := M) hisLLBC $$ Hcells with ⟨%u_shr, %hk, Hshr⟩
    imodintro
    iexists u_shr, S_sym
    isplit; · ipureintro; exact ⟨hk, ShareSymRel.refl_of_noSymB (fun _ => rfl)⟩
    icases (OwnValLoanFrac.congr_symCtx_of_symB (GF := GF) (γt := γt) (L := L) (S := S)
      (ρ := ρ) (f_bor := f_bor) (f_loan := f_loan) (v_llbc := v_own) (hv := hv)
      (S_sym₀ := S_sym) (S_sym₁ := SymCtx.empty) (fun _ hc => by cases hc)).mp $$ Hv with Hconv
    iapply (OwnShrPayload.congr_symCtx_of_symB (GF := GF) (γt := γt) (L := L) (S := S)
      (ρ := ρ) (q_amb := 1) (a := a) (f_bor := f_bor) (f_loan := f_loan) (v_llbc := u_shr)
      (hv := hv) (S_sym₀ := SymCtx.empty) (S_sym₁ := S_sym) (fun _ hc => by cases hc)).mp
    iapply OwnShrPayload.of_shareRel hk.to_shareRel
    iframe Hshr Hconv
  | loanShr ℓ _ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    iintro ⟨⟨%q_k, %q_o, %a', %v_in, %fl_in, %hp, #Haddr', Hsub⟩, Hcells⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    ieval (dsimp only [LLBC.Iris.ownValCells]) at Hcells
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr' Hcells with %ha_eq
    subst ha_eq
    imodintro
    iexists (.loanShr (L ℓ) v_in), S_sym
    isplit; · ipureintro; exact ⟨.loanShr (L ℓ) v_in, ShareSymRel.refl_of_noSymB (fun _ => rfl)⟩
    iexists q_k, q_o, v_in, fl_in
    iframe Haddr' Hsub
    ipureintro; exact ⟨hq, rfl, hS, hfl⟩
  | symB σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨⟨%shrOrig, %hp⟩, Hcells⟩
    rcases hp with ⟨hlook, hsym, hmatch, htok, hsz, rfl, rfl⟩
    imod shareValCells_keyed (E := M) hmatch.isLLBC $$ Hcells with ⟨%u_shr, %hk, Hshr⟩
    imodintro
    let S_sym' := S_sym.put σ (.shared u_shr shrOrig)
    iexists u_shr, S_sym'
    isplit
    · ipureintro
      refine ⟨hk, ⟨fun σ' hc => ?_, fun σ' hf => ?_⟩⟩
      · simp only [valContainsOwnedSymB, beq_iff_eq] at hc; subst hc
        exact ⟨v_own, u_shr, shrOrig, hsym, SymCtx.put_self _ _ _, hk⟩
      · exact SymCtx.put_ne _ (fun h => by subst h; simp [valContainsOwnedSymB] at hf) _
    dsimp only [OwnShrPayload]
    rw [PosFrac.one_val]
    iexists shrOrig
    isplit
    · ipureintro
      have hmatch_shr := hk.symTyMatches_iff.mp hmatch
      have hleaves := hk.symShrLeaves_eq τ hv
      refine ⟨hlook, SymCtx.put_self _ _ _, hmatch_shr, hleaves ▸ htok,
        hk.to_shareRel.sizeof_eq.trans hsz, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a u_shr).mpr; iexact Hshr
  | left v₀ τ₁ ih =>
    have hlin' : valSymBLinear v₀ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%v_in, %τ₁_l, %hv₀, %hp, Hv⟩, Hcells⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    ieval (dsimp only [LLBC.Iris.ownValCells]) at Hcells
    icases Hcells with ⟨Htag, Hc, Hpad⟩
    imod ih hlin' $$ [Hv Hc] with ⟨%u_in, %S_sym', %hrel, Hpay⟩
    · iframe Hv Hc
    imodintro
    iexists (.left u_in τ₁_l), S_sym'
    isplit
    · ipureintro
      exact ⟨.left hrel.1, hrel.2⟩
    iexists u_in, τ₁_l, hv₀
    isplit; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    rw [hrel.1.to_shareRel.sizeof_eq]
    iframe Htag Hpay Hpad
  | right v₁ τ₀ ih =>
    have hlin' : valSymBLinear v₁ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%v_in, %τ₀_l, %hv₀, %hp, Hv⟩, Hcells⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    ieval (dsimp only [LLBC.Iris.ownValCells]) at Hcells
    icases Hcells with ⟨Htag, Hc, Hpad⟩
    imod ih hlin' $$ [Hv Hc] with ⟨%u_in, %S_sym', %hrel, Hpay⟩
    · iframe Hv Hc
    imodintro
    iexists (.right u_in τ₀_l), S_sym'
    isplit
    · ipureintro
      exact ⟨.right hrel.1, hrel.2⟩
    iexists u_in, τ₀_l, hv₀
    isplit; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    rw [hrel.1.to_shareRel.sizeof_eq]
    iframe Htag Hpay Hpad
  | borrowMut ℓ v₀ ih =>
    have hlin' : valSymBLinear v₀ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%v_in, %heq_v, Hv⟩, Hcells⟩
    subst heq_v
    ieval (dsimp only [LLBC.Iris.ownValCells]) at Hcells
    icases Hcells with ⟨%a', #Haddr, Hptr, Hc⟩
    imod ih hlin' $$ [Hv Hc] with ⟨%u_in, %S_sym', %hrel, Hpay⟩
    · iframe Hv Hc
    imodintro
    iexists (.borrowMut (L ℓ) u_in), S_sym'
    isplit
    · ipureintro; exact ⟨.borrowMut hrel.1, hrel.2⟩
    iexists a', u_in; iframe Haddr Hptr Hpay; ipureintro; rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨hlin₀, hlin₁, hdisj⟩ := valSymBLinear_pair hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_step, PosFrac.one_step]
    iintro ⟨⟨%v_l0, %v_l1, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, Hv₀, Hv₁⟩, Hcells⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    ieval (dsimp only [LLBC.Iris.ownValCells]) at Hcells
    icases Hcells with ⟨Hc₀, Hc₁⟩
    imod ih₀ hlin₀ $$ [Hv₀ Hc₀] with ⟨%u₀, %S_sym₁, %hrel₀, Hpay₀⟩
    · iframe Hv₀ Hc₀
    have hag₁ : ∀ σ, valContainsSymB σ v₁ = Bool.true → S_sym σ = S_sym₁ σ := by
      intro σ hσ₁
      have hf₀ : valContainsOwnedSymB σ v₀ = Bool.false :=
        valContainsOwnedSymB_false_of_symB_false (by
          cases hc₀ : valContainsSymB σ v₀
          · rfl
          · exact absurd hσ₁ (by simp [hdisj σ hc₀]))
      exact (hrel₀.2.2 σ hf₀).symm
    ihave Hv₁' : OwnValLoanFrac (GF := GF) γt L S ρ fb₁ fl₁ v₁ v_l1 hv₁ S_sym₁ $$ [Hv₁]
    · iapply (OwnValLoanFrac.congr_symCtx_of_symB hag₁).mp; iexact Hv₁
    imod ih₁ hlin₁ $$ [Hv₁' Hc₁] with ⟨%u₁, %S_sym₂, %hrel₁, Hpay₁⟩
    · iframe Hv₁' Hc₁
    have hag₀ : ∀ σ, valContainsSymB σ v₀ = Bool.true → S_sym₁ σ = S_sym₂ σ := by
      intro σ hσ₀
      exact (hrel₁.2.2 σ (valContainsOwnedSymB_false_of_symB_false (hdisj σ hσ₀))).symm
    ihave Hpay₀' : OwnShrPayload (GF := GF) γt L S ρ 1 a fb₀ fl₀ v₀ u₀ hv₀ S_sym₂ $$ [Hpay₀]
    · iapply (OwnShrPayload.congr_symCtx_of_symB hag₀).mp; iexact Hpay₀
    imodintro
    iexists (.pair u₀ u₁), S_sym₂
    isplit
    · ipureintro
      refine ⟨.pair hrel₀.1 hrel₁.1, fun σ hc => ?_, fun σ hf => ?_⟩
      · simp only [valContainsOwnedSymB, Bool.or_eq_true] at hc
        rcases hc with hc₀ | hc₁
        · obtain ⟨vo, us, shr, h1, h2, hk⟩ := hrel₀.2.1 σ hc₀
          have h3 := hrel₁.2.2 σ (valContainsOwnedSymB_false_of_symB_false (hdisj σ (valContainsOwnedSymB_imp hc₀)))
          exact ⟨vo, us, shr, h1, h3.trans h2, hk⟩
        · obtain ⟨vo, us, shr, h1, h2, hk⟩ := hrel₁.2.1 σ hc₁
          exact ⟨vo, us, shr, (hag₁ σ (valContainsOwnedSymB_imp hc₁)).symm ▸ h1, h2, hk⟩
      · simp only [valContainsOwnedSymB, Bool.or_eq_false_iff] at hf
        exact (hrel₁.2.2 σ hf.2).trans (hrel₀.2.2 σ hf.1)
    iexists u₀, u₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplit; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hrel₀.1.to_shareRel.sizeof_eq]
    iframe Hpay₀' Hpay₁

/-- Symbolic-aware plain-`fupd` unsharing under `↑LLBC.Iris.syncN ⊆ M` using `unshareValCells_keyed`:
    transitions every `.symB σ _` in `v` from `.shared u_shr shr` to `.owned v_own shr`
    preserving `ShareKeysMatch` and `ProjResShr`/`ProjResMut`. -/
theorem OwnShrPayload.unshare_to_own_sym {M : CoPset} {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {u_shr : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ M) (hlin : valSymBLinear v = Bool.true) :
    OwnShrPayload (GF := GF) γt L S ρ 1 a f_bor f_loan v u_shr hv S_sym ={M}=∗
      ∃ v_own S_sym',
        ⌜ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr ∧
          UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym'⌝ ∗
        OwnValLoanFrac γt L S ρ f_bor f_loan v v_own hv S_sym' ∗
        LLBC.Iris.ownValCells γt a v_own := by
  induction v generalizing a f_bor f_loan u_shr hv S_sym with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    iintro Hpay
    icases (OwnShrPayload.congr_symCtx_of_symB (GF := GF) (γt := γt) (L := L) (S := S)
      (ρ := ρ) (q_amb := 1) (a := a) (f_bor := f_bor) (f_loan := f_loan) (v_llbc := u_shr)
      (hv := hv) (S_sym₀ := S_sym) (S_sym₁ := SymCtx.empty) (fun _ hc => by cases hc)).mp $$ Hpay with Hpay0
    icases OwnShrPayload.split_shrValCells $$ Hpay0 with ⟨Hshr, Hw⟩
    imod unshareValCells_keyed (E := M) hsub $$ Hshr with ⟨%v_own, %hp, Hcells⟩
    imodintro
    iexists v_own, S_sym
    isplit; · ipureintro; exact ⟨hp.1, UnshareSymRel.refl_of_noSymB (fun _ => rfl)⟩
    iframe Hcells
    iapply (OwnValLoanFrac.congr_symCtx_of_symB (GF := GF) (γt := γt) (L := L) (S := S)
      (ρ := ρ) (f_bor := f_bor) (f_loan := f_loan) (v_llbc := v_own) (hv := hv)
      (S_sym₀ := SymCtx.empty) (S_sym₁ := S_sym) (fun _ hc => by cases hc)).mp
    iapply Hw; ipureintro; exact hp.1.to_shareRel
  | loanShr ℓ _ _ =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    imodintro
    iexists (.loanShr (L ℓ) v_in), S_sym
    isplit; · ipureintro; exact ⟨.loanShr (L ℓ) v_in, UnshareSymRel.refl_of_noSymB (fun _ => rfl)⟩
    isplitl [Hsub]
    · iexists q_k, q_o, a, v_in, fl_in; iframe Haddr Hsub; ipureintro; exact ⟨hq, rfl, hS, hfl⟩
    · ieval (dsimp only [LLBC.Iris.ownValCells]); iexact Haddr
  | symB σ τ =>
    dsimp only [OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨%shrOrig, %hp, Hc⟩
    rcases hp with ⟨hlook, hsym, hmatch, htok, hsz, rfl, rfl⟩
    ihave Hshr : LLBC.Iris.shrValCells (GF := GF) γt 1 a u_shr $$ [Hc]
    · iapply (shrValCellsN_constQp γt 1 a u_shr).mp; iexact Hc
    imod unshareValCells_keyed (E := M) hsub $$ Hshr with ⟨%v_own, %hp_u, Hcells⟩
    imodintro
    let S_sym' := S_sym.put σ (.owned v_own shrOrig)
    iexists v_own, S_sym'
    isplit
    · ipureintro
      refine ⟨hp_u.1, ⟨fun σ' hc => ?_, fun σ' hf => ?_⟩⟩
      · simp only [valContainsOwnedSymB, beq_iff_eq] at hc; subst hc
        exact ⟨v_own, u_shr, shrOrig, hsym, SymCtx.put_self _ _ _, hp_u.1⟩
      · exact SymCtx.put_ne _ (fun h => by subst h; simp [valContainsOwnedSymB] at hf) _
    iframe Hcells
    dsimp only [OwnValLoanFrac]
    iexists shrOrig
    ipureintro
    have hmatch_own := hp_u.1.symTyMatches_iff.mpr hmatch
    have hleaves := hp_u.1.symShrLeaves_eq τ hv
    exact ⟨hlook, SymCtx.put_self _ _ _, hmatch_own, hleaves ▸ htok,
      hp_u.1.to_shareRel.sizeof_eq.symm.trans hsz, rfl, rfl⟩
  | left v₀ τ₁ ih =>
    have hlin' : valSymBLinear v₀ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨%u_in, %τ₁_l, %hv₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    imod ih hlin' $$ Hsub with ⟨%v_in, %S_sym', %hrel, Hv, Hcells⟩
    imodintro
    iexists (.left v_in τ₁_l), S_sym'
    isplit; · ipureintro; exact ⟨.left hrel.1, hrel.2⟩
    isplitl [Hv]
    · iexists v_in, τ₁_l, hv₀; iframe Hv; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · ieval (dsimp only [LLBC.Iris.ownValCells])
      rw [hrel.1.to_shareRel.sizeof_eq]; iframe Htag Hcells Hpad
  | right v₁ τ₀ ih =>
    have hlin' : valSymBLinear v₁ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨%u_in, %τ₀_l, %hv₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    imod ih hlin' $$ Hsub with ⟨%v_in, %S_sym', %hrel, Hv, Hcells⟩
    imodintro
    iexists (.right v_in τ₀_l), S_sym'
    isplit; · ipureintro; exact ⟨.right hrel.1, hrel.2⟩
    isplitl [Hv]
    · iexists v_in, τ₀_l, hv₀; iframe Hv; ipureintro; exact ⟨rfl, hsz, rfl⟩
    · ieval (dsimp only [LLBC.Iris.ownValCells])
      rw [hrel.1.to_shareRel.sizeof_eq]; iframe Htag Hcells Hpad
  | borrowMut ℓ v₀ ih =>
    have hlin' : valSymBLinear v₀ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨%a', %u_in, %heq_u, #Haddr, Hptr, Hsub⟩
    subst heq_u
    imod ih hlin' $$ Hsub with ⟨%v_in, %S_sym', %hrel, Hv, Hcells⟩
    imodintro
    iexists (.borrowMut (L ℓ) v_in), S_sym'
    isplit; · ipureintro; exact ⟨.borrowMut hrel.1, hrel.2⟩
    isplitl [Hv]
    · iexists v_in; iframe Hv; ipureintro; rfl
    · ieval (dsimp only [LLBC.Iris.ownValCells])
      iexists a'; iframe Haddr Hptr Hcells
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨hlin₀, hlin₁, hdisj⟩ := valSymBLinear_pair hlin
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    rw [PosFrac.one_step, PosFrac.one_step]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, Hpay₀, Hpay₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    imod ih₀ hlin₀ $$ Hpay₀ with ⟨%v_l0, %S_sym₁, %hrel₀, Hv₀, Hc₀⟩
    have hag₁ : ∀ σ, valContainsSymB σ v₁ = Bool.true → S_sym σ = S_sym₁ σ := by
      intro σ hσ₁
      have hf₀ : valContainsOwnedSymB σ v₀ = Bool.false :=
        valContainsOwnedSymB_false_of_symB_false (by
          cases hc₀ : valContainsSymB σ v₀
          · rfl
          · exact absurd hσ₁ (by simp [hdisj σ hc₀]))
      exact (hrel₀.2.2 σ hf₀).symm
    ihave Hpay₁' : OwnShrPayload (GF := GF) γt L S ρ 1 (a.shift u₀.sizeof) fb₁ fl₁ v₁ u₁ hv₁ S_sym₁ $$ [Hpay₁]
    · iapply (OwnShrPayload.congr_symCtx_of_symB hag₁).mp; iexact Hpay₁
    imod ih₁ hlin₁ $$ Hpay₁' with ⟨%v_l1, %S_sym₂, %hrel₁, Hv₁, Hc₁⟩
    have hag₀ : ∀ σ, valContainsSymB σ v₀ = Bool.true → S_sym₁ σ = S_sym₂ σ := by
      intro σ hσ₀
      exact (hrel₁.2.2 σ (valContainsOwnedSymB_false_of_symB_false (hdisj σ hσ₀))).symm
    ihave Hv₀' : OwnValLoanFrac (GF := GF) γt L S ρ fb₀ fl₀ v₀ v_l0 hv₀ S_sym₂ $$ [Hv₀]
    · iapply (OwnValLoanFrac.congr_symCtx_of_symB hag₀).mp; iexact Hv₀
    imodintro
    iexists (.pair v_l0 v_l1), S_sym₂
    isplit
    · ipureintro
      refine ⟨.pair hrel₀.1 hrel₁.1, fun σ hc => ?_, fun σ hf => ?_⟩
      · simp only [valContainsOwnedSymB, Bool.or_eq_true] at hc
        rcases hc with hc₀ | hc₁
        · obtain ⟨vo, us, shr, h1, h2, hk⟩ := hrel₀.2.1 σ hc₀
          have h3 := hrel₁.2.2 σ (valContainsOwnedSymB_false_of_symB_false (hdisj σ (valContainsOwnedSymB_imp hc₀)))
          exact ⟨vo, us, shr, h1, h3.trans h2, hk⟩
        · obtain ⟨vo, us, shr, h1, h2, hk⟩ := hrel₁.2.1 σ hc₁
          exact ⟨vo, us, shr, (hag₁ σ (valContainsOwnedSymB_imp hc₁)).symm ▸ h1, h2, hk⟩
      · simp only [valContainsOwnedSymB, Bool.or_eq_false_iff] at hf
        exact (hrel₁.2.2 σ hf.2).trans (hrel₀.2.2 σ hf.1)
    isplitl [Hv₀' Hv₁]
    · iexists v_l0, v_l1, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
      iframe Hv₀' Hv₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · ieval (dsimp only [LLBC.Iris.ownValCells])
      rw [hrel₀.1.to_shareRel.sizeof_eq]; iframe Hc₀ Hc₁

/-- Fractional absorption: `OwnShrPayload q_keep` absorbs `shrValCellsN γt q_out.val` of the
    loan-stripped `v_llbc.stripShrLoans` to produce `OwnShrPayload (q_keep + q_out)` with `f_loan`
    unchanged. -/
theorem OwnShrPayload.absorb {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv}
    {q_keep q_out : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_keep a f_bor f_loan v v_llbc hv S_sym ∗
      shrValCellsN γt q_out.val a v_llbc.stripShrLoans ⊢
      OwnShrPayload γt L S ρ (q_keep + q_out) a f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing q_keep q_out a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, hhv, hfb, hfl⟩
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl []; · ipureintro; exact ⟨rfl, hhv, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add γt q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | bot _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%τ_llbc, %hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨rfl, hsz, hfb, hfl⟩
    dsimp only [LLBC.Val.stripShrLoans]
    iexists τ_llbc
    isplitl []; · ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add γt q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | sym _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨hlook, hplain, hsz, hfb, hfl⟩
    rw [hplain.stripShrLoans]
    isplitl []; · ipureintro; exact ⟨hlook, hplain, hsz, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add γt q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | symB _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%shrOrig, %hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
    rw [hmatch.stripShrLoans]
    iexists shrOrig
    isplitl []; · ipureintro; exact ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add γt q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
  | ignored _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hp, Hc₁⟩, Hc₂⟩
    rcases hp with ⟨hl, ho, hns, hsz, hfb, hfl⟩
    rw [LLBC.Val.stripShrLoans_eq_self hns]
    isplitl []; · ipureintro; exact ⟨hl, ho, hns, hsz, hfb, hfl⟩
    rw [show (q_keep + q_out).val = q_keep.val + q_out.val from rfl]
    iapply (shrValCellsN_add γt q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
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
    iapply (shrValCellsN_add γt q_keep.val q_out.val a _).mpr; iframe Hc₁ Hc₂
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

/-- Bounded uniform carving: inside `OwnShrPayload q_amb`, there exists a positive upper bound
    `δ_max` pointwise `≤ q_amb` such that any positive `δ < δ_max` can be uniformly carved out as
    `shrValCells γt δ a v_llbc.stripShrLoans`. -/
theorem OwnShrPayload.carve_bound {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ (δ_max : Qp), ⌜∀ p, δ_max.val ≤ (q_amb.val.fn p).val⌝ ∗
        ∀ (δ : Qp), ⌜δ.val < δ_max.val⌝ -∗
          ∃ (q_keep : PosFrac), ⌜q_amb = q_keep + PosFrac.const δ⌝ ∗
            OwnShrPayload γt L S ρ q_keep a f_bor f_loan v v_llbc hv S_sym ∗
            LLBC.Iris.shrValCells γt δ a v_llbc.stripShrLoans := by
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
    icases (shrValCellsN_add γt q_keep.val (NFrac.constQp δ) a _).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl [Hc₁]
    · isplitl []; · ipureintro; exact ⟨rfl, hhv, hfb, hfl⟩
      · iexact Hc₁
    · iapply (shrValCellsN_constQp γt δ a _).mp; iexact Hc₂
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
    icases (shrValCellsN_add γt q_keep.val (NFrac.constQp δ) a _).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl [Hc₁]
    · iexists τ_llbc; iframe Hc₁; ipureintro; exact ⟨rfl, hsz, hfb, hfl⟩
    · iapply (shrValCellsN_constQp γt δ a _).mp; iexact Hc₂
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
    icases (shrValCellsN_add γt q_keep.val (NFrac.constQp δ) a v_llbc).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    rw [hplain.stripShrLoans]
    isplitl [Hc₁]
    · isplitl []; · ipureintro; exact ⟨hlook, hplain, hsz, hfb, hfl⟩
      · iexact Hc₁
    · iapply (shrValCellsN_constQp γt δ a _).mp; iexact Hc₂
  | symB _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%shrOrig, %hp, Hc⟩
    rcases hp with ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
    obtain ⟨δ_max, hm⟩ := q_amb.exists_lb
    iexists δ_max
    isplitl []; · ipureintro; exact hm
    iintro %δ %hδ
    have hlt : ∀ p, δ.val < (q_amb.val.fn p).val := fun p => by have := hm p; grind
    let q_keep : PosFrac := q_amb.subConst δ hlt
    have hsum : q_amb = q_keep + PosFrac.const δ := q_amb.subConst_add δ hlt
    rw [hsum, show (q_keep + PosFrac.const δ).val = q_keep.val + NFrac.constQp δ from rfl]
    icases (shrValCellsN_add γt q_keep.val (NFrac.constQp δ) a v_llbc).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    rw [hmatch.stripShrLoans]
    isplitl [Hc₁]
    · iexists shrOrig; isplitl []; · ipureintro; exact ⟨hlook, hsym, hmatch, htok, hsz, hfb, hfl⟩
      · iexact Hc₁
    · iapply (shrValCellsN_constQp γt δ a _).mp; iexact Hc₂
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
    icases (shrValCellsN_add γt q_keep.val (NFrac.constQp δ) a v_llbc).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    rw [LLBC.Val.stripShrLoans_eq_self hns]
    isplitl [Hc₁]
    · isplitl []; · ipureintro; exact ⟨hl, ho, hns, hsz, hfb, hfl⟩
      · iexact Hc₁
    · iapply (shrValCellsN_constQp γt δ a _).mp; iexact Hc₂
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
    icases (shrValCellsN_add γt q_keep.val (NFrac.constQp δ) a _).mp $$ Hc with ⟨Hc₁, Hc₂⟩
    iexists q_keep
    isplitl []; · ipureintro; rfl
    dsimp only [LLBC.Val.stripShrLoans]
    isplitl [Hshr Hc₁]
    · iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr Hc₁
      ipureintro; exact ⟨rfl, hS, hhv, hfb, hfl⟩
    · iapply (shrValCellsN_constQp γt δ a _).mp; iexact Hc₂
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
theorem OwnShrPayload.carve {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ (δ : Qp) (q_keep : PosFrac), ⌜q_amb = q_keep + PosFrac.const δ⌝ ∗
        OwnShrPayload γt L S ρ q_keep a f_bor f_loan v v_llbc hv S_sym ∗
        LLBC.Iris.shrValCells γt δ a v_llbc.stripShrLoans := by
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

/-- Pure structural/typed correspondence between `v : LLBCSharp.Val`, loan-free shared `u_pl : LLBC.Val`
    (`u_pl = v_llbc.stripShrLoans` inside a shared payload), and `hv : DataVal`, using
    `ShrPlainValTy` at `.sym` nodes. -/
def ValMatchesLLBCShr (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv)
    (v : LLBCSharp.Val) (u_pl : LLBC.Val) (hv : DataVal)
    (S_sym : SymCtx := SymCtx.empty) : Prop :=
  match v, u_pl, hv with
  | .lit l, u_pl, hv =>
      u_pl = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l)
  | .rawPtr bi off _, u_pl, hv =>
      u_pl = .rawPtr bi off ∧ hv = .rawPtr bi off
  | .pair v₀ v₁, u_pl, hv =>
      ∃ v_llbc₀ v_llbc₁ hv₀ hv₁,
        u_pl = .pair v_llbc₀ v_llbc₁ ∧ hv = .pair hv₀ hv₁ ∧
        ValMatchesLLBCShr L S ρ v₀ v_llbc₀ hv₀ S_sym ∧ ValMatchesLLBCShr L S ρ v₁ v_llbc₁ hv₁ S_sym
  | .left v τ₁, u_pl, hv =>
      ∃ v_llbc₀ τ₁_llbc hv₀,
        u_pl = .left v_llbc₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ hv = .inl hv₀ ∧
        ValMatchesLLBCShr L S ρ v v_llbc₀ hv₀ S_sym
  | .right v τ₀, u_pl, hv =>
      ∃ v_llbc₀ τ₀_llbc hv₀,
        u_pl = .right v_llbc₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ hv = .inr hv₀ ∧
        ValMatchesLLBCShr L S ρ v v_llbc₀ hv₀ S_sym
  | .bot τ, u_pl, _ =>
      ∃ τ_llbc, u_pl = .bot τ_llbc ∧ τ_llbc.sizeof = τ.sizeof
  | .loanMut ℓ τ, u_pl, _ =>
      ∃ τ_llbc, u_pl = .loanMut (L ℓ) τ_llbc ∧ τ_llbc.sizeof = τ.sizeof
  | .borrowMut ℓ v, u_pl, hv =>
      ∃ v_in_llbc, u_pl = .borrowMut (L ℓ) v_in_llbc ∧ ValMatchesLLBCShr L S ρ v v_in_llbc hv S_sym
  | .loanShr ℓ v, u_pl, hv =>
      S ℓ = some (u_pl, hv) ∧ ValMatchesLLBCShr L S ρ v u_pl hv S_sym
  | .borrowShr ℓ _, u_pl, hv =>
      ∃ u_s, u_pl = .borrowShr (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .borrowRes ℓ _, u_pl, hv =>
      ∃ u_s, u_pl = .borrowRes (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .sym σ τ, u_pl, hv =>
      ρ.lookup? (.sym σ) = some hv ∧ ShrPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof
  | .symB σ τ, u_pl, hv =>
      ∃ shrOrig,
        ρ.lookup? (.sym σ) = some hv ∧
        S_sym σ = some (.shared u_pl shrOrig) ∧
        SymTyMatchesShr τ u_pl hv ∧
        SymShrTokMatch shrOrig (symShrLeaves τ u_pl hv) ∧
        u_pl.sizeof = τ.sizeof
  | .ignored τ, u_pl, _ =>
      u_pl.isLLBC = Bool.true ∧ u_pl.hasOuterLoan = Bool.false ∧
        u_pl.hasNoLoanShr = Bool.true ∧ u_pl.sizeof = τ.sizeof

/-- Pure structural/typed correspondence between owned `v : LLBCSharp.Val`, loan-free `u_pl : LLBC.Val`
    (`u_pl = v_llbc.stripShrLoans`), and `hv : DataVal`, using `OwnPlainValTy` at top-level `.sym`
    nodes and `ValMatchesLLBCShr` inside `.loanShr`. -/
def ValMatchesLLBCOwn (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv)
    (v : LLBCSharp.Val) (u_pl : LLBC.Val) (hv : DataVal)
    (S_sym : SymCtx := SymCtx.empty) : Prop :=
  match v, u_pl, hv with
  | .lit l, u_pl, hv =>
      u_pl = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l)
  | .rawPtr bi off _, u_pl, hv =>
      u_pl = .rawPtr bi off ∧ hv = .rawPtr bi off
  | .pair v₀ v₁, u_pl, hv =>
      ∃ v_llbc₀ v_llbc₁ hv₀ hv₁,
        u_pl = .pair v_llbc₀ v_llbc₁ ∧ hv = .pair hv₀ hv₁ ∧
        ValMatchesLLBCOwn L S ρ v₀ v_llbc₀ hv₀ S_sym ∧ ValMatchesLLBCOwn L S ρ v₁ v_llbc₁ hv₁ S_sym
  | .left v τ₁, u_pl, hv =>
      ∃ v_llbc₀ τ₁_llbc hv₀,
        u_pl = .left v_llbc₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧ hv = .inl hv₀ ∧
        ValMatchesLLBCOwn L S ρ v v_llbc₀ hv₀ S_sym
  | .right v τ₀, u_pl, hv =>
      ∃ v_llbc₀ τ₀_llbc hv₀,
        u_pl = .right v_llbc₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧ hv = .inr hv₀ ∧
        ValMatchesLLBCOwn L S ρ v v_llbc₀ hv₀ S_sym
  | .bot τ, u_pl, _ =>
      ∃ τ_llbc, u_pl = .bot τ_llbc ∧ τ_llbc.sizeof = τ.sizeof
  | .loanMut ℓ τ, u_pl, _ =>
      ∃ τ_llbc, u_pl = .loanMut (L ℓ) τ_llbc ∧ τ_llbc.sizeof = τ.sizeof
  | .borrowMut ℓ v, u_pl, hv =>
      ∃ v_in_llbc, u_pl = .borrowMut (L ℓ) v_in_llbc ∧ ValMatchesLLBCOwn L S ρ v v_in_llbc hv S_sym
  | .loanShr ℓ v, u_pl, hv =>
      S ℓ = some (u_pl, hv) ∧ ValMatchesLLBCShr L S ρ v u_pl hv S_sym
  | .borrowShr ℓ _, u_pl, hv =>
      ∃ u_s, u_pl = .borrowShr (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .borrowRes ℓ _, u_pl, hv =>
      ∃ u_s, u_pl = .borrowRes (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .sym σ τ, u_pl, hv =>
      ρ.lookup? (.sym σ) = some hv ∧ OwnPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof
  | .symB σ τ, u_pl, hv =>
      ∃ shrOrig,
        ρ.lookup? (.sym σ) = some hv ∧
        S_sym σ = some (.owned u_pl shrOrig) ∧
        SymTyMatchesOwn τ u_pl hv ∧
        SymShrTokMatch shrOrig (symShrLeaves τ u_pl hv) ∧
        u_pl.sizeof = τ.sizeof
  | .ignored τ, u_pl, _ =>
      u_pl.isLLBC = Bool.true ∧ u_pl.hasOuterLoan = Bool.false ∧
        u_pl.hasNoLoanShr = Bool.true ∧ u_pl.sizeof = τ.sizeof

abbrev ValMatchesLLBC := ValMatchesLLBCOwn

namespace ValMatchesLLBCShr

theorem sizeof_eq {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (h : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) : u_pl.sizeof = v.sizeof := by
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
  | symB _ _ => rcases h with ⟨_, _, _, _, _, hsz⟩; exact hsz
  | ignored _ => rcases h with ⟨_, _, _, hsz⟩; exact hsz

theorem isLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (h : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) : u_pl.isLLBC = Bool.true := by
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
  | sym _ _ => rcases h with ⟨_, hp, _⟩; exact hp.isLLBC
  | symB _ _ => rcases h with ⟨_, _, _, hp, _, _⟩; exact hp.isLLBC
  | ignored _ => rcases h with ⟨hl, _⟩; exact hl

theorem hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (h : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) : u_pl.hasNoLoanShr = Bool.true := by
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
  | sym _ _ => rcases h with ⟨_, hp, _⟩; exact hp.hasNoLoanShr
  | symB _ _ => rcases h with ⟨_, _, _, hp, _, _⟩; exact hp.hasNoLoanShr
  | ignored _ => rcases h with ⟨_, _, hns, _⟩; exact hns

theorem congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ))
    (h : ValMatchesLLBCShr L S ρ₀ v u_pl hv S_sym) : ValMatchesLLBCShr L S ρ₁ v u_pl hv S_sym := by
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
  | symB σ _ =>
    rcases h with ⟨shr, hlook, hs, hp, htok, hsz⟩
    exact ⟨shr, (hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hs, hp, htok, hsz⟩

theorem congr_symCtx {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym₀ S_sym₁ : SymCtx}
    (hsym : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ)
    (h : ValMatchesLLBCShr L S ρ v u_pl hv S_sym₀) : ValMatchesLLBCShr L S ρ v u_pl hv S_sym₁ := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => exact h
  | symB σ _ =>
    rcases h with ⟨shr, hlook, hs, hp, htok, hsz⟩
    exact ⟨shr, hlook, (hsym σ (by simp [valContainsSymB])).symm.trans hs, hp, htok, hsz⟩
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ (fun σ hc => hsym σ (by simp [valContainsSymB, hc])) hm₀,
      ih₁ (fun σ hc => hsym σ (by simp [valContainsSymB, hc])) hm₁⟩
  | left _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun σ hc => hsym σ (by simpa [valContainsSymB] using hc)) hm₀⟩
  | right _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun σ hc => hsym σ (by simpa [valContainsSymB] using hc)) hm₀⟩
  | borrowMut _ _ ih =>
    rcases h with ⟨u₀, rfl, hm₀⟩; exact ⟨u₀, rfl, ih hsym hm₀⟩
  | loanShr _ _ ih =>
    exact ⟨h.1, ih hsym h.2⟩

theorem congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (h : ValMatchesLLBCShr L₀ S ρ v u_pl hv S_sym) : ValMatchesLLBCShr L₁ S ρ v u_pl hv S_sym := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => exact h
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

theorem congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBCShr L S₀ ρ v u_pl hv S_sym) : ValMatchesLLBCShr L S₁ ρ v u_pl hv S_sym := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => exact h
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

theorem congr_LS {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBCShr L₀ S₀ ρ v u_pl hv S_sym) : ValMatchesLLBCShr L₁ S₁ ρ v u_pl hv S_sym :=
  congr_shrCtx hS (congr_loanMap hL h)

theorem lookup {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v u : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {vh : LLBCSharp.ValHole}
    {S_sym : SymCtx}
    (hlook : v.lookup vh = some u) (hm : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) :
    ∃ u_sub hu,
      u_pl.lookup (stripShrValHole vh) = some u_sub ∧
      dataValLookup? hv vh = some hu ∧
      ValMatchesLLBCShr L S ρ u u_sub hu S_sym := by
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
        by simp [dataValLookup?, hhl], hm₀⟩
    · rename_i v₀ u₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hp
      rcases hpm with ⟨_, u₁_llbc, _, hu₁, rfl, rfl, _, hm₁⟩
      exact ⟨u₁_llbc, hu₁,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₁⟩
    · rename_i u₀ τ₁ hl; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hl
      rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₀⟩
    · rename_i u₀ τ₀ hr; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hr
      rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₀⟩
    · rename_i ℓ u₀ hb; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hb
      rcases hpm with ⟨u₀_llbc, rfl, hm₀⟩
      exact ⟨u₀_llbc, hp_hv,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₀⟩
    · rename_i ℓ u₀ hs; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hs
      exact ⟨p_llbc, hp_hv, by simpa [stripShrValHole] using hpl,
        by simp [dataValLookup?, hhl], hpm.2⟩

theorem findSharedLoan? {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v v_shr : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {ℓ : LLBCSharp.Loan}
    {S_sym : SymCtx}
    (hm : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) (hfind : v.findSharedLoan? ℓ = some v_shr) :
    ∃ u_shr hv_shr, S ℓ = some (u_shr, hv_shr) ∧
      u_shr.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ v_shr u_shr hv_shr S_sym := by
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [LLBCSharp.Val.findSharedLoan?] at hfind

end ValMatchesLLBCShr

namespace ValMatchesLLBCOwn

theorem sizeof_eq {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (h : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym) : u_pl.sizeof = v.sizeof := by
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
  | loanShr _ _ _ => simpa [LLBCSharp.Val.sizeof] using ValMatchesLLBCShr.sizeof_eq h.2
  | borrowShr _ _ | borrowRes _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | sym _ _ => rcases h with ⟨_, _, hsz⟩; exact hsz
  | symB _ _ => rcases h with ⟨_, _, _, _, _, hsz⟩; exact hsz
  | ignored _ => rcases h with ⟨_, _, _, hsz⟩; exact hsz

theorem isLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (h : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym) : u_pl.isLLBC = Bool.true := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => rcases h with ⟨rfl, _⟩; rfl
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨_, _, _, _, rfl, _, h₀, h₁⟩
    simp [LLBC.Val.isLLBC, ih₀ h₀, ih₁ h₁]
  | left _ _ ih | right _ _ ih =>
    rcases h with ⟨_, _, _, rfl, _, _, h₀⟩; simpa [LLBC.Val.isLLBC] using ih h₀
  | bot _ | loanMut _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | borrowMut _ _ ih => rcases h with ⟨_, rfl, h₀⟩; simpa [LLBC.Val.isLLBC] using ih h₀
  | loanShr _ _ _ => exact ValMatchesLLBCShr.isLLBC h.2
  | borrowShr _ _ | borrowRes _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | sym _ _ => rcases h with ⟨_, hp, _⟩; exact hp.to_ownPlainVal.isLLBC
  | symB _ _ => rcases h with ⟨_, _, _, hp, _, _⟩; exact hp.isLLBC
  | ignored _ => rcases h with ⟨hl, _⟩; exact hl

theorem hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (h : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym) : u_pl.hasNoLoanShr = Bool.true := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ => rcases h with ⟨rfl, _⟩; rfl
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨_, _, _, _, rfl, _, h₀, h₁⟩
    simp [LLBC.Val.hasNoLoanShr, ih₀ h₀, ih₁ h₁]
  | left _ _ ih | right _ _ ih =>
    rcases h with ⟨_, _, _, rfl, _, _, h₀⟩; simpa [LLBC.Val.hasNoLoanShr] using ih h₀
  | bot _ | loanMut _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | borrowMut _ _ ih => rcases h with ⟨_, rfl, h₀⟩; simpa [LLBC.Val.hasNoLoanShr] using ih h₀
  | loanShr _ _ _ => exact ValMatchesLLBCShr.hasNoLoanShr h.2
  | borrowShr _ _ | borrowRes _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | sym _ _ => rcases h with ⟨_, hp, _⟩; exact hp.to_ownPlainVal.hasNoLoanShr
  | symB _ _ => rcases h with ⟨_, _, _, hp, _, _⟩; exact hp.hasNoLoanShr
  | ignored _ => rcases h with ⟨_, _, hns, _⟩; exact hns

theorem congr_env {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ))
    (h : ValMatchesLLBCOwn L S ρ₀ v u_pl hv S_sym) : ValMatchesLLBCOwn L S ρ₁ v u_pl hv S_sym := by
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
  | loanShr _ _ _ =>
    exact ⟨h.1, ValMatchesLLBCShr.congr_env (fun σ hc => hsym σ (by simpa [LLBCSharp.Val.containsSym] using hc)) h.2⟩
  | sym σ _ =>
    rcases h with ⟨hlook, hp, hsz⟩
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hp, hsz⟩
  | symB σ _ =>
    rcases h with ⟨shr, hlook, hs, hp, htok, hsz⟩
    exact ⟨shr, (hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hs, hp, htok, hsz⟩

theorem congr_symCtx {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym₀ S_sym₁ : SymCtx}
    (hsym : ∀ σ, valContainsSymB σ v = Bool.true → S_sym₀ σ = S_sym₁ σ)
    (h : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym₀) : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym₁ := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => exact h
  | symB σ _ =>
    rcases h with ⟨shr, hlook, hs, hp, htok, hsz⟩
    exact ⟨shr, hlook, (hsym σ (by simp [valContainsSymB])).symm.trans hs, hp, htok, hsz⟩
  | pair _ _ ih₀ ih₁ =>
    rcases h with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ (fun σ hc => hsym σ (by simp [valContainsSymB, hc])) hm₀,
      ih₁ (fun σ hc => hsym σ (by simp [valContainsSymB, hc])) hm₁⟩
  | left _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun σ hc => hsym σ (by simpa [valContainsSymB] using hc)) hm₀⟩
  | right _ _ ih =>
    rcases h with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl,
      ih (fun σ hc => hsym σ (by simpa [valContainsSymB] using hc)) hm₀⟩
  | borrowMut _ _ ih =>
    rcases h with ⟨u₀, rfl, hm₀⟩; exact ⟨u₀, rfl, ih hsym hm₀⟩
  | loanShr _ _ _ =>
    exact ⟨h.1, ValMatchesLLBCShr.congr_symCtx (fun σ hc => hsym σ (by simpa [valContainsSymB] using hc)) h.2⟩

theorem congr_loanMap {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (h : ValMatchesLLBCOwn L₀ S ρ v u_pl hv S_sym) : ValMatchesLLBCOwn L₁ S ρ v u_pl hv S_sym := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => exact h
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
  | loanShr _ _ _ =>
    exact ⟨h.1, ValMatchesLLBCShr.congr_loanMap (fun ℓ' hc => hL ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) h.2⟩
  | borrowShr ℓ _ =>
    rcases h with ⟨u_s, rfl, hS⟩
    exact ⟨u_s, by rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])], hS⟩
  | borrowRes ℓ _ =>
    rcases h with ⟨u_s, rfl, hS⟩
    exact ⟨u_s, by rw [hL ℓ (by simp [LLBCSharp.Val.containsLoan])], hS⟩

theorem congr_shrCtx {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBCOwn L S₀ ρ v u_pl hv S_sym) : ValMatchesLLBCOwn L S₁ ρ v u_pl hv S_sym := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => exact h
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
  | loanShr ℓ _ _ =>
    exact ⟨by rw [← hS ℓ (by simp [LLBCSharp.Val.containsLoan]), h.1],
      ValMatchesLLBCShr.congr_shrCtx (fun ℓ' hc => hS ℓ' (by simp [LLBCSharp.Val.containsLoan, hc])) h.2⟩
  | borrowShr ℓ _ =>
    rcases h with ⟨u_s, rfl, hS₀⟩
    exact ⟨u_s, rfl, by rw [← hS ℓ (by simp [LLBCSharp.Val.containsLoan]), hS₀]⟩
  | borrowRes ℓ _ =>
    rcases h with ⟨u_s, rfl, hS₀⟩
    exact ⟨u_s, rfl, by rw [← hS ℓ (by simp [LLBCSharp.Val.containsLoan]), hS₀]⟩

theorem congr_LS {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : DataEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (h : ValMatchesLLBCOwn L₀ S₀ ρ v u_pl hv S_sym) : ValMatchesLLBCOwn L₁ S₁ ρ v u_pl hv S_sym :=
  congr_shrCtx hS (congr_loanMap hL h)

theorem lookup {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v u : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {vh : LLBCSharp.ValHole}
    {S_sym : SymCtx}
    (hlook : v.lookup vh = some u) (hm : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ∃ u_sub hu,
      u_pl.lookup (stripShrValHole vh) = some u_sub ∧
      dataValLookup? hv vh = some hu ∧
      ValMatchesLLBCOwn L S ρ u u_sub hu S_sym := by
  induction vh generalizing u with
  | here =>
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook
    exact ⟨u_pl, hv, rfl, rfl, hm⟩
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.ValHole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    · have hns := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ v₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hp hns
      rcases hpm with ⟨u₀_llbc, _, hu₀, _, rfl, rfl, hm₀, _⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₀⟩
    · have hns := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ u₁ hp; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hp hns
      rcases hpm with ⟨_, u₁_llbc, _, hu₁, rfl, rfl, _, hm₁⟩
      exact ⟨u₁_llbc, hu₁,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₁⟩
    · have hns := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₁ hl; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hl hns
      rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₀⟩
    · have hns := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₀ hr; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hr hns
      rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
      exact ⟨u₀_llbc, hu₀,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₀⟩
    · have hns := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ u₀ hb; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hb hns
      rcases hpm with ⟨u₀_llbc, rfl, hm₀⟩
      exact ⟨u₀_llbc, hp_hv,
        by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
        by simp [dataValLookup?, hhl], hm₀⟩
    · simp [LLBCSharp.ValStep.isShared] at hnotShr

theorem lookup_shr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v u : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {vh : LLBCSharp.ValHole}
    {S_sym : SymCtx}
    (hlook : v.lookup vh = some u) (hm : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym)
    (hin : vh.insideSharedValue = Bool.true) :
    ∃ u_sub hu,
      u_pl.lookup (stripShrValHole vh) = some u_sub ∧
      dataValLookup? hv vh = some hu ∧
      ValMatchesLLBCShr L S ρ u u_sub hu S_sym := by
  induction vh generalizing u with
  | here => simp [LLBCSharp.ValHole.insideSharedValue] at hin
  | step vh δ ih =>
    cases hvh : vh.insideSharedValue with
    | true =>
      cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;> try contradiction
      · rename_i u₀ v₁ hp; cases hlook
        obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hp hvh
        rcases hpm with ⟨u₀_llbc, _, hu₀, _, rfl, rfl, hm₀, _⟩
        exact ⟨u₀_llbc, hu₀,
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
          by simp [dataValLookup?, hhl], hm₀⟩
      · rename_i v₀ u₁ hp; cases hlook
        obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hp hvh
        rcases hpm with ⟨_, u₁_llbc, _, hu₁, rfl, rfl, _, hm₁⟩
        exact ⟨u₁_llbc, hu₁,
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
          by simp [dataValLookup?, hhl], hm₁⟩
      · rename_i u₀ τ₁ hl; cases hlook
        obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hl hvh
        rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
        exact ⟨u₀_llbc, hu₀,
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
          by simp [dataValLookup?, hhl], hm₀⟩
      · rename_i u₀ τ₀ hr; cases hlook
        obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hr hvh
        rcases hpm with ⟨u₀_llbc, _, hu₀, rfl, _, rfl, hm₀⟩
        exact ⟨u₀_llbc, hu₀,
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
          by simp [dataValLookup?, hhl], hm₀⟩
      · rename_i ℓ u₀ hb; cases hlook
        obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hb hvh
        rcases hpm with ⟨u₀_llbc, rfl, hm₀⟩
        exact ⟨u₀_llbc, hp_hv,
          by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hpl],
          by simp [dataValLookup?, hhl], hm₀⟩
      · rename_i ℓ u₀ hs; cases hlook
        obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ih hs hvh
        exact ⟨p_llbc, hp_hv, by simpa [stripShrValHole] using hpl,
          by simp [dataValLookup?, hhl], hpm.2⟩
    | false =>
      simp only [LLBCSharp.ValHole.insideSharedValue, hvh, Bool.or_false] at hin
      cases δ <;> simp [LLBCSharp.ValStep.isShared] at hin
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ u₀ hs; cases hlook
      obtain ⟨p_llbc, hp_hv, hpl, hhl, hpm⟩ := ValMatchesLLBCOwn.lookup hs hm hvh
      exact ⟨p_llbc, hp_hv, by simpa [stripShrValHole] using hpl,
        by simp [dataValLookup?, hhl], hpm.2⟩

/-- Looking up `v.findSharedLoan? ℓ = some v_shr` inside `ValMatchesLLBCOwn L S ρ v u_pl hv`
    extracts `S ℓ = some (u_shr, hv_shr)` with `u_shr.hasNoLoanShr = Bool.true` and
    `ValMatchesLLBCShr L S ρ v_shr u_shr hv_shr`. -/
theorem findSharedLoan? {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {v v_shr : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal} {ℓ : LLBCSharp.Loan}
    {S_sym : SymCtx}
    (hm : ValMatchesLLBCOwn L S ρ v u_pl hv S_sym) (hfind : v.findSharedLoan? ℓ = some v_shr) :
    ∃ u_shr hv_shr, S ℓ = some (u_shr, hv_shr) ∧
      u_shr.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ v_shr u_shr hv_shr S_sym := by
  induction v generalizing u_pl hv with
  | loanShr ℓ₀ w _ =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hfind
    split at hfind
    · rename_i hbeq
      simp only [beq_iff_eq] at hbeq; subst hbeq
      cases hfind
      exact ⟨u_pl, hv, hm.1, hm.2.hasNoLoanShr, hm.2⟩
    · exact ValMatchesLLBCShr.findSharedLoan? hm.2 hfind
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [LLBCSharp.Val.findSharedLoan?] at hfind

end ValMatchesLLBCOwn

theorem shareRel_valMatchesLLBCOwn_iff_shr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {v : LLBCSharp.Val} {v_own u_shr : LLBC.Val} {hv : DataVal}
    (hno : valHasNoLoanShr v = Bool.true) (hrel : LLBC.ShareRel v_own u_shr) :
    ValMatchesLLBCOwn L S ρ v v_own hv ↔ ValMatchesLLBCShr L S ρ v u_shr hv := by
  induction v generalizing v_own u_shr hv with
  | lit l =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · rintro ⟨rfl, rfl⟩; cases hrel; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; cases hrel; exact ⟨rfl, rfl⟩
  | rawPtr bi off _ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · rintro ⟨rfl, rfl⟩; cases hrel; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; cases hrel; exact ⟨rfl, rfl⟩
  | bot τ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · rintro ⟨τ', rfl, hsz⟩; cases hrel; exact ⟨τ', rfl, hsz⟩
    · rintro ⟨τ', rfl, hsz⟩; cases hrel; exact ⟨τ', rfl, hsz⟩
  | loanMut ℓ τ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · rintro ⟨τ', rfl, hsz⟩; cases hrel; exact ⟨τ', rfl, hsz⟩
    · rintro ⟨τ', rfl, hsz⟩; cases hrel; exact ⟨τ', rfl, hsz⟩
  | borrowShr ℓ _ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · rintro ⟨u_s, rfl, hS⟩; cases hrel; exact ⟨u_s, rfl, hS⟩
    · rintro ⟨u_s, rfl, hS⟩; cases hrel; exact ⟨u_s, rfl, hS⟩
  | borrowRes ℓ _ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · rintro ⟨u_s, rfl, hS⟩; cases hrel; exact ⟨u_s, rfl, hS⟩
    · rintro ⟨u_s, rfl, hS⟩; cases hrel; exact ⟨u_s, rfl, hS⟩
  | sym σ τ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · intro ⟨hlook, hp, hsz⟩
      exact ⟨hlook, (shareRel_ownPlainValTy_iff_shrPlainValTy hrel).mp hp, hrel.sizeof_eq.trans hsz⟩
    · intro ⟨hlook, hp, hsz⟩
      exact ⟨hlook, (shareRel_ownPlainValTy_iff_shrPlainValTy hrel).mpr hp, hrel.sizeof_eq.symm.trans hsz⟩
  | symB σ τ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · rintro ⟨_, _, hsym, _⟩; simp [SymCtx.empty] at hsym
    · rintro ⟨_, _, hsym, _⟩; simp [SymCtx.empty] at hsym
  | ignored τ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    constructor
    · intro ⟨hl, ho, hns, hsz⟩
      exact ⟨(shareRel_isLLBC_eq hrel).trans hl, (shareRel_hasOuterLoan_eq hrel).trans ho,
        (shareRel_hasNoLoanShr_eq hrel).trans hns, hrel.sizeof_eq.trans hsz⟩
    · intro ⟨hl, ho, hns, hsz⟩
      exact ⟨(shareRel_isLLBC_eq hrel).symm.trans hl, (shareRel_hasOuterLoan_eq hrel).symm.trans ho,
        (shareRel_hasNoLoanShr_eq hrel).symm.trans hns, hrel.sizeof_eq.symm.trans hsz⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    simp only [valHasNoLoanShr, Bool.and_eq_true] at hno
    constructor
    · rintro ⟨v₀', v₁', h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      cases hrel with | pair hr₀ hr₁ =>
      exact ⟨_, _, h₀, h₁, rfl, rfl, (ih₀ hno.1 hr₀).mp hm₀, (ih₁ hno.2 hr₁).mp hm₁⟩
    · rintro ⟨u₀', u₁', h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      cases hrel with | pair hr₀ hr₁ =>
      exact ⟨_, _, h₀, h₁, rfl, rfl, (ih₀ hno.1 hr₀).mpr hm₀, (ih₁ hno.2 hr₁).mpr hm₁⟩
  | left v₀ τ₁ ih =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    simp only [valHasNoLoanShr] at hno
    constructor
    · rintro ⟨v₀', τ₁', h₀, rfl, hsz, rfl, hm₀⟩
      cases hrel with | left hr₀ => exact ⟨_, τ₁', h₀, rfl, hsz, rfl, (ih hno hr₀).mp hm₀⟩
    · rintro ⟨u₀', τ₁', h₀, rfl, hsz, rfl, hm₀⟩
      cases hrel with | left hr₀ => exact ⟨_, τ₁', h₀, rfl, hsz, rfl, (ih hno hr₀).mpr hm₀⟩
  | right v₀ τ₀ ih =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    simp only [valHasNoLoanShr] at hno
    constructor
    · rintro ⟨v₀', τ₀', h₀, rfl, hsz, rfl, hm₀⟩
      cases hrel with | right hr₀ => exact ⟨_, τ₀', h₀, rfl, hsz, rfl, (ih hno hr₀).mp hm₀⟩
    · rintro ⟨u₀', τ₀', h₀, rfl, hsz, rfl, hm₀⟩
      cases hrel with | right hr₀ => exact ⟨_, τ₀', h₀, rfl, hsz, rfl, (ih hno hr₀).mpr hm₀⟩
  | borrowMut ℓ v₀ ih =>
    dsimp only [ValMatchesLLBCOwn, ValMatchesLLBCShr]
    simp only [valHasNoLoanShr] at hno
    constructor
    · rintro ⟨v₀', rfl, hm₀⟩
      cases hrel with | borrowMut hr₀ => exact ⟨_, rfl, (ih hno hr₀).mp hm₀⟩
    · rintro ⟨u₀', rfl, hm₀⟩
      cases hrel with | borrowMut hr₀ => exact ⟨_, rfl, (ih hno hr₀).mpr hm₀⟩
  | loanShr _ _ => simp [valHasNoLoanShr] at hno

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

theorem dataValLookup?_append {hv hu : DataVal} {vh₁ : LLBCSharp.ValHole}
    (hlook : dataValLookup? hv vh₁ = some hu) (vh₂ : LLBCSharp.ValHole) :
    dataValLookup? hv (vh₁.append vh₂) = dataValLookup? hu vh₂ := by
  induction vh₂ with
  | here => exact hlook
  | step vh₂ δ ih =>
    cases δ <;> simp [LLBCSharp.ValHole.append, dataValLookup?, ih]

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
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

private theorem ShrPlainValTy.to_ownPlainValTy_of_isCopy {τ : LLBCSharp.Ty} {v : LLBC.Val}
    {hv : DataVal} (h : ShrPlainValTy τ v hv) (hcopy : τ.isCopy = Bool.true) :
    OwnPlainValTy τ v hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell _ _ _ => simp [LLBCSharp.Ty.isCopy] at hcopy
  | adt _ => simp [LLBCSharp.Ty.isCopy] at hcopy
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .pair (ih₀ hcopy.1) (ih₁ hcopy.2)
  | left _ hsz ih =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .left (ih hcopy.1) hsz
  | right _ hsz ih =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .right (ih hcopy.2) hsz

/-! ### `ValMatchesLLBC` Extraction -/

theorem OwnShrPayload.valMatchesLLBC {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜ValMatchesLLBCShr L S ρ v v_llbc.stripShrLoans hv S_sym⌝ := by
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
    ipureintro; rw [hp.stripShrLoans]; exact ⟨hlook, hp, hsz⟩
  | symB _ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%shrOrig, ⟨%hlook, %hs, %hp, %htok, %hsz, _⟩, _⟩
    ipureintro; rw [hp.stripShrLoans]; exact ⟨shrOrig, hlook, hs, hp, htok, hsz⟩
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

theorem OwnValLoanFrac.valMatchesLLBC {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜ValMatchesLLBCOwn L S ρ v v_llbc.stripShrLoans hv S_sym⌝ := by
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
  | symB _ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%shrOrig, %hlook, %hs, %hp, %htok, %hsz, _⟩
    ipureintro; rw [hp.stripShrLoans]; exact ⟨shrOrig, hlook, hs, hp, htok, hsz⟩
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

theorem OwnValFrac.valMatchesLLBC {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ⊢
      ⌜ValMatchesLLBCOwn L S ρ v v_llbc.stripShrLoans hv S_sym⌝ := by
  unfold OwnValFrac
  iintro ⟨%f_loan, H⟩
  iapply OwnValLoanFrac.valMatchesLLBC $$ H

/-! ### Pure `LLBC.Val` Structural & Size Lemmas -/

theorem OwnValLoanFrac.sizeof_eq {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜v_llbc.sizeof = v.sizeof⌝ := by
  iintro H
  icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  ipureintro
  have h := hm.sizeof_eq
  rwa [LLBC.Val.sizeof_stripShrLoans] at h

theorem OwnShrPayload.isLLBC {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜v_llbc.isLLBC = Bool.true⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnShrPayload]; iintro ⟨⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | bot _ | loanMut _ _ => dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, %hp, _⟩, _⟩; ipureintro; exact hp.isLLBC
  | symB _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, %hp, _⟩, _⟩; ipureintro; exact hp.isLLBC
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

theorem OwnValLoanFrac.isLLBC {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜v_llbc.isLLBC = Bool.true⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | bot _ | loanMut _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.isLLBC
  | symB _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, %hp, _⟩; ipureintro; exact hp.isLLBC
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

theorem OwnValLoanFrac.hasOuterLoan_false {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hno : v.hasOuterLoan = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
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
  | symB _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, %hp, _⟩; ipureintro; exact hp.hasOuterLoan_false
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

theorem OwnValLoanFrac.hasNoLoanShr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hno : valHasNoLoanShr v = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜v_llbc.hasNoLoanShr = Bool.true⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%heq, _⟩; subst heq; ipureintro; rfl
  | bot _ | loanMut _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, %heq, _⟩; subst heq; ipureintro; rfl
  | borrowShr _ _ | borrowRes _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, %_, %_, %_, ⟨%heq, _⟩, _⟩; subst heq; ipureintro; rfl
  | sym _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _⟩; ipureintro; exact hp.to_ownPlainVal.hasNoLoanShr
  | symB _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, %hp, _⟩; ipureintro; exact hp.hasNoLoanShr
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

/-! ### Fractional Domain Characterizations & `OwnValFrac_eq_ownValLoanFrac_empty` -/

theorem OwnShrPayload.frac_bor_isSome_iff {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜∀ ℓ, (f_bor ℓ).isSome = valContainsBorrowShrRes ℓ v⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | symB _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, _, _, _, %heq, _⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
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

theorem OwnValLoanFrac.frac_bor_isSome_iff {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜∀ ℓ, (f_bor ℓ).isSome = valContainsBorrowShrRes ℓ v⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | symB _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, _, _, _, %heq, _⟩; subst heq; ipureintro; intro ℓ; rfl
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

theorem OwnShrPayload.frac_loan_isSome_iff {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜∀ ℓ, (f_loan ℓ).isSome = v.containsLoanShr ℓ⌝ := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨⟨_, _, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
  | symB _ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%_, ⟨_, _, _, _, _, _, %heq⟩, _⟩; subst heq; ipureintro; intro ℓ; rfl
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

theorem OwnValLoanFrac.frac_loan_isSome_iff {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜∀ ℓ, (f_loan ℓ).isSome = v.containsLoanShr ℓ⌝ := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
  | bot _ | loanMut _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
  | sym _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨_, _, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
  | symB _ _ => dsimp only [OwnValLoanFrac]; iintro ⟨%_, _, _, _, _, _, _, %heq⟩; subst heq; ipureintro; intro ℓ; rfl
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

theorem OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    {ℓ : LLBCSharp.Loan} (hnot : valContainsBorrowShrRes ℓ v = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢ ⌜f_bor ℓ = none⌝ := by
  iintro H
  icases OwnValLoanFrac.frac_bor_isSome_iff $$ H with %hiff
  ipureintro
  have hs := hiff ℓ; rw [hnot] at hs
  cases hf : f_bor ℓ <;> simp_all

theorem OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    {ℓ : LLBCSharp.Loan} (hnot : v.containsLoanShr ℓ = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢ ⌜f_loan ℓ = none⌝ := by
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

theorem OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hno : v.hasNoBorrows = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢ ⌜f_bor = FracMap.empty⌝ := by
  iintro H
  icases OwnValLoanFrac.frac_bor_isSome_iff $$ H with %hiff
  ipureintro; funext ℓ
  have hs := hiff ℓ
  rw [valContainsBorrowShrRes_false_of_hasNoBorrows hno ℓ] at hs
  cases hf : f_bor ℓ <;> simp_all

theorem OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hno : valHasNoLoanShr v = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢ ⌜f_loan = FracMap.empty⌝ := by
  iintro H
  icases OwnValLoanFrac.frac_loan_isSome_iff $$ H with %hiff
  ipureintro; funext ℓ
  have hs := hiff ℓ
  rw [containsLoanShr_false_of_valHasNoLoanShr hno ℓ] at hs
  cases hf : f_loan ℓ <;> simp_all

/-! ### Constructors & Plain-Value Lemmas -/

theorem OwnValLoanFrac.of_bot {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    (τ : LLBCSharp.Ty) (hv : DataVal) {S_sym : SymCtx} :
    ⊢@{IProp GF} OwnValLoanFrac γt L S ρ FracMap.empty FracMap.empty (.bot τ) (.bot (toLLBCTy τ)) hv S_sym := by
  dsimp only [OwnValLoanFrac]; iexists (toLLBCTy τ)
  ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ, rfl, rfl⟩

theorem OwnValLoanFrac.of_lit {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    (l : LLBCSharp.Lit) {S_sym : SymCtx} :
    ⊢@{IProp GF} OwnValLoanFrac γt L S ρ FracMap.empty FracMap.empty (.lit l)
      (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) S_sym := by
  dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩

theorem OwnValFrac.of_lit {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    (l : LLBCSharp.Lit) {S_sym : SymCtx} :
    ⊢@{IProp GF} OwnValFrac γt L S ρ FracMap.empty (.lit l) (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) S_sym := by
  unfold OwnValFrac; iexists FracMap.empty; exact OwnValLoanFrac.of_lit l

theorem OwnValLoanFrac.of_sym {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {σ : SymId} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hlook : ρ.lookup? (.sym σ) = some hv)
    (hplain : OwnPlainValTy τ v_llbc hv) :
    ⊢@{IProp GF} OwnValLoanFrac γt L S ρ FracMap.empty FracMap.empty (.sym σ τ) v_llbc hv S_sym := by
  dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨hlook, hplain, hplain.sizeof_eq, rfl, rfl⟩

theorem OwnValFrac.of_sym {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {σ : SymId} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hlook : ρ.lookup? (.sym σ) = some hv)
    (hplain : OwnPlainValTy τ v_llbc hv) :
    ⊢@{IProp GF} OwnValFrac γt L S ρ FracMap.empty (.sym σ τ) v_llbc hv S_sym := by
  unfold OwnValFrac; iexists FracMap.empty; exact OwnValLoanFrac.of_sym hlook hplain

theorem OwnValLoanFrac.of_symB {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {σ : SymId} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrOrig : ShrList} {S_sym : SymCtx}
    (hlook : ρ.lookup? (.sym σ) = some hv)
    (hsym : S_sym σ = some (.owned v_llbc shrOrig))
    (hmatch : SymTyMatchesOwn τ v_llbc hv)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv)) :
    ⊢@{IProp GF} OwnValLoanFrac γt L S ρ FracMap.empty FracMap.empty (.symB σ τ) v_llbc hv S_sym := by
  dsimp only [OwnValLoanFrac]; iexists shrOrig
  ipureintro; exact ⟨hlook, hsym, hmatch, htok, hmatch.sizeof_eq, rfl, rfl⟩

theorem OwnValFrac.of_symB {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {σ : SymId} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrOrig : ShrList} {S_sym : SymCtx}
    (hlook : ρ.lookup? (.sym σ) = some hv)
    (hsym : S_sym σ = some (.owned v_llbc shrOrig))
    (hmatch : SymTyMatchesOwn τ v_llbc hv)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv)) :
    ⊢@{IProp GF} OwnValFrac γt L S ρ FracMap.empty (.symB σ τ) v_llbc hv S_sym := by
  unfold OwnValFrac; iexists FracMap.empty; exact OwnValLoanFrac.of_symB hlook hsym hmatch htok

theorem OwnValLoanFrac.ownPlainValTy_of_hasPlainTy {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hp : v.hasPlainTy τ = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
  | symB _ _ | ignored _ =>
    cases τ <;> simp [LLBCSharp.Val.hasPlainTy] at hp

theorem OwnValFrac.ownPlainValTy_of_hasPlainTy {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {f : FracMap} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hp : v.hasPlainTy τ = Bool.true) :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ⊢ ⌜OwnPlainValTy τ v_llbc hv ∧ f = FracMap.empty⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩
  icases (OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hp) $$ H with ⟨%p, %hfb, _⟩
  ipureintro; exact ⟨p, hfb⟩

/-! ### Congruence (`congr_env`, `congr_loanMap`, `congr_shrCtx`, `of_valLiveAgree`) -/

theorem OwnShrPayload.congr_env {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : DataEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnShrPayload (GF := GF) γt L S ρ₀ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      OwnShrPayload γt L S ρ₁ q_amb a f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact .rfl
  | sym σ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨⟨%hlook, %hp, %hsz, %hfb, %hfl⟩, Hc⟩
    iframe Hc; ipureintro
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hp, hsz, hfb, hfl⟩
  | symB σ _ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%shr, ⟨%hlook, %hs, %hp, %htok, %hsz, %hfb, %hfl⟩, Hc⟩
    iexists shr; iframe Hc; ipureintro
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hs, hp, htok, hsz, hfb, hfl⟩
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

theorem OwnValLoanFrac.congr_env {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : DataEnv} {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnValLoanFrac (GF := GF) γt L S ρ₀ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S ρ₁ f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact .rfl
  | sym σ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hlook, %hp, %hsz, %hfb, %hfl⟩
    ipureintro
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hp, hsz, hfb, hfl⟩
  | symB σ _ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%shr, %hlook, %hs, %hp, %htok, %hsz, %hfb, %hfl⟩
    iexists shr; ipureintro
    exact ⟨(hsym σ (by simp [LLBCSharp.Val.containsSym])).symm.trans hlook, hs, hp, htok, hsz, hfb, hfl⟩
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

theorem OwnValFrac.congr_env {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : DataEnv} {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnValFrac (GF := GF) γt L S ρ₀ f v v_llbc hv S_sym ⊢ OwnValFrac γt L S ρ₁ f v v_llbc hv S_sym := by
  unfold OwnValFrac; iintro ⟨%f_loan, H⟩; iexists f_loan; iapply (OwnValLoanFrac.congr_env hsym) $$ H

theorem OwnValLoanFrac.congr_env_set {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {x : VarKey} {w : DataVal} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hne : ∀ σ, v.containsSym σ = Bool.true → VarKey.sym σ ≠ x) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S (ρ.set x w) f_bor f_loan v v_llbc hv S_sym :=
  OwnValLoanFrac.congr_env fun σ hc => by
    simp [DataEnv.lookup?_set, hne σ hc]

theorem OwnValLoanFrac.congr_env_set_ident {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {id : Ident} {w : DataVal} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S (ρ.set (identKey id) w) f_bor f_loan v v_llbc hv S_sym :=
  OwnValLoanFrac.congr_env_set fun σ _ => sym_ne_identKey σ id

theorem OwnShrPayload.congr_symCtx {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym₀ S_sym₁ : SymCtx}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_sym₀ σ = S_sym₁ σ) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym₀ ⊢
      OwnShrPayload γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym₁ :=
  (OwnShrPayload.congr_symCtx_of_symB
    (fun σ hc => hsym σ (valContainsSym_of_valContainsSymB hc))).mp

theorem OwnValLoanFrac.congr_symCtx {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym₀ S_sym₁ : SymCtx}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_sym₀ σ = S_sym₁ σ) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym₀ ⊢
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym₁ :=
  (OwnValLoanFrac.congr_symCtx_of_symB
    (fun σ hc => hsym σ (valContainsSym_of_valContainsSymB hc))).mp

theorem OwnValLoanFrac.congr_symCtx_put_ne {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {σ : SymId} {r : SymReal} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hnot : v.containsSym σ = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv (S_sym.put σ r) :=
  OwnValLoanFrac.congr_symCtx fun σ' hc => by
    have hne : σ' ≠ σ := fun heq => by subst heq; rw [hnot] at hc; cases hc
    exact (SymCtx.put_ne S_sym hne r).symm

theorem OwnShrPayload.congr_loanMap {γt : LLBC.ThreadId}
    {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ) :
    OwnShrPayload (GF := GF) γt L₀ S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      OwnShrPayload γt L₁ S ρ q_amb a f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => exact .rfl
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

theorem OwnValLoanFrac.congr_loanMap {γt : LLBC.ThreadId}
    {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ) :
    OwnValLoanFrac (GF := GF) γt L₀ S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L₁ S ρ f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => exact .rfl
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

theorem OwnShrPayload.congr_shrCtx {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S₀ ℓ = S₁ ℓ) :
    OwnShrPayload (GF := GF) γt L S₀ ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      OwnShrPayload γt L S₁ ρ q_amb a f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => exact .rfl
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

theorem OwnValLoanFrac.congr_shrCtx {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hS : ∀ ℓ, v.containsLoanShr ℓ = Bool.true ∨ valContainsBorrowShrRes ℓ v = Bool.true → S₀ ℓ = S₁ ℓ) :
    OwnValLoanFrac (GF := GF) γt L S₀ ρ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S₁ ρ f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => exact .rfl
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

theorem OwnShrPayload.congr_LS {γt : LLBC.ThreadId}
    {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ₀ ρ₁ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnShrPayload (GF := GF) γt L₀ S₀ ρ₀ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      OwnShrPayload γt L₁ S₁ ρ₁ q_amb a f_bor f_loan v v_llbc hv S_sym :=
  (OwnShrPayload.congr_loanMap hL).trans <|
    (OwnShrPayload.congr_shrCtx fun ℓ hc => hS ℓ (hc.elim
      LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).trans
      (OwnShrPayload.congr_env hsym)

theorem OwnValLoanFrac.congr_LS {γt : LLBC.ThreadId}
    {L₀ L₁ : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : ShrCtx} {ρ₀ ρ₁ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx}
    (hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L₀ ℓ = L₁ ℓ)
    (hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S₀ ℓ = S₁ ℓ)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    OwnValLoanFrac (GF := GF) γt L₀ S₀ ρ₀ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L₁ S₁ ρ₁ f_bor f_loan v v_llbc hv S_sym :=
  (OwnValLoanFrac.congr_loanMap hL).trans <|
    (OwnValLoanFrac.congr_shrCtx fun ℓ hc => hS ℓ (hc.elim
      LLBCSharp.Val.containsLoan_of_containsLoanShr valContainsLoan_of_containsBorrowShrRes)).trans
      (OwnValLoanFrac.congr_env hsym)

theorem OwnValLoanFrac.congr_loanMap_put_ne {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ℓ : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hnot : v.containsLoan ℓ = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') S ρ f_bor f_loan v v_llbc hv S_sym :=
  OwnValLoanFrac.congr_loanMap fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hnot] at hc; cases hc
    simp [hne]

/-! ### `CopyValEnvI` Lemmas -/

theorem CopyValEnvI.lookup?_sym_of_not_fresh {E : LeanDev.ITree.Effect} {m : SymMode}
    {S_env : EnvStateITree E} {v v' : LLBCSharp.Val} {ρ' : SemEnv E}
    (hcopy : LLBCSharp.CopyValEnvI m S_env v v' ρ')
    {σ : SymId} (hnotFresh : ¬ S_env.FreshSym σ) :
    ρ'.vars.lookup? (.sym σ) = S_env.ρ.vars.lookup? (.sym σ) := by
  induction hcopy with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hnotFresh
  | @pair S_env _ _ _ _ ρ₁ _ _ _ _ ih₀ ih₁ =>
    have h₁ : ¬ (S_env.stepTo S_env.Ω ρ₁).FreshSym σ := hnotFresh
    exact (ih₁ h₁).trans (ih₀ hnotFresh)
  | @sym S_env σ₀ σ' τ dv _ hfresh _ =>
    have hne : (VarKey.sym σ) ≠ .sym σ' := fun h => by
      cases h; exact hnotFresh hfresh
    simp [SemEnv.setVar, DataEnv.lookup?_set, hne]

theorem CopyValEnvI.lookup?_sym_of_not_containsSym {E : LeanDev.ITree.Effect} {m : SymMode}
    {S_env : EnvStateITree E} {v v' : LLBCSharp.Val} {ρ' : SemEnv E}
    (hcopy : LLBCSharp.CopyValEnvI m S_env v v' ρ')
    {σ : SymId} (hnot : v'.containsSym σ = Bool.false) :
    ρ'.vars.lookup? (.sym σ) = S_env.ρ.vars.lookup? (.sym σ) := by
  induction hcopy with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hnot
  | pair _ _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at hnot
    exact (ih₁ hnot.2).trans (ih₀ hnot.1)
  | @sym S_env σ₀ σ' τ dv _ _ _ =>
    have hne : (VarKey.sym σ) ≠ .sym σ' := fun h => by
      cases h; simp [LLBCSharp.Val.containsSym] at hnot
    simp [SemEnv.setVar, DataEnv.lookup?_set, hne]

theorem OwnShrPayload.copyValEnv {γt : LLBC.ThreadId} {E : LeanDev.ITree.Effect} {m : SymMode}
    {S_env : EnvStateITree E} {v v' : LLBCSharp.Val}
    {ρ' : SemEnv E} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v_llbc : LLBC.Val} {hv : DataVal}
    (hcopy : LLBCSharp.CopyValEnvI m S_env v v' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnShrPayload (GF := GF) γt L S S_env.ρ.vars q_amb a f_bor f_loan v v_llbc hv ⊢
      ∃ v_llbc',
        ⌜LLBC.CopyVal v_llbc v_llbc'⌝ ∗
        OwnShrPayload γt L S ρ'.vars q_amb a f_bor.half f_loan v v_llbc hv ∗
        OwnValLoanFrac γt L S ρ'.vars f_bor.half FracMap.empty v' v_llbc' hv := by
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
    ihave H₁' : shrLoanTokFrac (GF := GF) γt (L ℓ) q.half.toShrFrac u_pl $$ [H₁]
    · rw [← hhalf]; iexact H₁
    ihave H₂' : shrLoanTokFrac (GF := GF) γt (L ℓ) q.half.toShrFrac u_pl $$ [H₂]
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
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_fresh hcopy₀ (hc₁ σ h)).symm) $$ H₁
    dsimp only [EnvStateITree.stepTo] at ih₁
    icases ih₁ hc₁ $$ H₁' with ⟨%u'₁, %hllbc₁, Hv₁, Hv'₁⟩
    ihave Hv₀' := OwnShrPayload.congr_env (ρ₀ := ρ₁.vars)
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_fresh hcopy₁ (hc₀ σ h)).symm) $$ Hv₀
    ihave Hv'₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁.vars)
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ h)).symm) $$ Hv'₀
    iexists (.pair u'₀ u'₁); rw [FracMap.half_add]
    isplitl []; · ipureintro; exact .pair hllbc₀ hllbc₁
    isplitl [Hv₀' Hv₁]
    · iexists u₀, u₁, h₀, h₁, fb₀.half, fb₁.half, fl₀, fl₁
      iframe Hv₀' Hv₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · iexists u'₀, u'₁, h₀, h₁, fb₀.half, fb₁.half, FracMap.empty, FracMap.empty
      iframe Hv'₀' Hv'₁; ipureintro; exact ⟨rfl, rfl, rfl, by simp⟩
  | @sym S_env σ σ' τ hv_s _ hfresh hlook_ρ hcopy_ty =>
    dsimp only [OwnShrPayload, OwnValLoanFrac]
    iintro ⟨%hp, Hc⟩; rcases hp with ⟨hlook, hplain, hsz, rfl, rfl⟩
    change S_env.ρ.vars.lookup? (.sym σ) = some hv_s at hlook_ρ
    rw [hlook] at hlook_ρ; cases hlook_ρ
    have hne : (VarKey.sym σ) ≠ .sym σ' := fun heq => by
      cases heq; exact hclosed σ (by simp [LLBCSharp.Val.containsSym]) hfresh
    have hplain_own := ShrPlainValTy.to_ownPlainValTy_of_isCopy hplain hcopy_ty
    iexists v_llbc; rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact hplain_own.copy_self hcopy_ty
    isplitl [Hc]
    · iframe Hc; ipureintro; exact ⟨by simp [SemEnv.setVar, DataEnv.lookup?_set, hne, hlook], hplain, hsz, rfl, rfl⟩
    · ipureintro; exact ⟨by simp [SemEnv.setVar, DataEnv.lookup?_set], hplain_own, hsz, rfl, rfl⟩

theorem OwnValLoanFrac.copyValEnv {γt : LLBC.ThreadId} {E : LeanDev.ITree.Effect} {m : SymMode}
    {S_env : EnvStateITree E} {v v' : LLBCSharp.Val}
    {ρ' : SemEnv E} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f_bor f_loan : FracMap}
    {v_llbc : LLBC.Val} {hv : DataVal}
    (hcopy : LLBCSharp.CopyValEnvI m S_env v v' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnValLoanFrac (GF := GF) γt L S S_env.ρ.vars f_bor f_loan v v_llbc hv ⊢
      ∃ v_llbc',
        ⌜LLBC.CopyVal v_llbc v_llbc'⌝ ∗
        OwnValLoanFrac γt L S ρ'.vars f_bor.half f_loan v v_llbc hv ∗
        OwnValLoanFrac γt L S ρ'.vars f_bor.half FracMap.empty v' v_llbc' hv := by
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
    ihave H₁' : shrLoanTokFrac (GF := GF) γt (L ℓ) q.half.toShrFrac u_pl $$ [H₁]
    · rw [← hhalf]; iexact H₁
    ihave H₂' : shrLoanTokFrac (GF := GF) γt (L ℓ) q.half.toShrFrac u_pl $$ [H₂]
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
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_fresh hcopy₀ (hc₁ σ h)).symm) $$ H₁
    dsimp only [EnvStateITree.stepTo] at ih₁
    icases ih₁ hc₁ $$ H₁' with ⟨%u'₁, %hllbc₁, Hv₁, Hv'₁⟩
    ihave Hv₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁.vars)
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_fresh hcopy₁ (hc₀ σ h)).symm) $$ Hv₀
    ihave Hv'₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁.vars)
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ h)).symm) $$ Hv'₀
    iexists (.pair u'₀ u'₁); rw [FracMap.half_add]
    isplitl []; · ipureintro; exact .pair hllbc₀ hllbc₁
    isplitl [Hv₀' Hv₁]
    · iexists u₀, u₁, h₀, h₁, fb₀.half, fb₁.half, fl₀, fl₁
      iframe Hv₀' Hv₁; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    · iexists u'₀, u'₁, h₀, h₁, fb₀.half, fb₁.half, FracMap.empty, FracMap.empty
      iframe Hv'₀' Hv'₁; ipureintro; exact ⟨rfl, rfl, rfl, by simp⟩
  | @sym S_env σ σ' τ hv_s _ hfresh hlook_ρ hcopy_ty =>
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨hlook, hplain, hsz, rfl, rfl⟩
    change S_env.ρ.vars.lookup? (.sym σ) = some hv_s at hlook_ρ
    rw [hlook] at hlook_ρ; cases hlook_ρ
    have hne : (VarKey.sym σ) ≠ .sym σ' := fun heq => by
      cases heq; exact hclosed σ (by simp [LLBCSharp.Val.containsSym]) hfresh
    iexists v_llbc; rw [FracMap.half_empty]
    isplitl []; · ipureintro; exact hplain.copy_self hcopy_ty
    isplitl []
    · ipureintro; exact ⟨by simp [SemEnv.setVar, DataEnv.lookup?_set, hne, hlook], hplain, hsz, rfl, rfl⟩
    · ipureintro; exact ⟨by simp [SemEnv.setVar, DataEnv.lookup?_set], hplain, hsz, rfl, rfl⟩

/-! ### Hole Focusing Outside Shared Values (`vh.insideSharedValue = Bool.false`) -/

theorem OwnValLoanFrac.lookup_update_acc_sym {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {S_sym : SymCtx}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv) (S_sym' : SymCtx)
           w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ)) ∧
            (∀ σ, v.containsSym σ = Bool.true → S_sym' σ = S_sym σ)⌝ -∗
          OwnValLoanFrac γt L' S' ρ' fb_w fl_w w w_llbc hw S_sym' -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              dataValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValLoanFrac γt L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv' S_sym') := by
  induction vh generalizing u with
  | here =>
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook
    iintro Hv
    iexists v_llbc, hv, f_bor, FracMap.empty, f_loan, FracMap.empty
    isplitl []
    · ipureintro; refine ⟨rfl, rfl, by simp, by simp, fun ℓ hs => by simp at hs⟩
    isplitl [Hv]; · iexact Hv
    · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, _⟩ Hw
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
          by simp [dataValLookup?, hhlook],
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
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₁ : ∀ σ, v₁.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        have hsymC₁ : ∀ σ, v₁.containsSym σ = Bool.true → S_sym σ = S_sym' σ :=
          fun σ hc => (hsymC σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        ihave Hv₁' := (OwnValLoanFrac.congr_LS hL₁ hS₁ hsym₁).trans
          (OwnValLoanFrac.congr_symCtx hsymC₁) $$ Hv₁
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.pair w v₁) %(.pair w_llbc v₁_llbc) %(.pair hw hv₁)
            %(FracMap.add fb_w fb₁) %(FracMap.add fl_w fl₁) %v' [] [Hw Hv₁'] with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]
          iexists w_llbc, v₁_llbc, hw, hv₁, fb_w, fb₁, fl_w, fl₁
          iframe Hw Hv₁'; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc', hv'
          isplitl []
          · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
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
          by simp [dataValLookup?, hhlook],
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
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₀ : ∀ σ, v₀.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        have hsymC₀ : ∀ σ, v₀.containsSym σ = Bool.true → S_sym σ = S_sym' σ :=
          fun σ hc => (hsymC σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        ihave Hv₀' := (OwnValLoanFrac.congr_LS hL₀ hS₀ hsym₀).trans
          (OwnValLoanFrac.congr_symCtx hsymC₀) $$ Hv₀
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.pair v₀ w) %(.pair v₀_llbc w_llbc) %(.pair hv₀ hw)
            %(FracMap.add fb₀ fb_w) %(FracMap.add fl₀ fl_w) %v' [] [Hv₀' Hw] with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]
          iexists v₀_llbc, w_llbc, hv₀, hw, fb₀, fb_w, fl₀, fl_w
          iframe Hv₀' Hw; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc', hv'
          isplitl []
          · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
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
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hleft] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.left w τ₁) %(.left w_llbc τ₁') %(.inl hw)
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₁', hw; iframe Hw; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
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
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hright] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.right w τ₀) %(.right w_llbc τ₀') %(.inr hw)
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₀', hw; iframe Hw; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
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
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hbm] at hupd
        have hLℓ : L' ℓ = L ℓ := hL ℓ (val_lookup_containsLoan hbm (by simp [LLBCSharp.Val.containsLoan]))
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.borrowMut ℓ w) %(.borrowMut (L ℓ) w_llbc) %hw
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc; iframe Hw; ipureintro; rw [hLℓ]
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hh_upd']⟩
          iexact Hv'
    · -- `.loanShr` impossible since `hnotShr`
      simp [LLBCSharp.ValStep.isShared] at hnotShr

theorem OwnValLoanFrac.lookup_update_acc {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {S_sym : SymCtx}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv)
           w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))⌝ -∗
          OwnValLoanFrac γt L' S' ρ' fb_w fl_w w w_llbc hw S_sym -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              dataValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValLoanFrac γt L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv' S_sym) := by
  iintro Hv
  icases (OwnValLoanFrac.lookup_update_acc_sym hlook hnotShr) $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %hp, Hu, Hclose⟩
  iexists u_llbc, hu, fb_u, fb_ctx, fl_u, fl_ctx
  isplitl []; · ipureintro; exact hp
  iframe Hu
  iintro %L' %S' %ρ' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym⟩ Hw
  iapply Hclose $$ %L' %S' %ρ' %S_sym %w %w_llbc %hw %fb_w %fl_w %v' [] Hw
  ipureintro; exact ⟨hupd, hL, hS, hsym, fun _ _ => rfl⟩

/-! ### Top-Level `.loanShr` Creation & Ending (`vh.insideSharedValue = Bool.false`) -/

theorem OwnValLoanFrac.wrap_loanShr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_own u_shr : LLBC.Val} {hv : DataVal}
    {ℓ_new : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    (hnot_loan : v.containsLoan ℓ_new = Bool.false)
    (hrel : LLBC.ShareRel v_own u_shr) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_pl ↦shr[γt]{1} u_shr) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_own hv -∗
      ∃ (δ : Qp),
        (ℓ_pl ↦shr[γt]{δ} u_shr.stripShrLoans) ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_shr.stripShrLoans, hv))) ρ f_bor
          (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan)
          (.loanShr ℓ_new v) (.loanShr ℓ_pl u_shr) hv := by
  let L' := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  let S' := S.put ℓ_new (some (u_shr.stripShrLoans, hv))
  iintro #Haddr Hshr1 Hv
  icases (LLBC.Iris.shrLoanTok_addr_equiv (γt := γt) (a := a)).mp $$ [Hshr1] with ⟨_, Hc1⟩
  · iframe Haddr Hshr1
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact (ShrCtx.put_ne S _ hne).symm
  ihave Hv' := OwnValLoanFrac.congr_LS hL hS (fun _ _ => rfl) $$ Hv
  icases (OwnShrPayload.of_shareRel hrel) $$ [Hv' Hc1] with Hpay1
  · iframe Hv' Hc1
  icases OwnShrPayload.carve $$ Hpay1 with ⟨%δ, %q_keep, %hsum, Hkeep, Hcarved⟩
  icases (LLBC.Iris.shrLoanTok_addr_equiv (γt := γt) (a := a)).mpr $$ [Hcarved] with ⟨_, Hshr_out⟩
  · iframe Haddr Hcarved
  iexists δ
  isplitl [Hshr_out]; · iexact Hshr_out
  · dsimp only [OwnValLoanFrac]
    have hL_self : (if (ℓ_new == ℓ_new) = Bool.true then ℓ_pl else L ℓ_new) = ℓ_pl := by simp
    have hS_self : S' ℓ_new = some (u_shr.stripShrLoans, hv) := ShrCtx.put_self _ _ _
    iexists q_keep, (PosFrac.const δ), a, u_shr, f_loan
    rw [PosFrac.const_toShrFrac]
    isplitl []; · ipureintro; exact ⟨hsum, by simp, hS_self, rfl⟩
    isplitl []; · rw [hL_self]; iexact Haddr
    iexact Hkeep

/-- Synchronous shared-token unwrapping of a `.loanShr ℓ_in v`: returns `ℓ_in ↦shr[γt]{1} u_in_shr`
    alongside a continuation converting any `w_own` with `LLBC.ShareRel w_own u_in_shr` back into
    `OwnValLoanFrac`. -/
theorem OwnValLoanFrac.unwrap_loanShr_shr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {ℓ_in : LLBCSharp.Loan}
    (hnot_in : v.containsLoanShr ℓ_in = Bool.false) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan (.loanShr ℓ_in v) v_llbc hv -∗
      ∃ a u_in_shr,
        ⌜v_llbc = .loanShr (L ℓ_in) u_in_shr⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦shr[γt]{1} u_in_shr) ∗
        (∀ w_own : LLBC.Val, ⌜LLBC.ShareRel w_own u_in_shr⌝ -∗
          OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v w_own hv) := by
  dsimp only [OwnValLoanFrac]
  iintro Htok ⟨%q_keep, %q_out, %a, %u_in_shr, %fl_in, ⟨%hq, %heq_vl, %hS, %hfl⟩, #Haddr, Hpay⟩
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
  ihave Htok0 : optShrTok (GF := GF) γt L S ℓ_in (some q_out.toShrFrac) $$ [Htok]
  · rw [← hfl_self]; iexact Htok
  ihave Htok' : (∃ a_pl u_pl hv_s,
      ⌜S ℓ_in = some (u_pl, hv_s)⌝ ∗ shrLoanTokFrac γt (L ℓ_in) q_out.toShrFrac u_pl ∗
        (L ℓ_in ↦addr a_pl)) $$ [Htok0]
  · dsimp only [optShrTok]; iexact Htok0
  icases Htok' with ⟨%a_pl, %u_pl, %hv_s, %hS', Hshr, _⟩
  rw [hS] at hS'; cases hS'
  icases (shrLoanTokFrac_addr_equiv (γt := γt) (a := a)).mp $$ [Hshr] with ⟨_, Hcells_out⟩
  · iframe Haddr Hshr
  ihave Hcells_out' : shrValCellsN (GF := GF) γt q_out.val a u_in_shr.stripShrLoans $$ [Hcells_out]
  · rw [show q_out.val = q_out.toShrFrac.val from rfl]; iexact Hcells_out
  icases OwnShrPayload.absorb $$ [Hpay Hcells_out'] with Hpay_sum
  · iframe Hpay Hcells_out'
  ihave Hpay1 : OwnShrPayload (GF := GF) γt L S ρ 1 a f_bor fl_in v u_in_shr hv $$ [Hpay_sum]
  · rw [hq]; iexact Hpay_sum
  icases OwnShrPayload.split_shrValCells $$ Hpay1 with ⟨Hcells1, Hwand⟩
  icases (LLBC.Iris.shrLoanTok_addr_equiv (γt := γt) (a := a)).mpr $$ [Hcells1] with ⟨_, Hshr1⟩
  · iframe Haddr Hcells1
  iexists a, u_in_shr
  isplitl []; · ipureintro; rfl
  isplitl []; · iexact Haddr
  isplitl [Hshr1]; · iexact Hshr1
  · iintro %w_own %hrel
    rw [← hfl_rest]
    iapply Hwand; ipureintro; exact hrel

/-- Plain-`fupd` unwrapping under `↑LLBC.Iris.syncN ⊆ E`: converts `.loanShr ℓ_in v` to an owned
    `L ℓ_in ↦mut[γt] w_own` and `OwnValLoanFrac ... v w_own hv` with `LLBC.ShareRel w_own u_in_shr`. -/
theorem OwnValLoanFrac.unwrap_loanShr {E : CoPset} {γt : LLBC.ThreadId}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {ℓ_in : LLBCSharp.Loan}
    (hnot_in : v.containsLoanShr ℓ_in = Bool.false) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan (.loanShr ℓ_in v) v_llbc hv ={E}=∗
      ∃ a u_in_shr w_own,
        ⌜v_llbc = .loanShr (L ℓ_in) u_in_shr ∧ LLBC.ShareRel w_own u_in_shr⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦mut[γt] w_own) ∗
        OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v w_own hv := by
  iintro Htok Hv
  icases (OwnValLoanFrac.unwrap_loanShr_shr hnot_in) $$ Htok Hv with
    ⟨%a, %u_in_shr, %heq, #Haddr, Hshr1, Hwand⟩
  imod (LLBC.Iris.shrLoanTok_unshare_gen hsub) $$ Hshr1 with ⟨%w_own, %hprops, Hmut⟩
  imodintro
  iexists a, u_in_shr, w_own
  isplit; · ipureintro; exact ⟨heq, hprops.1⟩
  iframe Haddr Hmut
  iapply Hwand; ipureintro; exact hprops.1

/-- Synchronous convenience specialization of `unwrap_loanShr_shr` when `LLBC.ShareRel u_in u_in`
    holds (e.g., for `Freeze` / unshared values). -/
theorem OwnValLoanFrac.unwrap_loanShr_freeze {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {ℓ_in : LLBCSharp.Loan}
    (hnot_in : v.containsLoanShr ℓ_in = Bool.false)
    (hfreeze : ∀ u_in, v_llbc = .loanShr (L ℓ_in) u_in → LLBC.ShareRel u_in u_in) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan (.loanShr ℓ_in v) v_llbc hv -∗
      ∃ a u_in_llbc,
        ⌜v_llbc = .loanShr (L ℓ_in) u_in_llbc⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦shr[γt]{1} u_in_llbc) ∗
        OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v u_in_llbc hv := by
  iintro Htok Hv
  icases (OwnValLoanFrac.unwrap_loanShr_shr hnot_in) $$ Htok Hv with
    ⟨%a, %u_in_llbc, %heq, #Haddr, Hshr1, Hwand⟩
  iexists a, u_in_llbc
  isplit; · ipureintro; exact heq
  iframe Haddr Hshr1
  iapply Hwand; ipureintro; exact hfreeze u_in_llbc heq

theorem OwnValLoanFrac.create_top_loanShr_at_hole {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v u v' : LLBCSharp.Val}
    {v_llbc u_own u_shr v_llbc' : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ_new : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_new u) = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hllbc_look : v_llbc.lookup (toLLBCValHole vh) = some u_own)
    (hllbc_upd : v_llbc.update (toLLBCValHole vh) (.loanShr ℓ_pl u_shr) = some v_llbc')
    (hnot_loan : v.containsLoan ℓ_new = Bool.false)
    (hrel : LLBC.ShareRel u_own u_shr) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_pl ↦shr[γt]{1} u_shr) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv -∗
      ∃ (δ : Qp) (hu : DataVal),
        ⌜dataValLookup? hv vh = some hu⌝ ∗
        (ℓ_pl ↦shr[γt]{δ} u_shr.stripShrLoans) ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_shr.stripShrLoans, hu))) ρ
          f_bor (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan) v' v_llbc' hv := by
  let L' := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  iintro #Haddr Hshr1 Hv
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_own', %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hvl', %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
  rw [hllbc_look] at hvl'; cases hvl'
  have hnot_u : u.containsLoan ℓ_new = Bool.false := by
    cases hu_c : u.containsLoan ℓ_new with
    | false => rfl
    | true => rw [val_lookup_containsLoan hlook hu_c] at hnot_loan; cases hnot_loan
  icases (OwnValLoanFrac.wrap_loanShr hnot_u hrel) $$ Haddr Hshr1 Hu with ⟨%δ, Hcarved, Hwrapped⟩
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true →
      (S.put ℓ_new (some (u_shr.stripShrLoans, hu))) ℓ = S ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact ShrCtx.put_ne S _ hne
  icases Hclose $$ %L' %(S.put ℓ_new (some (u_shr.stripShrLoans, hu))) %ρ
      %(.loanShr ℓ_new u) %(.loanShr (L' ℓ_new) u_shr) %hu
      %fb_u %(FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) fl_u) %v' [] [Hwrapped] with
    ⟨%v_llbc'', %hv'', ⟨%hv_upd'', %hh_upd''⟩, Hv''⟩
  · ipureintro; exact ⟨hupd, hL, hS, fun _ _ => rfl⟩
  · have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
    rw [hL_self]; iexact Hwrapped
  have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
  rw [hL_self, hllbc_upd] at hv_upd''; cases hv_upd''
  have hh_self : dataValUpdate? hv vh hu = some hv := dataValUpdate?_self hv vh hhl
  rw [hh_self] at hh_upd''; cases hh_upd''
  iexists δ, hu
  isplitl []; · ipureintro; exact hhl
  iframe Hcarved
  rw [← hfb, FracMap.add_assoc, ← hfl]
  iexact Hv''

/-- Synchronous shared-token ending of a top-level `.loanShr ℓ_in w` at `vh`: returns
    `L ℓ_in ↦shr[γt]{1} u_in_shr` together with a continuation converting any `w_own` with
    `LLBC.ShareRel w_own u_in_shr` into updated `OwnValLoanFrac` at `v_llbc'`. -/
theorem OwnValLoanFrac.end_top_loanShr_at_hole_shr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v w v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ_in : LLBCSharp.Loan}
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (huniq : v.countLoanShr ℓ_in ≤ 1) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv -∗
      ∃ u_in_shr a,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) u_in_shr)⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦shr[γt]{1} u_in_shr) ∗
        (∀ w_own : LLBC.Val, ⌜LLBC.ShareRel w_own u_in_shr⌝ -∗
          ∃ v_llbc',
            ⌜v_llbc.update (toLLBCValHole vh) w_own = some v_llbc'⌝ ∗
            OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v' v_llbc' hv) := by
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
  ihave Htok' : optShrTok (GF := GF) γt L S ℓ_in (fl_u ℓ_in) $$ [Htok]
  · rw [← hfl_eq]; iexact Htok
  icases (OwnValLoanFrac.unwrap_loanShr_shr hw_not) $$ Htok' Hu with
    ⟨%a, %u_in_shr, %heq_ul, #Haddr, Hshr1, Hwand⟩
  subst heq_ul
  have hh_self : dataValUpdate? hv vh hu = some hv := dataValUpdate?_self hv vh hhl
  have hfl_rest : FracMap.add (fun ℓ' => if ℓ' == ℓ_in then none else fl_u ℓ') fl_ctx =
      (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') := by
    funext ℓ'; by_cases h : ℓ' = ℓ_in
    · subst h; simp [hctx_none]
    · simp [h, hfl]
  iexists u_in_shr, a
  isplitl []; · ipureintro; exact hvl
  iframe Haddr Hshr1
  iintro %w_own %hrel
  ihave Hw := Hwand $$ %w_own %hrel
  icases Hclose $$ %L %S %ρ %w %w_own %hu %fb_u
      %(fun ℓ' => if ℓ' == ℓ_in then none else fl_u ℓ') %v' [] Hw with
    ⟨%v_llbc', %hv', ⟨%hv_upd, %hh_upd⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [hh_self] at hh_upd; cases hh_upd
  iexists v_llbc'
  isplitl []; · ipureintro; exact hv_upd
  rw [hfb, ← hfl_rest]; iexact Hv'

/-- Plain-`fupd` ending of a top-level `.loanShr ℓ_in w` at `vh` under `↑LLBC.Iris.syncN ⊆ E`:
    reclaims `L ℓ_in ↦shr[γt] u_in_shr` into `L ℓ_in ↦mut[γt] w_own` and updates
    `OwnValLoanFrac` to `w_own` with `LLBC.ShareRel w_own u_in_shr`. -/
theorem OwnValLoanFrac.end_top_loanShr_at_hole {E : CoPset} {γt : LLBC.ThreadId}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v w v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ_in : LLBCSharp.Loan}
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (huniq : v.countLoanShr ℓ_in ≤ 1) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv ={E}=∗
      ∃ u_in_shr w_own v_llbc' a,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) u_in_shr) ∧
          v_llbc.update (toLLBCValHole vh) w_own = some v_llbc' ∧
          LLBC.ShareRel w_own u_in_shr⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦mut[γt] w_own) ∗
        OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v' v_llbc' hv := by
  iintro Htok Hv
  icases (OwnValLoanFrac.end_top_loanShr_at_hole_shr hlook hupd hnotShr huniq) $$ Htok Hv with
    ⟨%u_in_shr, %a, %hvl, #Haddr, Hshr1, Hwand⟩
  imod (LLBC.Iris.shrLoanTok_unshare_gen hsub) $$ Hshr1 with ⟨%w_own, %hprops, Hmut⟩
  icases Hwand $$ %w_own %hprops.1 with ⟨%v_llbc', %hv_upd, Hv'⟩
  imodintro
  iexists u_in_shr, w_own, v_llbc', a
  isplit; · ipureintro; exact ⟨hvl, hv_upd, hprops.1⟩
  iframe Haddr Hmut Hv'

/-- Synchronous convenience specialization of `end_top_loanShr_at_hole_shr` when
    `LLBC.ShareRel u_in u_in` holds (e.g., for `Freeze` / unshared values). -/
theorem OwnValLoanFrac.end_top_loanShr_at_hole_freeze {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v w v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ_in : LLBCSharp.Loan}
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (huniq : v.countLoanShr ℓ_in ≤ 1)
    (hfreeze : ∀ u_in, v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) u_in) →
      LLBC.ShareRel u_in u_in) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv -∗
      ∃ w_llbc v_llbc' a,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) w_llbc) ∧
          v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc'⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦shr[γt]{1} w_llbc) ∗
        OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v' v_llbc' hv := by
  iintro Htok Hv
  icases (OwnValLoanFrac.end_top_loanShr_at_hole_shr hlook hupd hnotShr huniq) $$ Htok Hv with
    ⟨%w_llbc, %a, %hvl, #Haddr, Hshr1, Hwand⟩
  icases Hwand $$ %w_llbc %(hfreeze w_llbc hvl) with ⟨%v_llbc', %hv_upd, Hv'⟩
  iexists w_llbc, v_llbc', a
  isplit; · ipureintro; exact ⟨hvl, hv_upd⟩
  iframe Haddr Hshr1 Hv'

/-! ### Hole Focusing Inside `OwnShrPayload` & In-Place Sub-Loan Carving/Ending -/

theorem OwnShrPayload.lookup_acc {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {S_sym : SymCtx} (hlook : v.lookup vh = some u) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu q_u a_u fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          (v_llbc.stripShrLoans).lookup (stripShrValHole vh) = some u_llbc.stripShrLoans ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        LLBC.Iris.HasShrHoleAddr a v_llbc.stripShrLoans (stripShrValHole vh) a_u ∗
        OwnShrPayload γt L S ρ q_u a_u fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv)
           w w_llbc fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            w_llbc.sizeof = u_llbc.sizeof ∧
            w_llbc.stripShrLoans = u_llbc.stripShrLoans ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))⌝ -∗
          OwnShrPayload γt L' S' ρ' q_u a_u fb_w fl_w w w_llbc hu S_sym -∗
          ∃ v_llbc',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              v_llbc'.sizeof = v_llbc.sizeof ∧
              v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
            OwnShrPayload γt L' S' ρ' q_amb a (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv S_sym) := by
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
          by simp [dataValLookup?, hhlook],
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
        have hsym₁ : ∀ σ, v₁.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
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
          by simp [dataValLookup?, hhlook],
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
        have hsym₀ : ∀ σ, v₀.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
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
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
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
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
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
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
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
          by simp [dataValLookup?, hhlook],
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
theorem OwnValLoanFrac.lookup_loanShr_sub_acc {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v w_s u : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {vh_loan vh_sub : LLBCSharp.ValHole} {ℓ_s : LLBCSharp.Loan}
    {S_sym : SymCtx}
    (hlook_loan : v.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hlook_sub : w_s.lookup vh_sub = some u) :
    let vh := (vh_loan.step .loanShr).append vh_sub
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ a_s w_s_llbc hw_s u_llbc hu q_u a_u fb_u fb_ctx fl_u fl_ctx,
        ⌜S ℓ_s = some (LLBC.Val.stripShrLoans w_s_llbc, hw_s) ∧
          v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          (LLBC.Val.stripShrLoans w_s_llbc).lookup (stripShrValHole vh_sub) =
            some (LLBC.Val.stripShrLoans u_llbc) ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        (L ℓ_s ↦addr a_s) ∗
        LLBC.Iris.HasShrHoleAddr a_s (LLBC.Val.stripShrLoans w_s_llbc) (stripShrValHole vh_sub) a_u ∗
        OwnShrPayload γt L S ρ q_u a_u fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv)
           w w_llbc fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            w_llbc.sizeof = u_llbc.sizeof ∧
            w_llbc.stripShrLoans = u_llbc.stripShrLoans ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))⌝ -∗
          OwnShrPayload γt L' S' ρ' q_u a_u fb_w fl_w w w_llbc hu S_sym -∗
          ∃ v_llbc',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              v_llbc'.sizeof = v_llbc.sizeof ∧
              v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
            OwnValLoanFrac γt L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv S_sym) := by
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
    have hhlook_step : dataValLookup? hv (vh_loan.step .loanShr) = some hw_s := by
      simp [dataValLookup?, hhlook]
    isplitl []
    · ipureintro
      refine ⟨hS_s,
        by rw [show toLLBCValHole vh = ((toLLBCValHole vh_loan).step .loanShr).append (toLLBCValHole vh_sub)
               from toLLBCValHole_append _ _, llbc_lookup_append hplook_step, hwslook],
        hwsstrip,
        by rw [show vh = (vh_loan.step .loanShr).append vh_sub from rfl,
               dataValLookup?_append hhlook_step, hhu_look],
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
      have hsym_ws : ∀ σ, w_s.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ) :=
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
        have hh_self : dataValUpdate? hv vh_loan hw_s = some hv := dataValUpdate?_self hv vh_loan hhlook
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
    have htop_h_s : dataValLookup? hv (vh_top.step .loanShr) = some hw_top := by
      simp [dataValLookup?, htop_hlook]
    have hmid_h_s : dataValLookup? hw_top (vh_mid.step .loanShr) = some hw_s := by
      simp [dataValLookup?, hmid_hlook]
    isplitl []
    · ipureintro
      refine ⟨hS_s, ?_, hsub_strip, ?_, ?_, ?_, ?_⟩
      · rw [hvh_eq, toLLBCValHole_append]; dsimp only [toLLBCValHole, toLLBCValStep]
        rw [llbc_lookup_append htop_llbc_s, toLLBCValHole_append]; dsimp only [toLLBCValHole, toLLBCValStep]
        rw [llbc_lookup_append hmid_llbc_s, hsub_look]
      · rw [hvh_eq, dataValLookup?_append htop_h_s, dataValLookup?_append hmid_h_s, hsub_hlook]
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
      have hsym_wt : ∀ σ, w_top.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ) :=
        fun σ hc => hsym σ (val_lookup_containsSym hlook_top (by simpa [LLBCSharp.Val.containsSym] using hc))
      have hL_ws : ∀ ℓ, w_s.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc =>
        hL_wt ℓ (val_lookup_containsLoan hlook_mid (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hS_ws : ∀ ℓ, w_s.containsLoan ℓ = Bool.true → S' ℓ = S ℓ := fun ℓ hc =>
        hS_wt ℓ (val_lookup_containsLoan hlook_mid (by simp [LLBCSharp.Val.containsLoan, hc]))
      have hsym_ws : ∀ σ, w_s.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ) :=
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
        have hh_self : dataValUpdate? hv vh_top hw_top = some hv := dataValUpdate?_self hv vh_top htop_hlook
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
theorem OwnValLoanFrac.lookup_shr_acc {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v u : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {S_sym : SymCtx}
    (hin : vh.insideSharedValue = Bool.true)
    (hlook : v.lookup vh = some u) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu q_u a_u fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        OwnShrPayload γt L S ρ q_u a_u fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv)
           w w_llbc fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            w_llbc.sizeof = u_llbc.sizeof ∧
            w_llbc.stripShrLoans = u_llbc.stripShrLoans ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))⌝ -∗
          OwnShrPayload γt L' S' ρ' q_u a_u fb_w fl_w w w_llbc hu S_sym -∗
          ∃ v_llbc',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              v_llbc'.sizeof = v_llbc.sizeof ∧
              v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
            OwnValLoanFrac γt L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv S_sym) := by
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

/-- **Nested sub-loan carving pinned to `PlaceResFocus` address (`carve_subloan_at_loanShr_sub`)**:
    when `vh = (vh_loan.step .loanShr).append vh_sub` with `v.lookup vh_loan = some (.loanShr ℓ_s w_s)`
    and `w_s.lookup vh_sub = some u`, equates the hole's address with `a : PL.Addr` from
    `HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a` and mints `(ℓ_pl ↦addr a) ∗ (ℓ_pl ↦shr[γt]{δ} u_sub)`
    via `loanAddrTok_alloc` at any mask `E` (without `LLBCInv`). -/
theorem OwnValLoanFrac.carve_subloan_at_loanShr_sub {E : CoPset} {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v w_s u v' : LLBCSharp.Val}
    {v_llbc u_pl : LLBC.Val} {hv hv_s : DataVal}
    {vh_loan vh_sub : LLBCSharp.ValHole} {ℓ_s ℓ_new : LLBCSharp.Loan}
    {a_r a : PL.Addr} {S_sym : SymCtx}
    (hlook_loan : v.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hlook_sub : w_s.lookup vh_sub = some u)
    (hupd : v.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ_new u) = some v')
    (hS_s : S ℓ_s = some (u_pl, hv_s))
    (hnot_loan : v.containsLoan ℓ_new = Bool.false) :
    ⊢@{IProp GF}
      (L ℓ_s ↦addr a_r) -∗
      LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym ={E}=∗
      ∃ (ℓ_pl : LLBC.Loan) (δ : Qp) (u_llbc v_llbc' : LLBC.Val) (hu : DataVal),
        ⌜v_llbc.lookup (toLLBCValHole ((vh_loan.step .loanShr).append vh_sub)) = some u_llbc ∧
          u_pl.lookup (stripShrValHole vh_sub) = some u_llbc.stripShrLoans ∧
          v_llbc.update (toLLBCValHole ((vh_loan.step .loanShr).append vh_sub)) (.loanShr ℓ_pl u_llbc) = some v_llbc' ∧
          v_llbc'.sizeof = v_llbc.sizeof ∧
          v_llbc'.stripShrLoans = v_llbc.stripShrLoans ∧
          u_llbc.isLLBC = Bool.true ∧
          dataValLookup? hv ((vh_loan.step .loanShr).append vh_sub) = some hu⌝ ∗
        (ℓ_pl ↦addr a) ∗
        (ℓ_pl ↦shr[γt]{δ} u_llbc.stripShrLoans) ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_llbc.stripShrLoans, hu))) ρ f_bor
          (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan) v' v_llbc' hv S_sym := by
  let vh := (vh_loan.step .loanShr).append vh_sub
  iintro #Haddr_r #Hha Hv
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
  imod (LLBC.Iris.loanAddrTok_alloc a) with ⟨%ℓ_pl, #Haddr_pl⟩
  icases (LLBC.Iris.shrLoanTok_addr_equiv (γt := γt) (a := a)).mpr $$ [Hcarved] with ⟨_, Hshr_pl⟩
  · iframe Haddr_pl Hcarved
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
    `optShrTok γt L S ℓ_in (f_loan ℓ_in)`, absorbs `shrValCells q_out` via `OwnShrPayload.absorb`,
    and unwraps `.loanShr ℓ_in w` to `w` (and `.loanShr (L ℓ_in) w_llbc` to `w_llbc`). -/
theorem OwnValLoanFrac.end_subloan_at_hole {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v w v' : LLBCSharp.Val}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ_in : LLBCSharp.Loan} {S_sym : SymCtx}
    (hin : vh.insideSharedValue = Bool.true)
    (hlook : v.lookup vh = some (.loanShr ℓ_in w))
    (hupd : v.update vh w = some v')
    (huniq : v.countLoanShr ℓ_in ≤ 1) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym -∗
      ∃ w_llbc v_llbc',
        ⌜v_llbc.lookup (toLLBCValHole vh) = some (.loanShr (L ℓ_in) w_llbc) ∧
          v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
          w_llbc.isLLBC = Bool.true ∧
          v_llbc'.sizeof = v_llbc.sizeof ∧
          v_llbc'.stripShrLoans = v_llbc.stripShrLoans⌝ ∗
        OwnValLoanFrac γt L S ρ f_bor (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v' v_llbc' hv S_sym := by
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
      OwnShrPayload γt L S ρ q_keep a_u fb_u f_loan_in w v_in_llbc hu S_sym) $$ [Hu]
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
  ihave Htok0 : optShrTok (GF := GF) γt L S ℓ_in (some q_out.toShrFrac) $$ [Htok]
  · rw [← hfl_self]; iexact Htok
  ihave Htok' : (∃ a_pl u_pl hv_s,
      ⌜S ℓ_in = some (u_pl, hv_s)⌝ ∗ shrLoanTokFrac γt (L ℓ_in) q_out.toShrFrac u_pl ∗
        (L ℓ_in ↦addr a_pl)) $$ [Htok0]
  · dsimp only [optShrTok]; iexact Htok0
  icases Htok' with ⟨%_, %u_pl, %hv_s, %hS_in', Hshr, _⟩
  rw [hS_in] at hS_in'; cases hS_in'
  icases (shrLoanTokFrac_addr_equiv (γt := γt) (a := a_u)).mp $$ [Hshr] with ⟨_, Hcells_out⟩
  · iframe Haddr_in Hshr
  ihave Hcells_out' : shrValCellsN (GF := GF) γt q_out.val a_u w_llbc.stripShrLoans $$ [Hcells_out]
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

/-! ### RustBelt `Send` / `Sync` Thread-Independence Helpers -/

theorem OwnPlainValTy.ownVal_send {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    {vs : PL.PLVal} {γt γt' : LLBC.ThreadId}
    (hsend : τ.isSend = Bool.true) (hplain : OwnPlainValTy τ v hv) :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢ LLBC.Iris.ownVal γt' v vs :=
  LLBC.Iris.ownVal_send (by simpa [toLLBCTy_isSend] using hsend) (OwnPlainValTy.to_llbc.mp hplain)

theorem OwnPlainValTy.ownValCells_send {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    {a : PL.Addr} {γt γt' : LLBC.ThreadId}
    (hsend : τ.isSend = Bool.true) (hplain : OwnPlainValTy τ v hv) :
    LLBC.Iris.ownValCells (GF := GF) γt a v ⊢ LLBC.Iris.ownValCells γt' a v :=
  LLBC.Iris.ownValCells_send (by simpa [toLLBCTy_isSend] using hsend) (OwnPlainValTy.to_llbc.mp hplain)

theorem OwnPlainValTy.mutLoanTok_send {τ : LLBCSharp.Ty} {ℓ : LLBC.Loan} {v : LLBC.Val}
    {hv : DataVal} {γt γt' : LLBC.ThreadId}
    (hsend : τ.isSend = Bool.true) (hplain : OwnPlainValTy τ v hv) :
    (ℓ ↦mut[γt] v) ⊢@{IProp GF} (ℓ ↦mut[γt'] v) :=
  LLBC.Iris.mutLoanTok_send (by simpa [toLLBCTy_isSend] using hsend) (OwnPlainValTy.to_llbc.mp hplain)

theorem ShrPlainValTy.shrValCells_sync {τ : LLBCSharp.Ty} {u : LLBC.Val} {hv : DataVal}
    {q : Qp} {a : PL.Addr} {γt γt' : LLBC.ThreadId}
    (hsync : τ.isSync = Bool.true) (hplain : ShrPlainValTy τ u hv) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢ LLBC.Iris.shrValCells γt' q a u :=
  LLBC.Iris.shrValCells_sync (by simpa [toLLBCTy_isSync] using hsync) (ShrPlainValTy.to_llbc.mp hplain)

theorem ShrPlainValTy.shrLoanTok_sync {τ : LLBCSharp.Ty} {ℓ : LLBC.Loan} {q : Qp}
    {u : LLBC.Val} {hv : DataVal} {γt γt' : LLBC.ThreadId}
    (hsync : τ.isSync = Bool.true) (hplain : ShrPlainValTy τ u hv) :
    (ℓ ↦shr[γt]{q} u) ⊢@{IProp GF} (ℓ ↦shr[γt']{q} u) :=
  LLBC.Iris.shrLoanTok_sync (by simpa [toLLBCTy_isSync] using hsync) (ShrPlainValTy.to_llbc.mp hplain)

/-! ### Stage 1a Symbolic Wrapping, Expansion, & Forget Lemmas -/

/-- Key-preserving `ShareRel` upgrade at `q_amb = 1`: converts `OwnValLoanFrac γt ... v v_own hv S_sym`
    and `shrValCells γt 1 a u_shr` (with `ShareKeysMatch adtEnv v_own u_shr`) into `OwnShrPayload`
    under a context `S_sym'` satisfying `ShareSymRel`. -/
theorem OwnShrPayload.of_shareRel_sym {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_own u_shr : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hlin : valSymBLinear v = Bool.true)
    (hk : ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_own hv S_sym ∗
      LLBC.Iris.shrValCells γt 1 a u_shr ⊢
      ∃ S_sym', ⌜ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym'⌝ ∗
        OwnShrPayload γt L S ρ 1 a f_bor f_loan v u_shr hv S_sym' := by
  induction v generalizing a f_bor f_loan v_own u_shr hv S_sym with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    iintro ⟨Hv, Hc⟩
    iexists S_sym
    isplit; · ipureintro; exact ShareSymRel.refl_of_noSymB (fun _ => rfl)
    icases (OwnValLoanFrac.congr_symCtx_of_symB (GF := GF) (γt := γt) (L := L) (S := S)
      (ρ := ρ) (f_bor := f_bor) (f_loan := f_loan) (v_llbc := v_own) (hv := hv)
      (S_sym₀ := S_sym) (S_sym₁ := SymCtx.empty) (fun _ hc => by cases hc)).mp $$ Hv with Hconv
    iapply (OwnShrPayload.congr_symCtx_of_symB (GF := GF) (γt := γt) (L := L) (S := S)
      (ρ := ρ) (q_amb := 1) (a := a) (f_bor := f_bor) (f_loan := f_loan) (v_llbc := u_shr)
      (hv := hv) (S_sym₀ := SymCtx.empty) (S_sym₁ := S_sym) (fun _ hc => by cases hc)).mp
    iapply OwnShrPayload.of_shareRel hk.to_shareRel
    iframe Hc Hconv
  | loanShr ℓ _ _ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    iintro ⟨⟨%q_k, %q_o, %a', %v_in, %fl_in, %hp, #Haddr', Hsub⟩, Hc⟩
    rcases hp with ⟨hq, rfl, hS, hfl⟩
    cases hk
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr' Hc with %ha_eq
    subst ha_eq
    iexists S_sym
    isplit; · ipureintro; exact ShareSymRel.refl_of_noSymB (fun _ => rfl)
    iexists q_k, q_o, v_in, fl_in
    iframe Haddr' Hsub
    ipureintro; exact ⟨hq, rfl, hS, hfl⟩
  | symB σ τ =>
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_val]
    iintro ⟨⟨%shrOrig, %hp⟩, Hc⟩
    rcases hp with ⟨hlook, hsym, hmatch, htok, hsz, rfl, rfl⟩
    let S_sym' := S_sym.put σ (.shared u_shr shrOrig)
    iexists S_sym'
    isplit
    · ipureintro
      refine ⟨fun σ' hc => ?_, fun σ' hf => ?_⟩
      · simp only [valContainsOwnedSymB, beq_iff_eq] at hc; subst hc
        exact ⟨v_own, u_shr, shrOrig, hsym, SymCtx.put_self _ _ _, hk⟩
      · exact SymCtx.put_ne _ (fun h => by subst h; simp [valContainsOwnedSymB] at hf) _
    iexists shrOrig
    isplit
    · ipureintro
      have hmatch_shr := hk.symTyMatches_iff.mp hmatch
      have hleaves := hk.symShrLeaves_eq τ hv
      exact ⟨hlook, SymCtx.put_self _ _ _, hmatch_shr, hleaves ▸ htok,
        hk.to_shareRel.sizeof_eq.trans hsz, rfl, rfl⟩
    · iapply (shrValCellsN_constQp γt 1 a _).mpr; iexact Hc
  | borrowMut ℓ v₀ ih =>
    have hlin' : valSymBLinear v₀ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%v_in, %heq_v, Hv⟩, Hc⟩
    subst heq_v
    cases hk with | @borrowMut _ _ u_in hk_in =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨%a', #Haddr, Hptr, Hc_in⟩
    icases ih hlin' hk_in $$ [Hv Hc_in] with ⟨%S_sym', %hrel, Hpay⟩
    · iframe Hv Hc_in
    iexists S_sym'
    isplit; · ipureintro; exact hrel
    iexists a', u_in; iframe Haddr Hptr Hpay; ipureintro; rfl
  | left v₀ τ₁ ih =>
    have hlin' : valSymBLinear v₀ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%v_in, %τ₁', %h₀, %hp, Hv⟩, Hc⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hk with | @left _ u_in _ hk₀ =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨Htag, Hc_in, Hpad⟩
    icases ih hlin' hk₀ $$ [Hv Hc_in] with ⟨%S_sym', %hrel, Hpay⟩
    · iframe Hv Hc_in
    iexists S_sym'
    isplit; · ipureintro; exact hrel
    iexists u_in, τ₁', h₀; iframe Htag Hpay Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | right v₁ τ₀ ih =>
    have hlin' : valSymBLinear v₁ = Bool.true := by
      simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_here, PosFrac.one_step]
    iintro ⟨⟨%v_in, %τ₀', %h₀, %hp, Hv⟩, Hc⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hk with | @right _ u_in _ hk₁ =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨Htag, Hc_in, Hpad⟩
    icases ih hlin' hk₁ $$ [Hv Hc_in] with ⟨%S_sym', %hrel, Hpay⟩
    · iframe Hv Hc_in
    iexists S_sym'
    isplit; · ipureintro; exact hrel
    iexists u_in, τ₀', h₀; iframe Htag Hpay Hpad; ipureintro; exact ⟨rfl, hsz, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨hlin₀, hlin₁, hdisj⟩ := valSymBLinear_pair hlin
    dsimp only [OwnValLoanFrac, OwnShrPayload]
    rw [PosFrac.one_step, PosFrac.one_step]
    iintro ⟨⟨%v₀', %v₁', %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, Hv₀, Hv₁⟩, Hc⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    cases hk with | @pair _ _ u₀ u₁ hk₀ hk₁ =>
    ieval (dsimp only [LLBC.Iris.shrValCells]) at Hc
    icases Hc with ⟨Hc₀, Hc₁⟩
    icases ih₀ hlin₀ hk₀ $$ [Hv₀ Hc₀] with ⟨%S_sym₁, %hrel₀, Hpay₀⟩
    · iframe Hv₀ Hc₀
    have hag₁ : ∀ σ, valContainsSymB σ v₁ = Bool.true → S_sym σ = S_sym₁ σ := by
      intro σ hσ₁
      have hf₀ : valContainsOwnedSymB σ v₀ = Bool.false :=
        valContainsOwnedSymB_false_of_symB_false (by
          cases hc₀ : valContainsSymB σ v₀
          · rfl
          · exact absurd hσ₁ (by simp [hdisj σ hc₀]))
      exact (hrel₀.2 σ hf₀).symm
    ihave Hv₁' : OwnValLoanFrac (GF := GF) γt L S ρ fb₁ fl₁ v₁ v₁' h₁ S_sym₁ $$ [Hv₁]
    · iapply (OwnValLoanFrac.congr_symCtx_of_symB hag₁).mp; iexact Hv₁
    icases ih₁ hlin₁ hk₁ $$ [Hv₁' Hc₁] with ⟨%S_sym₂, %hrel₁, Hpay₁⟩
    · iframe Hv₁' Hc₁
    have hag₀ : ∀ σ, valContainsSymB σ v₀ = Bool.true → S_sym₁ σ = S_sym₂ σ := by
      intro σ hσ₀
      exact (hrel₁.2 σ (valContainsOwnedSymB_false_of_symB_false (hdisj σ hσ₀))).symm
    ihave Hpay₀' : OwnShrPayload (GF := GF) γt L S ρ 1 a fb₀ fl₀ v₀ u₀ h₀ S_sym₂ $$ [Hpay₀]
    · iapply (OwnShrPayload.congr_symCtx_of_symB hag₀).mp; iexact Hpay₀
    iexists S_sym₂
    isplit
    · ipureintro
      refine ⟨fun σ hc => ?_, fun σ hf => ?_⟩
      · simp only [valContainsOwnedSymB, Bool.or_eq_true] at hc
        rcases hc with hc₀ | hc₁
        · obtain ⟨vo, us, shr, h1, h2, hk'⟩ := hrel₀.1 σ hc₀
          have h3 := hrel₁.2 σ (valContainsOwnedSymB_false_of_symB_false (hdisj σ (valContainsOwnedSymB_imp hc₀)))
          exact ⟨vo, us, shr, h1, h3.trans h2, hk'⟩
        · obtain ⟨vo, us, shr, h1, h2, hk'⟩ := hrel₁.1 σ hc₁
          exact ⟨vo, us, shr, (hag₁ σ (valContainsOwnedSymB_imp hc₁)).symm ▸ h1, h2, hk'⟩
      · simp only [valContainsOwnedSymB, Bool.or_eq_false_iff] at hf
        exact (hrel₁.2 σ hf.2).trans (hrel₀.2 σ hf.1)
    iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁
    isplit; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    iframe Hpay₀' Hpay₁

/-- Symbolic-aware `.loanShr` wrapping: wraps `v` inside `.loanShr ℓ_new v`, transitioning
    any `.symB` inside `v` via `ShareSymRel` and carving a positive token `(ℓ_pl ↦shr{δ} ...)`. -/
theorem OwnValLoanFrac.wrap_loanShr_sym {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_own u_shr : LLBC.Val} {hv : DataVal}
    {ℓ_new : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {a : PL.Addr} {S_sym : SymCtx}
    (hlin : valSymBLinear v = Bool.true)
    (hnot_loan : v.containsLoan ℓ_new = Bool.false)
    (hk : ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_pl ↦shr[γt]{1} u_shr) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_own hv S_sym -∗
      ∃ (δ : Qp) (S_sym' : SymCtx),
        ⌜ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym'⌝ ∗
        (ℓ_pl ↦shr[γt]{δ} u_shr.stripShrLoans) ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_shr.stripShrLoans, hv))) ρ f_bor
          (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan)
          (.loanShr ℓ_new v) (.loanShr ℓ_pl u_shr) hv S_sym' := by
  let L' := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  let S' := S.put ℓ_new (some (u_shr.stripShrLoans, hv))
  iintro #Haddr Hshr1 Hv
  icases (LLBC.Iris.shrLoanTok_addr_equiv (γt := γt) (a := a)).mp $$ [Hshr1] with ⟨_, Hc1⟩
  · iframe Haddr Hshr1
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact (ShrCtx.put_ne S _ hne).symm
  ihave Hv' := OwnValLoanFrac.congr_LS hL hS (fun _ _ => rfl) $$ Hv
  icases (OwnShrPayload.of_shareRel_sym hlin hk) $$ [Hv' Hc1] with ⟨%S_sym', %hrel, Hpay1⟩
  · iframe Hv' Hc1
  icases OwnShrPayload.carve $$ Hpay1 with ⟨%δ, %q_keep, %hsum, Hkeep, Hcarved⟩
  icases (LLBC.Iris.shrLoanTok_addr_equiv (γt := γt) (a := a)).mpr $$ [Hcarved] with ⟨_, Hshr_out⟩
  · iframe Haddr Hcarved
  iexists δ, S_sym'
  isplitl []; · ipureintro; exact hrel
  isplitl [Hshr_out]; · iexact Hshr_out
  · dsimp only [OwnValLoanFrac]
    have hL_self : (if (ℓ_new == ℓ_new) = Bool.true then ℓ_pl else L ℓ_new) = ℓ_pl := by simp
    have hS_self : S' ℓ_new = some (u_shr.stripShrLoans, hv) := ShrCtx.put_self _ _ _
    iexists q_keep, (PosFrac.const δ), a, u_shr, f_loan
    rw [PosFrac.const_toShrFrac]
    isplitl []; · ipureintro; exact ⟨hsum, by simp, hS_self, rfl⟩
    isplitl []; · rw [hL_self]; iexact Haddr
    iexact Hkeep

/-- Symbolic-aware plain-`fupd` unwrapping under `↑LLBC.Iris.syncN ⊆ E` using `unshareValCells_keyed`:
    reclaims `(L ℓ_in ↦mut[γt] w_own)` and transitions `S_sym` via `UnshareSymRel`. -/
theorem OwnValLoanFrac.unwrap_loanShr_sym {E : CoPset} {γt : LLBC.ThreadId}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {ℓ_in : LLBCSharp.Loan} {S_sym : SymCtx}
    (hlin : valSymBLinear v = Bool.true)
    (hnot_in : v.containsLoanShr ℓ_in = Bool.false) :
    ⊢@{IProp GF}
      optShrTok γt L S ℓ_in (f_loan ℓ_in) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan (.loanShr ℓ_in v) v_llbc hv S_sym ={E}=∗
      ∃ a u_in_shr w_own S_sym',
        ⌜v_llbc = .loanShr (L ℓ_in) u_in_shr ∧
          ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) w_own u_in_shr ∧
          UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym'⌝ ∗
        (L ℓ_in ↦addr a) ∗
        (L ℓ_in ↦mut[γt] w_own) ∗
        OwnValLoanFrac γt L S ρ f_bor
          (fun ℓ' => if ℓ' == ℓ_in then none else f_loan ℓ') v w_own hv S_sym' := by
  dsimp only [OwnValLoanFrac]
  iintro Htok ⟨%q_keep, %q_out, %a, %u_in_shr, %fl_in, ⟨%hq, %heq_vl, %hS, %hfl⟩, #Haddr, Hpay⟩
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
  ihave Htok0 : optShrTok (GF := GF) γt L S ℓ_in (some q_out.toShrFrac) $$ [Htok]
  · rw [← hfl_self]; iexact Htok
  ihave Htok' : (∃ a_pl u_pl hv_s,
      ⌜S ℓ_in = some (u_pl, hv_s)⌝ ∗ shrLoanTokFrac γt (L ℓ_in) q_out.toShrFrac u_pl ∗
        (L ℓ_in ↦addr a_pl)) $$ [Htok0]
  · dsimp only [optShrTok]; iexact Htok0
  icases Htok' with ⟨%a_pl, %u_pl, %hv_s, %hS', Hshr, _⟩
  rw [hS] at hS'; cases hS'
  icases (shrLoanTokFrac_addr_equiv (γt := γt) (a := a)).mp $$ [Hshr] with ⟨_, Hcells_out⟩
  · iframe Haddr Hshr
  ihave Hcells_out' : shrValCellsN (GF := GF) γt q_out.val a u_in_shr.stripShrLoans $$ [Hcells_out]
  · rw [show q_out.val = q_out.toShrFrac.val from rfl]; iexact Hcells_out
  icases OwnShrPayload.absorb $$ [Hpay Hcells_out'] with Hpay_sum
  · iframe Hpay Hcells_out'
  ihave Hpay1 : OwnShrPayload (GF := GF) γt L S ρ 1 a f_bor fl_in v u_in_shr hv S_sym $$ [Hpay_sum]
  · rw [hq]; iexact Hpay_sum
  imod (OwnShrPayload.unshare_to_own_sym hsub hlin) $$ Hpay1 with ⟨%w_own, %S_sym', %hrel, Hw_own, Hcells⟩
  imodintro
  iexists a, u_in_shr, w_own, S_sym'
  isplit; · ipureintro; exact ⟨rfl, hrel.1, hrel.2⟩
  isplit; · iexact Haddr
  isplitl [Hcells]
  · icases (LLBC.Iris.mutLoanTok_addr_equiv (γt := γt) (a := a)).mpr $$ [Hcells] with ⟨_, Hmut⟩
    · iframe Haddr Hcells
    iexact Hmut
  · rw [← hfl_rest]; iexact Hw_own

/-- Expand a symbolic pair node `.symB σ (.pair τ₀ τ₁)` inside `OwnValLoanFrac` into
    `.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)` under `S_sym'` and updated `ρ'`. -/
theorem OwnValLoanFrac.expandSymPair {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hne : σ₀ ≠ σ₁) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.pair τ₀ τ₁)) v_llbc hv S_sym ⊢
      ∃ v₀ v₁ hv₀ hv₁ shrOrig shr₀ shr₁,
        ⌜v_llbc = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
          S_sym σ = some (.owned (.pair v₀ v₁) shrOrig) ∧
          shrOrig = shr₀ ++ shr₁ ∧
          splitShrFor τ₀ v₀ shrOrig = some (shr₀, shr₁) ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty ∧
          SymTyMatchesOwn τ₀ v₀ hv₀ ∧ SymTyMatchesOwn τ₁ v₁ hv₁ ∧
          SymShrTokMatch shr₀ (symShrLeaves τ₀ v₀ hv₀) ∧
          SymShrTokMatch shr₁ (symShrLeaves τ₁ v₁ hv₁)⌝ ∗
        let ρ' := (ρ.set (.sym σ₀) hv₀).set (.sym σ₁) hv₁
        let S_sym' := (S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁)
        OwnValLoanFrac γt L S ρ' FracMap.empty FracMap.empty
          (.pair (LLBCSharp.Val.mkSym σ₀ τ₀) (LLBCSharp.Val.mkSym σ₁ τ₁))
          (.pair v₀ v₁) (.pair hv₀ hv₁) S_sym' := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%shrOrig, %hp⟩
  rcases hp with ⟨_, hsym, hmatch, htok, _, rfl, rfl⟩
  cases hmatch with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
  obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ :=
    symShrTokMatch_append_iff.mp (by simpa [symShrLeaves] using htok)
  have hsplit : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
    splitShrListFor_append_right _ (SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀)
  iexists v₀, v₁, hv₀, hv₁, (shr₀ ++ shr₁), shr₀, shr₁
  isplit
  · ipureintro
    exact ⟨rfl, rfl, hsym, rfl, hsplit, rfl, rfl, hm₀, hm₁, htok₀, htok₁⟩
  iexists v₀, v₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
  isplit; · ipureintro; exact ⟨rfl, rfl, (FracMap.add_empty _).symm, (FracMap.add_empty _).symm⟩
  have hne_vk : VarKey.sym σ₀ ≠ VarKey.sym σ₁ := fun h => hne (VarKey.sym.inj h)
  have hlook₀ : ((ρ.set (.sym σ₀) hv₀).set (.sym σ₁) hv₁).lookup? (.sym σ₀) = some hv₀ := by
    simp [DataEnv.lookup?_set, hne_vk]
  have hlook₁ : ((ρ.set (.sym σ₀) hv₀).set (.sym σ₁) hv₁).lookup? (.sym σ₁) = some hv₁ := by
    simp [DataEnv.lookup?_set]
  have hsym₀ : ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁)) σ₀ = some (.owned v₀ shr₀) := by
    simp [SymCtx.put, hne]
  have hsym₁ : ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁)) σ₁ = some (.owned v₁ shr₁) := by
    simp [SymCtx.put]
  isplitl []
  · cases hhb₀ : τ₀.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb₀, Bool.false_eq_true, ↓reduceIte]
    · iapply OwnValLoanFrac.of_sym hlook₀ (hm₀.to_ownPlainValTy hhb₀)
    · iapply OwnValLoanFrac.of_symB hlook₀ hsym₀ hm₀ htok₀
  · cases hhb₁ : τ₁.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb₁, Bool.false_eq_true, ↓reduceIte]
    · iapply OwnValLoanFrac.of_sym hlook₁ (hm₁.to_ownPlainValTy hhb₁)
    · iapply OwnValLoanFrac.of_symB hlook₁ hsym₁ hm₁ htok₁

theorem ProjResShrCore.expandSymPair {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar}
    {shr shr₀ shr₁ : ShrList} {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val}
    (hsplit : splitShrFor τ₀ v₀ shr = some (shr₀, shr₁)) :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.pair τ₀ τ₁) (.pair v₀ v₁) ⊣⊢
      ProjResShrCore allowAdt γt R shr₀ τ₀ v₀ ∗ ProjResShrCore allowAdt γt R shr₁ τ₁ v₁ := by
  rw [ProjResShrCore_pair, hsplit]
  exact .rfl

theorem ProjResShr.expandSymPair {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {shr shr₀ shr₁ : ShrList} {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val}
    (hsplit : splitShrFor τ₀ v₀ shr = some (shr₀, shr₁)) :
    ProjResShr (GF := GF) γt R shr (.pair τ₀ τ₁) (.pair v₀ v₁) ⊣⊢
      ProjResShr γt R shr₀ τ₀ v₀ ∗ ProjResShr γt R shr₁ τ₁ v₁ :=
  ProjResShrCore.expandSymPair hsplit

theorem ProjResMut.expandSymPair_none_none {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {gb : DataVal}
    (h₀ : giveBackDataTy? R τ₀ = none) (h₁ : giveBackDataTy? R τ₁ = none) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair v₀ v₁) gb ⊣⊢
      ⌜gb = .lit .unit⌝ ∗
        ProjResMut γt R τ₀ v₀ (.lit .unit) ∗
        ProjResMut γt R τ₁ v₁ (.lit .unit) := by
  have hunit : ∀ τ v, giveBackDataTy? R τ = none →
      ProjResMut (GF := GF) γt R τ v (.lit .unit) ⊣⊢ emp := by
    intro τ v hn
    have hp : ProjResMut (GF := GF) γt R τ v (.lit .unit) = iprop(⌜DataVal.lit .unit = .lit .unit⌝) := by
      cases τ with
      | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => rfl
      | refMut ρ τ_in =>
        simp only [giveBackDataTy?] at hn
        split at hn
        · contradiction
        · rename_i hf
          dsimp only [ProjResMut]
          simp only [hf, Bool.false_eq_true, ↓reduceIte, hn]
      | pair τa τb =>
        simp only [giveBackDataTy?, combinePairBackTy] at hn
        cases ha : giveBackDataTy? R τa <;> cases hb : giveBackDataTy? R τb <;> rw [ha, hb] at hn <;> try contradiction
        dsimp only [ProjResMut]
        rw [ha, hb]
      | sum τa τb =>
        dsimp only [ProjResMut]
        rw [show giveBackDataTy? R (.sum τa τb) = none from hn]
      | adt s =>
        cases s with | mk name args szm1 m f rs bms =>
        change combinePairBackTy
          ((rs.zip bms).foldl (fun acc (ρ, bm) =>
            match bm with
            | some m' => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m')) else acc
            | none => acc) none)
          (giveBackDataTyList? R args) = none at hn
        cases hreg : ((rs.zip bms).foldl (fun acc (ρ, bm) =>
          match bm with
          | some m' => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m')) else acc
          | none => acc) none) <;>
          cases hargs : giveBackDataTyList? R args <;>
          rw [hreg, hargs] at hn
        · have hempty : (adtMutBackIdxs R (.mk name args szm1 m f rs bms)).isEmpty = Bool.true := by
            cases heq_f : adtMutBackIdxs R (.mk name args szm1 m f rs bms) with
            | nil => rfl
            | cons idx rest =>
              exfalso
              have hmem_f : idx ∈ adtMutBackIdxs R (.mk name args szm1 m f rs bms) := by
                rw [heq_f]; exact List.Mem.head _
              dsimp only [adtMutBackIdxs] at hmem_f
              rw [List.mem_filter, List.mem_range] at hmem_f
              obtain ⟨hlt, hc⟩ := hmem_f
              dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels] at hlt hc
              cases hbm : bms[idx]? with
              | none => simp [hbm] at hc
              | some obm =>
                cases obm with
                | none => simp [hbm] at hc
                | some mv_ty =>
                  have hr : R.contains rs[idx] = Bool.true := by
                    simpa [List.getElem?_eq_getElem hlt, hbm] using hc
                  have hzip : (rs[idx], some mv_ty) ∈ rs.zip bms := by
                    have hmem_zip : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (i : Nat) (x : α) (y : β),
                        l₁[i]? = some x → l₂[i]? = some y → (x, y) ∈ l₁.zip l₂ := by
                      intro α β l₁ l₂ i x y h₁ h₂
                      induction l₁ generalizing l₂ i with
                      | nil => simp at h₁
                      | cons hd₁ tl₁ ih =>
                        cases l₂ with
                        | nil => simp at h₂
                        | cons hd₂ tl₂ =>
                          cases i with
                          | zero => simp at h₁ h₂; subst h₁ h₂; exact .head _
                          | succ i' => exact .tail _ (ih tl₂ i' h₁ h₂)
                    exact hmem_zip rs bms idx (rs[idx]) (some mv_ty) (List.getElem?_eq_getElem hlt) hbm
                  have hfold : ∀ (l : List (RegionVar × Option LLBC.ModelTy)) (acc : Option DataTy),
                      (∃ r bm, (r, some bm) ∈ l ∧ R.contains r = Bool.true) →
                      (l.foldl (fun acc (ρ, bm) =>
                        match bm with
                        | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
                        | none => acc) acc).isSome = Bool.true := by
                    intro l acc hex
                    induction l generalizing acc with
                    | nil => rcases hex with ⟨_, _, hm, _⟩; cases hm
                    | cons hd tl ih =>
                      rcases hex with ⟨r, bm, hm, hr'⟩
                      simp only [List.foldl_cons]
                      rcases List.mem_cons.mp hm with rfl | htl
                      · simp only [hr', ↓reduceIte]
                        have hsome : (combinePairBackTy acc (some (modelTyToBackDataTy name bm))).isSome = Bool.true := by
                          cases acc <;> rfl
                        have hmono : ∀ (l' : List (RegionVar × Option LLBC.ModelTy)) (a' : Option DataTy),
                            a'.isSome = Bool.true →
                            (l'.foldl (fun acc (ρ, bm) =>
                              match bm with
                              | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
                              | none => acc) a').isSome = Bool.true := by
                          intro l' a' ha'
                          induction l' generalizing a' with
                          | nil => exact ha'
                          | cons x xs ihx =>
                            simp only [List.foldl_cons]; apply ihx
                            cases x.2 with
                            | none => exact ha'
                            | some m' =>
                              cases hcond : R.contains x.1 with
                              | false => exact ha'
                              | true => cases a' <;> simp_all [combinePairBackTy]
                        exact hmono tl _ hsome
                      · exact ih _ ⟨r, bm, htl, hr'⟩
                  have hsome := hfold (rs.zip bms) none ⟨rs[idx], mv_ty, hzip, hr⟩
                  rw [hreg] at hsome; simp at hsome
          dsimp only [ProjResMut, LLBC.AdtSpec.typeArgs]
          simp only [hempty, hargs, Option.isNone_none, Bool.and_self, ↓reduceIte]
        · cases hn
        · cases hn
        · cases hn
    rw [hp]
    constructor
    · iintro _; ipureintro; trivial
    · iintro _; ipureintro; rfl
  dsimp only [ProjResMut]
  rw [h₀, h₁]
  have hu₀ := hunit τ₀ v₀ h₀
  have hu₁ := hunit τ₁ v₁ h₁
  constructor
  · iintro H
    isplitl [H]; · iexact H
    isplitl []
    · iapply hu₀.mpr; ipureintro; trivial
    · iapply hu₁.mpr; ipureintro; trivial
  · iintro ⟨H, _, _⟩; iexact H

theorem ProjResMut.expandSymPair_some_none {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {gb : DataVal} {d₀ : DataTy}
    (h₀ : giveBackDataTy? R τ₀ = some d₀) (h₁ : giveBackDataTy? R τ₁ = none) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair v₀ v₁) gb =
      ProjResMut γt R τ₀ v₀ gb := by
  dsimp only [ProjResMut]; rw [h₀, h₁]

theorem ProjResMut.expandSymPair_none_some {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {gb : DataVal} {d₁ : DataTy}
    (h₀ : giveBackDataTy? R τ₀ = none) (h₁ : giveBackDataTy? R τ₁ = some d₁) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair v₀ v₁) gb =
      ProjResMut γt R τ₁ v₁ gb := by
  dsimp only [ProjResMut]; rw [h₀, h₁]

theorem ProjResMut.expandSymPair_some_some {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {gb₀ gb₁ : DataVal} {d₀ d₁ : DataTy}
    (h₀ : giveBackDataTy? R τ₀ = some d₀) (h₁ : giveBackDataTy? R τ₁ = some d₁) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair gb₀ gb₁) =
      iprop(ProjResMut γt R τ₀ v₀ gb₀ ∗ ProjResMut γt R τ₁ v₁ gb₁) := by
  dsimp only [ProjResMut]; rw [h₀, h₁]

/-- Expand a symbolic left-sum node `.symB σ (.sum τ₀ τ₁)` inside `OwnValLoanFrac` into
    `.left (Val.mkSym σ₀ τ₀) τ₁`. -/
theorem OwnValLoanFrac.expandSymSum_left {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ σ₀ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv₀ : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.sum τ₀ τ₁))
        (.left v₀ τ₁_llbc) (.inl hv₀) S_sym ⊢
      ∃ shrOrig,
        ⌜S_sym σ = some (.owned (.left v₀ τ₁_llbc) shrOrig) ∧
          τ₁_llbc.sizeof = τ₁.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty ∧
          SymTyMatchesOwn τ₀ v₀ hv₀ ∧
          SymShrTokMatch shrOrig (symShrLeaves τ₀ v₀ hv₀)⌝ ∗
        OwnValLoanFrac γt L S (ρ.set (.sym σ₀) hv₀) FracMap.empty FracMap.empty
          (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) (.left v₀ τ₁_llbc) (.inl hv₀)
          (S_sym.put σ₀ (.owned v₀ shrOrig)) := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%shrOrig, %hp⟩
  rcases hp with ⟨_, hsym, hmatch, htok, _, rfl, rfl⟩
  cases hmatch with | left hm₀ hsz₁ =>
  iexists shrOrig
  have htok' : SymShrTokMatch shrOrig (symShrLeaves τ₀ v₀ hv₀) := by
    simpa [symShrLeaves] using htok
  isplit; · ipureintro; exact ⟨hsym, hsz₁, rfl, rfl, hm₀, htok'⟩
  iexists v₀, τ₁_llbc, hv₀
  isplit; · ipureintro; exact ⟨rfl, hsz₁, rfl⟩
  have hlook₀ : (ρ.set (.sym σ₀) hv₀).lookup? (.sym σ₀) = some hv₀ := by simp [DataEnv.lookup?_set]
  cases hhb : τ₀.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb, Bool.false_eq_true, ↓reduceIte]
  · iapply OwnValLoanFrac.of_sym hlook₀ (hm₀.to_ownPlainValTy hhb)
  · iapply OwnValLoanFrac.of_symB hlook₀ (SymCtx.put_self _ _ _) hm₀ htok'

/-- Expand a symbolic right-sum node `.symB σ (.sum τ₀ τ₁)` inside `OwnValLoanFrac` into
    `.right (Val.mkSym σ₁ τ₁) τ₀`. -/
theorem OwnValLoanFrac.expandSymSum_right {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv₁ : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.sum τ₀ τ₁))
        (.right v₁ τ₀_llbc) (.inr hv₁) S_sym ⊢
      ∃ shrOrig,
        ⌜S_sym σ = some (.owned (.right v₁ τ₀_llbc) shrOrig) ∧
          τ₀_llbc.sizeof = τ₀.sizeof ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty ∧
          SymTyMatchesOwn τ₁ v₁ hv₁ ∧
          SymShrTokMatch shrOrig (symShrLeaves τ₁ v₁ hv₁)⌝ ∗
        OwnValLoanFrac γt L S (ρ.set (.sym σ₁) hv₁) FracMap.empty FracMap.empty
          (.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) (.right v₁ τ₀_llbc) (.inr hv₁)
          (S_sym.put σ₁ (.owned v₁ shrOrig)) := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%shrOrig, %hp⟩
  rcases hp with ⟨_, hsym, hmatch, htok, _, rfl, rfl⟩
  cases hmatch with | right hm₁ hsz₀ =>
  iexists shrOrig
  have htok' : SymShrTokMatch shrOrig (symShrLeaves τ₁ v₁ hv₁) := by
    simpa [symShrLeaves] using htok
  isplit; · ipureintro; exact ⟨hsym, hsz₀, rfl, rfl, hm₁, htok'⟩
  iexists v₁, τ₀_llbc, hv₁
  isplit; · ipureintro; exact ⟨rfl, hsz₀, rfl⟩
  have hlook₁ : (ρ.set (.sym σ₁) hv₁).lookup? (.sym σ₁) = some hv₁ := by simp [DataEnv.lookup?_set]
  cases hhb : τ₁.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb, Bool.false_eq_true, ↓reduceIte]
  · iapply OwnValLoanFrac.of_sym hlook₁ (hm₁.to_ownPlainValTy hhb)
  · iapply OwnValLoanFrac.of_symB hlook₁ (SymCtx.put_self _ _ _) hm₁ htok'

theorem ProjResShrCore.expandSymSum_left {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {shr : ShrList} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.sum τ₀ τ₁) (.left v₀ τ₁_llbc) =
      ProjResShrCore allowAdt γt R shr τ₀ v₀ :=
  ProjResShrCore_sum_left allowAdt γt R shr τ₀ τ₁ v₀ τ₁_llbc

theorem ProjResShrCore.expandSymSum_right {allowAdt : Bool} {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {shr : ShrList} {τ₀ τ₁ : LLBCSharp.Ty}
    {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} :
    ProjResShrCore (GF := GF) allowAdt γt R shr (.sum τ₀ τ₁) (.right v₁ τ₀_llbc) =
      ProjResShrCore allowAdt γt R shr τ₁ v₁ :=
  ProjResShrCore_sum_right allowAdt γt R shr τ₀ τ₁ v₁ τ₀_llbc

theorem ProjResShr.expandSymSum_left {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {shr : ShrList} {τ₀ τ₁ : LLBCSharp.Ty} {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} :
    ProjResShr (GF := GF) γt R shr (.sum τ₀ τ₁) (.left v₀ τ₁_llbc) =
      ProjResShr γt R shr τ₀ v₀ :=
  ProjResShr_sum_left γt R shr τ₀ τ₁ v₀ τ₁_llbc

theorem ProjResShr.expandSymSum_right {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {shr : ShrList} {τ₀ τ₁ : LLBCSharp.Ty} {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} :
    ProjResShr (GF := GF) γt R shr (.sum τ₀ τ₁) (.right v₁ τ₀_llbc) =
      ProjResShr γt R shr τ₁ v₁ :=
  ProjResShr_sum_right γt R shr τ₀ τ₁ v₁ τ₀_llbc

theorem ProjResMut.expandSymSum_left_some {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ₀ τ₁ : LLBCSharp.Ty} {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {gb₀ : DataVal} {d : DataTy}
    (hsome : giveBackDataTy? R (.sum τ₀ τ₁) = some d) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.left v₀ τ₁_llbc) (.inl gb₀) =
      ProjResMut γt R τ₀ v₀ gb₀ := by
  dsimp only [ProjResMut]; rw [hsome]

theorem ProjResMut.expandSymSum_right_some {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {τ₀ τ₁ : LLBCSharp.Ty} {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {gb₁ : DataVal} {d : DataTy}
    (hsome : giveBackDataTy? R (.sum τ₀ τ₁) = some d) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.right v₁ τ₀_llbc) (.inr gb₁) =
      ProjResMut γt R τ₁ v₁ gb₁ := by
  dsimp only [ProjResMut]; rw [hsome]

/-- Expand a symbolic mutable reference node `.symB σ (.refMut r τ₀)` (`τ₀.hasBorrows = false`)
    inside `OwnValLoanFrac` into `.borrowMut ℓ (.sym σ₀ τ₀)` under `L'` (`L' ℓ = ℓ_pl`) and `ρ'`. -/
theorem OwnValLoanFrac.expandSymRefMut {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : LLBCSharp.Ty}
    {ℓ : LLBCSharp.Loan} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hnoBor : τ₀.hasBorrows = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.refMut r τ₀)) v_llbc hv S_sym ⊢
      ∃ ℓ_pl v_in shrOrig,
        ⌜v_llbc = .borrowMut ℓ_pl v_in ∧
          S_sym σ = some (.owned (.borrowMut ℓ_pl v_in) shrOrig) ∧
          OwnPlainValTy τ₀ v_in hv ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') S (ρ.set (.sym σ₀) hv)
          FracMap.empty FracMap.empty (.borrowMut ℓ (.sym σ₀ τ₀)) (.borrowMut ℓ_pl v_in) hv S_sym := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%shrOrig, %hp⟩
  rcases hp with ⟨_, hsym, hmatch, _, _, rfl, rfl⟩
  cases hmatch with | @refMut _ _ ℓ_pl v_in _ _ _ _ _ _ fplain =>
  have hplain := fplain hnoBor
  iexists ℓ_pl, v_in, shrOrig
  isplit; · ipureintro; exact ⟨rfl, hsym, hplain, rfl, rfl⟩
  iexists v_in
  isplit; · ipureintro; simp
  have hlook₀ : (ρ.set (.sym σ₀) hv).lookup? (.sym σ₀) = some hv := by simp [DataEnv.lookup?_set]
  ipureintro; exact ⟨hlook₀, hplain, hplain.sizeof_eq, rfl, rfl⟩

private theorem symShrLeaves_eq_nil_of_hasRef_false
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal} (h : τ.hasRef = Bool.false) :
    symShrLeaves τ v hv = [] := by
  induction τ generalizing v hv with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases v <;> cases hv <;> rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> try rfl
    simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> try rfl
    · exact ih₀ h.1
    · exact ih₁ h.2
  | ref _ _ => simp [LLBCSharp.Ty.hasRef] at h
  | refMut _ _ _ =>
    cases v <;> try rfl
    simp only [LLBCSharp.Ty.hasRef] at h
    simp [symShrLeaves, h]

/-- Expand a symbolic mutable reference node `.symB σ (.refMut r τ₀)` (`τ₀.hasBorrows = true`)
    inside `OwnValLoanFrac` into `.borrowMut ℓ (.symB σ₀ τ₀)` under `L'`, `ρ'`, and `S_sym'`. -/
theorem OwnValLoanFrac.expandSymRefMutNested {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : LLBCSharp.Ty}
    {ℓ : LLBCSharp.Loan} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hbor : τ₀.hasBorrows = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.refMut r τ₀)) v_llbc hv S_sym ⊢
      ∃ ℓ_pl v_in shrOrig,
        ⌜v_llbc = .borrowMut ℓ_pl v_in ∧
          S_sym σ = some (.owned (.borrowMut ℓ_pl v_in) shrOrig) ∧
          SymTyMatchesOwn τ₀ v_in hv ∧
          SymShrTokMatch shrOrig (symShrLeaves τ₀ v_in hv) ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') S (ρ.set (.sym σ₀) hv)
          FracMap.empty FracMap.empty (.borrowMut ℓ (.symB σ₀ τ₀)) (.borrowMut ℓ_pl v_in) hv
          (S_sym.put σ₀ (.owned v_in shrOrig)) := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%shrOrig, %hp⟩
  rcases hp with ⟨_, hsym, hmatch, htok, _, rfl, rfl⟩
  cases hmatch with | @refMut _ _ ℓ_pl v_in _ _ _ _ _ _ _ fbor =>
  have hmatch₀ := fbor hbor
  have htok' : SymShrTokMatch shrOrig (symShrLeaves τ₀ v_in hv) := by
    dsimp only [symShrLeaves] at htok
    cases hhs : τ₀.hasRef
    · simp only [hhs, Bool.false_eq_true, ↓reduceIte] at htok
      rwa [symShrLeaves_eq_nil_of_hasRef_false hhs]
    · simpa [hhs] using htok
  iexists ℓ_pl, v_in, shrOrig
  isplit; · ipureintro; exact ⟨rfl, hsym, hmatch₀, htok', rfl, rfl⟩
  iexists v_in
  isplit; · ipureintro; simp
  have hlook₀ : (ρ.set (.sym σ₀) hv).lookup? (.sym σ₀) = some hv := by simp [DataEnv.lookup?_set]
  iexists shrOrig; ipureintro; exact ⟨hlook₀, SymCtx.put_self _ _ _, hmatch₀, htok', hmatch₀.sizeof_eq, rfl, rfl⟩

/-- Extract detached `(L' ℓ ↦mut[γt] v_in_llbc) ∗ ⌜OwnPlainValTy τ₀ v_in_llbc gb⌝`
    from `ProjResMut` when expanding `.symB σ (.refMut r τ₀)` owned in `R` (`r ∈ R`, flat `τ₀`). -/
theorem ProjResMut.expandSymRefMut {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {r : RegionVar} {τ₀ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {gb : DataVal}
    (hmem : R.contains r = Bool.true)
    (hnoBor : τ₀.hasBorrows = Bool.false) :
    ProjResMut (GF := GF) γt R (.refMut r τ₀) (.borrowMut ℓ_pl v_in) gb ⊣⊢
      ∃ v_in_llbc : LLBC.Val,
        ⌜τ₀.hasBorrows = Bool.false ∧ OwnPlainValTy τ₀ v_in_llbc gb⌝ ∗
        (ℓ_pl ↦mut[γt] v_in_llbc) := by
  dsimp only [ProjResMut]
  simp only [hmem, hnoBor, Bool.false_eq_true, ↓reduceIte]
  exact .rfl

/-- Extract `(ℓ_pl ↦mut[γt] v_gb) ∗ symRawShrTokBag γt shr_gb ∗ ⌜SymTyMatchesOwn ...⌝`
    from `ProjResMut` when expanding `.symB σ (.refMut r τ₀)` owned in `R` (`r ∈ R`, nested `τ₀`). -/
theorem ProjResMut.expandSymRefMut_nested {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {r : RegionVar} {τ₀ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {gb : DataVal}
    (hmem : R.contains r = Bool.true)
    (hbor : τ₀.hasBorrows = Bool.true) :
    ProjResMut (GF := GF) γt R (.refMut r τ₀) (.borrowMut ℓ_pl v_in) gb ⊣⊢
      ∃ (v_gb : LLBC.Val) (shr_gb : ShrList),
        (ℓ_pl ↦mut[γt] v_gb) ∗
        symRawShrTokBag γt shr_gb ∗
        ⌜SymTyMatchesOwn τ₀ v_gb gb ∧
         SymShrTokMatch shr_gb (symShrLeaves τ₀ v_gb gb)⌝ := by
  dsimp only [ProjResMut]
  simp only [hmem, hbor, ↓reduceIte]
  exact .rfl

/-- Unfold `ProjResMut` on `.refMut r τ₀` when `r ∉ R` and `giveBackDataTy? R τ₀` is `some _`. -/
theorem ProjResMut.expandSymRefMut_skip {γt : LLBC.ThreadId} {R : List LLBCSharp.RegionVar}
    {r : RegionVar} {τ₀ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {gb : DataVal}
    (hnotMem : R.contains r = Bool.false)
    (hsome : (giveBackDataTy? R τ₀).isSome = Bool.true) :
    ProjResMut (GF := GF) γt R (.refMut r τ₀) (.borrowMut ℓ_pl v_in) gb =
      ProjResMut γt R τ₀ v_in gb := by
  dsimp only [ProjResMut]
  simp only [hnotMem, Bool.false_eq_true, ↓reduceIte]
  cases hgb : giveBackDataTy? R τ₀ with
  | none => rw [hgb] at hsome; cases hsome
  | some _ => rfl

/-- Expand a symbolic shared reference node `.symB σ (.ref r τ₀)` together with `ProjResShr`
    (when `r ∈ R`), splitting the positional `symRawShrTok γt ℓ_pl q u_pl` into two halves
    `q.half`: one half fills `OwnValLoanFrac ... (.borrowShr ℓ τ₀)` and the other becomes
    `optShrTok γt L' S' ℓ (some q.half.toShrFrac)` for `f_pool ℓ`, returning the remaining
    nested `shr_rest` and `ProjResShrCore Bool.false γt R shr_rest τ₀ u_pl` when `τ₀.hasRef = true`. -/
theorem OwnValLoanFrac.expandSymRef {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ : SymId} {r : RegionVar} {τ₀ : LLBCSharp.Ty}
    {R : List RegionVar} {ℓ : LLBCSharp.Loan} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} {shrOrig : ShrList}
    (hmem : R.contains r = Bool.true)
    (hS_sym : S_sym σ = some (.owned v_llbc shrOrig)) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ (.ref r τ₀)) v_llbc hv S_sym ∗
      ProjResShr γt R shrOrig (.ref r τ₀) v_llbc ⊢
      ∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (shr_rest : ShrList),
        ⌜v_llbc = .borrowShr ℓ_pl ∧ shrOrig = (ℓ_pl, q, u_pl) :: shr_rest ∧
          SymTyMatchesShr τ₀ u_pl hv ∧ u_pl.sizeof = τ₀.sizeof ∧
          (τ₀.hasRef = Bool.true → SymShrTokMatch shr_rest (symShrLeaves τ₀ u_pl hv)) ∧
          (τ₀.hasRef = Bool.false → shr_rest = []) ∧
          f_bor = FracMap.empty ∧ f_loan = FracMap.empty⌝ ∗
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
        let S' := S.put ℓ (some (u_pl, hv))
        iprop(optShrTok γt L' S' ℓ (some q.half.toShrFrac) ∗
          OwnValLoanFrac γt L' S' ρ (FracMap.single ℓ q.half.toShrFrac) FracMap.empty
            (.borrowShr ℓ τ₀) (.borrowShr ℓ_pl) hv S_sym ∗
          (if τ₀.hasRef then ProjResShrCore Bool.false γt R shr_rest τ₀ u_pl else iprop(emp))) := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨⟨%shr', %hp⟩, Hproj⟩
  rcases hp with ⟨_, hsym', hmatch, htok, _, rfl, rfl⟩
  rw [hS_sym] at hsym'; cases hsym'
  cases hmatch with | @ref _ _ ℓ_pl _ ht =>
  cases shrOrig with
  | nil => simp [symShrLeaves] at htok
  | cons p rest =>
    rcases p with ⟨ℓ_p, q_p, u_p⟩
    simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
    rcases htok with ⟨rfl, hshr_u, hsz_u, htail⟩
    have hrest_props :
        (τ₀.hasRef = Bool.true → SymShrTokMatch rest (symShrLeaves τ₀ u_p hv)) ∧
        (τ₀.hasRef = Bool.false → rest = []) := by
      constructor
      · intro hhs
        simp only [hhs, ↓reduceIte] at htail
        cases hsp : splitShrFor τ₀ u_p rest with
        | none => rw [hsp] at htail; cases htail
        | some pair =>
          rcases pair with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail
          dsimp only at htail
          rw [SymShrTokMatch.nil_iff] at htail
          rcases htail with ⟨hsub, rfl⟩
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          rw [List.append_nil] at happ
          exact happ ▸ hsub
      · intro hhs
        simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
        exact htail
    irevert Hproj
    rw [ProjResShr_ref]
    cases hhs : τ₀.hasRef
    · have hnil := hrest_props.2 hhs
      subst hnil
      simp only [Bool.false_eq_true, ↓reduceIte, hmem]
      iintro Hproj
      icases Hproj with ⟨%_, Hraw⟩
      dsimp only [symRawShrTok]
      icases Hraw with ⟨%a_pl, Htok_s, #Haddr⟩
      icases (shrLoanTokFrac_half (GF := GF)).mp $$ Htok_s with ⟨H₁, H₂⟩
      have hhalf : q_p.toShrFrac.half = q_p.half.toShrFrac := Subtype.ext rfl
      ihave H₁' : shrLoanTokFrac (GF := GF) γt ℓ_p q_p.half.toShrFrac u_p $$ [H₁]
      · rw [← hhalf]; iexact H₁
      ihave H₂' : shrLoanTokFrac (GF := GF) γt ℓ_p q_p.half.toShrFrac u_p $$ [H₂]
      · rw [← hhalf]; iexact H₂
      iexists ℓ_p, q_p, u_p, []
      isplit; · ipureintro; exact ⟨rfl, rfl, hshr_u, hsz_u, fun h => absurd h (by simp), fun _ => rfl, trivial, trivial⟩
      have hL_self : (if (ℓ == ℓ) = Bool.true then ℓ_p else L ℓ) = ℓ_p := by simp
      have hS_self : (S.put ℓ (some (u_p, hv))) ℓ = some (u_p, hv) := ShrCtx.put_self _ _ _
      isplitl [H₁']
      · dsimp only [optShrTok]
        iexists a_pl, u_p, hv
        rw [hL_self]; iframe H₁' Haddr; ipureintro; exact hS_self
      · isplitl [H₂']
        · iexists q_p.half, a_pl, u_p, hv
          rw [hL_self]; iframe H₂' Haddr; ipureintro; simp
        · iempintro
    · simp only [↓reduceIte, hmem]
      iintro Hproj
      icases Hproj with ⟨⟨%_, Hraw⟩, Hrest⟩
      dsimp only [symRawShrTok]
      icases Hraw with ⟨%a_pl, Htok_s, #Haddr⟩
      icases (shrLoanTokFrac_half (GF := GF)).mp $$ Htok_s with ⟨H₁, H₂⟩
      have hhalf : q_p.toShrFrac.half = q_p.half.toShrFrac := Subtype.ext rfl
      ihave H₁' : shrLoanTokFrac (GF := GF) γt ℓ_p q_p.half.toShrFrac u_p $$ [H₁]
      · rw [← hhalf]; iexact H₁
      ihave H₂' : shrLoanTokFrac (GF := GF) γt ℓ_p q_p.half.toShrFrac u_p $$ [H₂]
      · rw [← hhalf]; iexact H₂
      iexists ℓ_p, q_p, u_p, rest
      isplit; · ipureintro; exact ⟨rfl, rfl, hshr_u, hsz_u, fun _ => hrest_props.1 hhs, fun h => absurd h (by simp), trivial, trivial⟩
      have hL_self : (if (ℓ == ℓ) = Bool.true then ℓ_p else L ℓ) = ℓ_p := by simp
      have hS_self : (S.put ℓ (some (u_p, hv))) ℓ = some (u_p, hv) := ShrCtx.put_self _ _ _
      isplitl [H₁']
      · dsimp only [optShrTok]
        iexists a_pl, u_p, hv
        rw [hL_self]; iframe H₁' Haddr; ipureintro; exact hS_self
      · isplitl [H₂']
        · iexists q_p.half, a_pl, u_p, hv
          rw [hL_self]; iframe H₂' Haddr; ipureintro; simp
        · iexact Hrest

end OwnValLemmas

end LeanDev.LLBCSharp.IrisWP



