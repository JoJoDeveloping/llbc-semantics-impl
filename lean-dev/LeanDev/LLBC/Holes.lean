/-
  Value Steps, Holes, and Access Capabilities for LLBC, HLPL, and HLPL+
  (Figure 2 of `pdf/rules.pdf` and Figures 13, 22 of arXiv:2404.02680).
-/
import LeanDev.LLBC.Syntax

namespace LeanDev.LLBC

/-- Value steps (`δ ::= fst | snd | left | right | borrow^m | loan^s | loc`). -/
inductive ValStep where
  | fst
  | snd
  | left
  | right
  | borrowMut
  | loanShr
  | loc
  deriving DecidableEq, Repr, Inhabited

namespace ValStep

/-- Whether this step goes inside a borrowed value (`borrow^m` or `loan^s`). -/
def isBorrowed : ValStep → Bool
  | .borrowMut | .loanShr => Bool.true
  | .fst | .snd | .left | .right | .loc => Bool.false

/-- Whether this step goes inside a shared value (`loan^s`). -/
def isShared : ValStep → Bool
  | .loanShr => Bool.true
  | .fst | .snd | .left | .right | .borrowMut | .loc => Bool.false

end ValStep

/-- Holes (`h ::= id | h.δ`). -/
inductive Hole where
  | id (id : Ident)
  | step (h : Hole) (δ : ValStep)
  deriving DecidableEq, Repr, Inhabited

namespace Hole

/-- Base identifier of a hole. -/
def base : Hole → Ident
  | .id i => i
  | .step h _ => h.base

/-- Whether a hole is inside a borrowed value (`borrow^m` or `loan^s`). -/
def insideBorrowedValue : Hole → Bool
  | .id _ => Bool.false
  | .step h δ => δ.isBorrowed || h.insideBorrowedValue

/-- Whether a hole is inside a shared value (`loan^s`). -/
def insideSharedValue : Hole → Bool
  | .id _ => Bool.false
  | .step h δ => δ.isShared || h.insideSharedValue

/-- Whether `h₁` is a prefix of `h₂` (i.e. `h₂` is inside or equal to `h₁`). -/
def IsPrefixOf (h₁ : Hole) : Hole → Prop
  | .id i => h₁ = .id i
  | .step h₂ δ => h₁ = .step h₂ δ ∨ IsPrefixOf h₁ h₂

/-- Two holes are disjoint if neither is a prefix of the other. -/
def Disjoint (h₁ h₂ : Hole) : Prop :=
  ¬ h₁.IsPrefixOf h₂ ∧ ¬ h₂.IsPrefixOf h₁

/-- Shift the root identifier of a hole by `δ`. -/
def shiftFrame (δ : Int) : Hole → Hole
  | .id i => .id (i.shiftFrame δ)
  | .step h s => .step (h.shiftFrame δ) s

@[simp] theorem shiftFrame_zero (h : Hole) : h.shiftFrame 0 = h := by
  induction h with
  | id i => simp [shiftFrame]
  | step h s ih => simp [shiftFrame, ih]

@[simp] theorem shiftFrame_shiftFrame (δ₁ δ₂ : Int) (h : Hole) :
    (h.shiftFrame δ₁).shiftFrame δ₂ = h.shiftFrame (δ₁ + δ₂) := by
  induction h with
  | id i => simp [shiftFrame, Ident.shiftFrame_shiftFrame]
  | step h s ih => simp [shiftFrame, ih]

@[simp] theorem shiftFrame_neg_cancel (δ : Int) (h : Hole) :
    (h.shiftFrame δ).shiftFrame (-δ) = h := by
  induction h with
  | id i => simp [shiftFrame]
  | step h s ih => simp [shiftFrame, ih]

@[simp] theorem shiftFrame_neg_cancel_left (δ : Int) (h : Hole) :
    (h.shiftFrame (-δ)).shiftFrame δ = h := by
  induction h with
  | id i => simp [shiftFrame]
  | step h s ih => simp [shiftFrame, ih]

@[simp] theorem shiftFrame_add_neg (δ : Int) (h : Hole) :
    h.shiftFrame (δ + -δ) = h := by
  induction h with
  | id i => simp [shiftFrame]
  | step h s ih => simp [shiftFrame, ih]

@[simp] theorem shiftFrame_neg_add (δ : Int) (h : Hole) :
    h.shiftFrame (-δ + δ) = h := by
  induction h with
  | id i => simp [shiftFrame]
  | step h s ih => simp [shiftFrame, ih]

@[simp] theorem insideBorrowedValue_shiftFrame (δ : Int) (h : Hole) :
    (h.shiftFrame δ).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id i => rfl
  | step h s ih => simp [shiftFrame, insideBorrowedValue, ih]

@[simp] theorem insideSharedValue_shiftFrame (δ : Int) (h : Hole) :
    (h.shiftFrame δ).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id i => rfl
  | step h s ih => simp [shiftFrame, insideSharedValue, ih]

end Hole

/-- Access capability (`k ∈ {imm, mut, mov}`). -/
inductive Cap where
  | imm
  | mut
  | mov
  deriving DecidableEq, Repr, Inhabited

end LeanDev.LLBC
