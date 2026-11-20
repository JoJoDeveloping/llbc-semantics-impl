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

/-- Whether `h₁` is a prefix of `h₂` (i.e. `h₂` is inside or equal to `h₁`). -/
def IsPrefixOf (h₁ : Hole) : Hole → Prop
  | .id i => h₁ = .id i
  | .step h₂ δ => h₁ = .step h₂ δ ∨ IsPrefixOf h₁ h₂

/-- Two holes are disjoint if neither is a prefix of the other. -/
def Disjoint (h₁ h₂ : Hole) : Prop :=
  ¬ h₁.IsPrefixOf h₂ ∧ ¬ h₂.IsPrefixOf h₁

end Hole

end LeanDev.LLBC
