import LeanDev.LLBCSharp.HLLC.Basic.Semantics
import LeanDev.LLBCSharp.CallFraming.ForwardSimulation
import LeanDev.LLBCSharp.HLLC.SimulationHLLCCont
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

/-- Convert LLBC# literal to LLBC literal. -/
def eraseLit : Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Erase a concrete LLBC value to an HLLC value (erasing reference/borrow wrappers). -/
def eraseVal : Val → HLLC.Val
  | .lit l => .lit (eraseLit l)
  | .left v _ => .inl (eraseVal v)
  | .right v _ => .inr (eraseVal v)
  | .pair v₀ v₁ => .pair (eraseVal v₀) (eraseVal v₁)
  | .borrowMut _ v => eraseVal v
  | .loanShr _ v => eraseVal v
  | _ => .lit .unit

-- /-- Value expressions are invariant under substitution. -/
-- theorem Expr.substMany_val (v : HLLC.Val) (bs : List (Var × HLLC.Val)) :
--     (HLLC.Expr.val v).substMany bs = HLLC.Expr.val v := sorry

-- /-- Panic expressions are invariant under substitution. -/
-- theorem Expr.substMany_panic (bs : List (Var × HLLC.Val)) :
--     (HLLC.Expr.panic).substMany bs = HLLC.Expr.panic := sorry

-- /-- Substitution on empty list is identity. -/
-- theorem Expr.substMany_nil (e : HLLC.Expr) : e.substMany [] = e := sorry

end LeanDev.LLBCSharp
