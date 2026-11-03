import LeanDev.LLBC.Syntax
import LeanDev.PL.Compilation
import LeanDev.Examples.Utils.FormatLLBC
import LeanDev.Examples.Utils.FormatPL
import LeanDev.Examples.Utils.FormatHLLC

namespace LeanDev.LLBC

/-! ## Ergonomics Module (Matching `src/llbc/ergonomics.rs`) -/

abbrev Place.field (pl : Place) (f : Field) : Place := .proj pl f
abbrev Place.assign_to (pl : Place) (rv : Rval) : Stmt := .assign pl rv
abbrev Place.moved (pl : Place) : Operand := .move pl
abbrev Place.copied (pl : Place) : Operand := .copy pl

/-- A variable identifier paired with its static `Ty`, coercing both to `Var` (for `Ident.var`)
    and to `Place` (`Place.var x.name x.ty`). -/
structure TypedVar where
  name : Var
  ty : Ty := .int
  deriving DecidableEq, Repr, Inhabited

abbrev TypedVar.decl (x : TypedVar) : Var × Ty := (x.name, x.ty)

namespace Ergonomics

inductive BorrowMode where
  | shr
  | twoPhase
  | mut
  deriving DecidableEq, Repr, Inhabited

abbrev Shr : BorrowMode := .shr
abbrev TwoPhase : BorrowMode := .twoPhase
abbrev Mut : BorrowMode := .mut

abbrev Fst : Field := .fst
abbrev Snd : Field := .snd
abbrev Left : Field := .left
abbrev Right : Field := .right

instance : Coe TypedVar Var where
  coe := TypedVar.name

instance : Coe TypedVar Place where
  coe x := Place.var x.name x.ty

instance : Coe Var Place where
  coe x := Place.var x .int

instance : Coe Operand Rval where
  coe := Rval.op

end Ergonomics

abbrev Place.borrowed (pl : Place) : Ergonomics.BorrowMode → Rval
  | .shr => .sharedBorrow pl
  | .twoPhase => .reservedBorrow pl
  | .mut => .mutBorrow pl

abbrev Operand.add (o₁ o₂ : Operand) : Rval := .binop .add o₁ o₂
abbrev Operand.sub (o₁ o₂ : Operand) : Rval := .binop .sub o₁ o₂
abbrev Operand.mul (o₁ o₂ : Operand) : Rval := .binop .mul o₁ o₂
abbrev Operand.eq (o₁ o₂ : Operand) : Rval := .binop .eq o₁ o₂
abbrev Operand.le (o₁ o₂ : Operand) : Rval := .binop .le o₁ o₂

namespace TypedVar

abbrev toPlace (x : TypedVar) : Place := .var x.name x.ty
abbrev deref (x : TypedVar) : Place := .deref x.toPlace
abbrev field (x : TypedVar) (f : Field) : Place := .proj x.toPlace f
abbrev assign_to (x : TypedVar) (rv : Rval) : Stmt := .assign x.toPlace rv
abbrev moved (x : TypedVar) : Operand := .move x.toPlace
abbrev copied (x : TypedVar) : Operand := .copy x.toPlace
abbrev borrowed (x : TypedVar) (bm : Ergonomics.BorrowMode) : Rval := Place.borrowed x.toPlace bm

end TypedVar

end LeanDev.LLBC

namespace String
open LeanDev.LLBC

abbrev deref (x : Var) (τ : Ty := .int) : Place := .deref (.var x τ)
abbrev field (x : Var) (f : Field) (τ : Ty := .int) : Place := .proj (.var x τ) f
abbrev assign_to (x : Var) (rv : Rval) (τ : Ty := .int) : Stmt := .assign (.var x τ) rv
abbrev moved (x : Var) (τ : Ty := .int) : Operand := .move (.var x τ)
abbrev copied (x : Var) (τ : Ty := .int) : Operand := .copy (.var x τ)
abbrev borrowed (x : Var) (bm : Ergonomics.BorrowMode) (τ : Ty := .int) : Rval := Place.borrowed (.var x τ) bm

end String

namespace LeanDev.LLBC.Ergonomics

abbrev Var.of (s : String) (τ : Ty := .int) : TypedVar := ⟨s, τ⟩

abbrev seq (ss : List Stmt) : Stmt :=
  ss.foldl .seq .skip

abbrev skip : Stmt := .skip
abbrev ret : Stmt := .ret
abbrev panic : Stmt := .panic
abbrev break_n (i : Nat) : Stmt := .brk i
abbrev continue_n (i : Nat) : Stmt := .cont i
abbrev ifthen (cond : Operand) (then_ alt : Stmt) : Stmt := .ite cond then_ alt
abbrev matchon (cond : Place) (inl inr : Stmt) : Stmt := .matchSum cond inl inr
abbrev print (pl : Place) : Stmt := .output pl
abbrev looping (s : Stmt) : Stmt := .loop s
abbrev call (dest : Place) (fnName : FunName) (args : List Operand) : Stmt := .call dest fnName args
abbrev assert_ (cond : Operand) : Stmt := ifthen cond skip panic

abbrev b (v : Bool) : Operand := .lit (.bool v)
abbrev i (n : Int) : Operand := .int n
abbrev u : Operand := .unit
abbrev l (o : Operand) (τ₁ : Ty := .unit) : Operand := .left o τ₁
abbrev r (o : Operand) (τ₀ : Ty := .unit) : Operand := .right o τ₀
abbrev p (o₁ o₂ : Operand) : Operand := .pair o₁ o₂

abbrev minus (me : Operand) : Rval := .unop .neg me
abbrev not (me : Operand) : Rval := .unop .not me

abbrev Operand.add (o₁ o₂ : Operand) : Rval := .binop .add o₁ o₂
abbrev Operand.sub (o₁ o₂ : Operand) : Rval := .binop .sub o₁ o₂
abbrev Operand.mul (o₁ o₂ : Operand) : Rval := .binop .mul o₁ o₂
abbrev Operand.eq (o₁ o₂ : Operand) : Rval := .binop .eq o₁ o₂
abbrev Operand.le (o₁ o₂ : Operand) : Rval := .binop .le o₁ o₂

end LeanDev.LLBC.Ergonomics


namespace LeanDev.LLBC.Ergonomics

def printExample (name : String) (prog : Prog) (prog_hllc : HLLC.Prog) : IO Unit := do
  IO.println s!"=== {name} ==="
  IO.println s!"LLBC:\n{Prog.toStr prog}\n"
  IO.println s!"Translated HLLC:\n{HLLC.Prog.toStr prog_hllc}\n"
  IO.println s!"Compiled PL:\n{PL.Prog.toStr (PL.compileLLBCToPLProg prog)}\n"

end LeanDev.LLBC.Ergonomics
