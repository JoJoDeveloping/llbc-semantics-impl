/-
  Compilation / Erasure from `LLBC` to `HLPL` (`LeanDev.LLBC`)
  (Section 3.3 and Appendix A of arXiv:2404.02680).
-/
import LeanDev.LLBC.Semantics

namespace LeanDev.LLBC

/-! ## Compilation / Erasure from `LLBC` to `HLPL` -/

/-- Translate an `LLBC` rvalue to an `HLPL` rvalue by erasing borrow creations
    (`&mut p`, `&p`, `&reserved p`) to raw pointer creation (`&raw p`). -/
def compileToHLPLRval : Rval → Rval
  | .op o => .op o
  | .unop uop o => .unop uop o
  | .binop bop o₀ o₁ => .binop bop o₀ o₁
  | .mutBorrow p => .rawPtr p
  | .sharedBorrow p => .rawPtr p
  | .reservedBorrow p => .rawPtr p
  | .rawPtr p => .rawPtr p

/-- Translate an `LLBC` statement to an `HLPL` statement by erasing borrows in all rvalues. -/
def compileToHLPLStmt : Stmt → Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (compileToHLPLStmt s₀) (compileToHLPLStmt s₁)
  | .assign p rv => .assign p (compileToHLPLRval rv)
  | .ite cond s₀ s₁ => .ite cond (compileToHLPLStmt s₀) (compileToHLPLStmt s₁)
  | .matchSum p s₀ s₁ => .matchSum p (compileToHLPLStmt s₀) (compileToHLPLStmt s₁)
  | .output p => .output p
  | .ret => .ret
  | .panic => .panic
  | .loop s => .loop (compileToHLPLStmt s)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args => .call dest fnName args

/-- Translate an `LLBC` function declaration to an `HLPL` function declaration. -/
def compileToHLPLFunDecl (d : FunDecl) : FunDecl :=
  { d with body := compileToHLPLStmt d.body }

/-- Translate an `LLBC` program to an `HLPL` program. -/
def compileToHLPLProg (prog : Prog) : Prog :=
  prog.map compileToHLPLFunDecl

@[simp]
theorem compileToHLPLRval_renameVars (ren : Var → Var) (rv : Rval) :
    compileToHLPLRval (rv.renameVars ren) = (compileToHLPLRval rv).renameVars ren := by
  cases rv <;> rfl

@[simp]
theorem compileToHLPLStmt_renameVars (ren : Var → Var) (s : Stmt) :
    compileToHLPLStmt (s.renameVars ren) = (compileToHLPLStmt s).renameVars ren := by
  induction s <;> simp_all [compileToHLPLStmt, Stmt.renameVars]

@[simp]
theorem compileToHLPLFunDecl_renameVars (ren : Var → Var) (d : FunDecl) :
    compileToHLPLFunDecl (d.renameVars ren) = (compileToHLPLFunDecl d).renameVars ren := by
  cases d; simp [compileToHLPLFunDecl, FunDecl.renameVars]

@[simp]
theorem compileToHLPLFunDecl_shiftVars (k : Nat) (d : FunDecl) :
    compileToHLPLFunDecl (d.shiftVars k) = (compileToHLPLFunDecl d).shiftVars k := by
  cases k <;> simp [FunDecl.shiftVars]

@[simp]
theorem compileToHLPLProg_findFun? (prog : Prog) (f : FunName) :
    (compileToHLPLProg prog).findFun? f = (prog.findFun? f).map compileToHLPLFunDecl := by
  simp [compileToHLPLProg, Prog.findFun?, List.find?_map, Function.comp_def, compileToHLPLFunDecl]

/-! ## Syntactic Refinement Lemmas (`compileToHLPL* ≤ id`) -/

theorem RvalRel.compileToHLPLRval (rv : Rval) : RvalRel (LLBC.compileToHLPLRval rv) rv := by
  cases rv <;> constructor

theorem StmtRel.compileToHLPLStmt (s : Stmt) : StmtRel (LLBC.compileToHLPLStmt s) s := by
  induction s <;> constructor <;> first | assumption | apply RvalRel.compileToHLPLRval

end LeanDev.LLBC
