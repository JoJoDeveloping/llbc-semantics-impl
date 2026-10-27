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
theorem compileToHLPLProg_findFun? (prog : Prog) (f : FunName) :
    (compileToHLPLProg prog).findFun? f = (prog.findFun? f).map compileToHLPLFunDecl := by
  induction prog with
  | nil => rfl
  | cons d ds ih =>
    simp only [compileToHLPLProg, Prog.findFun?, List.map_cons, List.find?_cons]
    have hname : (compileToHLPLFunDecl d).name = d.name := rfl
    rw [hname]
    cases d.name == f
    · exact ih
    · rfl

/-! ## Syntactic Refinement Lemmas (`compileToHLPL* ≤ id`) -/

theorem RvalRel.compileToHLPLRval (rv : Rval) : RvalRel (LLBC.compileToHLPLRval rv) rv := by
  cases rv with
  | op _ | unop _ _ | binop _ _ _ | rawPtr _ => exact .refl _
  | mutBorrow p => exact .mutBorrowToRawPtr p
  | sharedBorrow p => exact .sharedBorrowToRawPtr p
  | reservedBorrow p => exact .reservedBorrowToRawPtr p

theorem StmtRel.compileToHLPLStmt (s : Stmt) : StmtRel (LLBC.compileToHLPLStmt s) s := by
  induction s with
  | skip => exact .skip
  | seq _ _ ih₀ ih₁ => exact .seq ih₀ ih₁
  | assign _ rv => exact .assign (RvalRel.compileToHLPLRval rv)
  | ite _ _ _ ih₀ ih₁ => exact .ite ih₀ ih₁
  | matchSum _ _ _ ih₀ ih₁ => exact .matchSum ih₀ ih₁
  | output p => exact .output p
  | ret => exact .ret
  | panic => exact .panic
  | loop _ ih => exact .loop ih
  | brk i => exact .brk i
  | cont i => exact .cont i
  | call dest fnName args => exact .call dest fnName args

end LeanDev.LLBC
