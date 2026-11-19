/-
  Evaluate-once reflection helpers for the example programs.

  Every example obtains its HLLC translation by running the executable borrow checker /
  translator (`translateProgRaw?`). Reducing that computation inside Lean is expensive (about a
  hundred times slower than running it as compiled code), so an example should do it exactly once:

  ```
  def prog_hllc_raw : HLLC.Prog :=
    eval_some% (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog))

  theorem prog_hllc_raw_eq :
      LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog) prog_hllc_raw = some prog_hllc_raw := by
    kernel_rfl
  ```

  * `eval_some%` runs the translator as compiled code and stores the *resulting syntax* as the body
    of the definition, so later uses of `prog_hllc_raw` (lookups by `wp_call`, `decide`/`rfl` side
    conditions, ...) work on a literal and never re-run the translator.
  * `kernel_rfl` is the single point where the translator is reduced: the kernel checks that the
    literal really is the translator's output. Nothing is assumed about the literal, and no axioms
    are involved.
  * All other facts about the program (borrow checking of every function, well-typedness,
    adequacy) are derived from `prog_hllc_raw_eq` by lemmas, without further evaluation.
-/
import Lean
import LeanDev.Examples.Utils.TranslateHLLC

namespace LeanDev.LLBCSharp

deriving instance Lean.ToExpr for LeanDev.LLBC.Lit
deriving instance Lean.ToExpr for LeanDev.LLBC.UnOp
deriving instance Lean.ToExpr for LeanDev.LLBC.BinOp
deriving instance Lean.ToExpr for LeanDev.HLLC.Ty
deriving instance Lean.ToExpr for LeanDev.HLLC.Expr, LeanDev.HLLC.Val
deriving instance Lean.ToExpr for LeanDev.HLLC.FunDecl

open Lean Meta in
private unsafe def evalOptExprUnsafe (e : Lean.Expr) : MetaM (Option Lean.Expr) :=
  evalExpr (Option Lean.Expr) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Lean.Expr)) e

/-- Run the closed term `e : Option Lean.Expr` as compiled code. -/
@[implemented_by evalOptExprUnsafe]
private opaque evalOptExpr (e : Lean.Expr) : Lean.Meta.MetaM (Option Lean.Expr)

open Lean Meta Elab Term in
/-- `eval_some% e` elaborates the closed term `e : Option α` (with `ToExpr α`), runs it as compiled
    code and, if the result is `some v`, elaborates to the literal `v`.

    The literal is only a candidate value: nothing is assumed about it. It is tied back to `e` by
    a separate, kernel-checked equation (see `kernel_rfl`). -/
elab "eval_some% " t:term : term <= expectedType => do
  let optTy ← mkAppM ``Option #[expectedType]
  let e ← elabTermEnsuringType t optTy
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar || e.hasFVar then
    throwError "eval_some%: the term must be closed{indentExpr e}"
  let quote ← mkAppOptM ``Lean.toExpr #[expectedType, none]
  match ← evalOptExpr (← mkAppM ``Option.map #[quote, e]) with
  | some v => return v
  | none => throwError "eval_some%: the term evaluated to `none`{indentExpr e}"

open Lean Elab Tactic Meta in
/-- `kernel_rfl` closes a closed goal `a = b` with `Eq.refl a`, where the definitional equality is
    checked by the kernel only (as an auxiliary lemma) and never by the elaborator. This is to `rfl`
    what `decide +kernel` is to `decide`. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    if tgt.hasExprMVar || tgt.hasFVar then
      throwError "kernel_rfl: the goal must be closed{indentExpr tgt}"
    let some (α, lhs, _) := tgt.eq? | throwError "kernel_rfl: the goal is not an equality{indentExpr tgt}"
    let u ← getLevel α
    let pf := mkApp2 (mkConst ``Eq.refl [u]) α lhs
    let name ← withOptions (Elab.async.set · false) do mkAuxLemma [] tgt pf
    goal.assign (mkConst name)

private theorem exists_mem_of_forall₂ {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ a ∈ l₁, ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- Program-level borrow checking from the single equation
    `translateProgRaw? prog prog_hllc_raw = some prog_hllc_raw`. -/
theorem borrowChecksProgHLLC_of_translateProgRaw? {prog : Prog} {prog_hllc_raw : HLLC.Prog} {fuel : Nat}
    (h : translateProgRaw? prog prog_hllc_raw fuel = some prog_hllc_raw) :
    ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc_raw, BorrowChecksHLLC prog prog_hllc_raw fd fd_hllc :=
  exists_mem_of_forall₂ (forall₂_borrowChecksHLLC_of_translateProgRaw? h)

end LeanDev.LLBCSharp
