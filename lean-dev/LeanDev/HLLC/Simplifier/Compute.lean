import LeanDev.HLLC.Simplifier
import LeanDev.HLLC.Iris.Tactics

/-!
# Kernel-Computable Simplifier (`simplifyF`, `simplifyProgF`, `ProgUnfold.ofSimplify`)

`HLLC.simplify` is defined by well-founded recursion, so neither the kernel nor `rfl` can evaluate
`(HLLC.simplifyProg prog).findFun? fn` on a concrete program. This file provides a fuel-based,
structurally recursive copy `simplifyF` of the simplifier, proves it sound (`simplify_eq_of_simplifyF`:
whenever it returns `some e'`, then `simplify e = e'`), and lifts this to programs
(`simplifyProg_eq_of_simplifyProgF`).

`HLLC.Iris.ProgUnfold.ofSimplify` packages the result as a `ProgUnfold` instance, which lets the
`wp_call` tactic unfold function bodies of simplified programs `prog_hllc = simplifyProg prog_hllc_raw`
by `rfl` on the computable copy.
-/

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName UnOp BinOp)

/-- Fuel-based, structurally recursive copy of `simplify` (bottom-up, re-entering on root redexes);
    `none` when the fuel runs out. -/
def simplifyF : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    let head (e : Expr) : Option Expr :=
      match simplifyHeadRecStep? e with
      | some e_red => simplifyF n e_red
      | none => some (simplifyHeadProj e)
    match e with
    | .unop op e₁ => do let r₁ ← simplifyF n e₁; head (.unop op r₁)
    | .binop op e₀ e₁ => do
        let r₀ ← simplifyF n e₀; let r₁ ← simplifyF n e₁; head (.binop op r₀ r₁)
    | .pair e₀ e₁ => do let r₀ ← simplifyF n e₀; let r₁ ← simplifyF n e₁; head (.pair r₀ r₁)
    | .fst e₁ => do let r₁ ← simplifyF n e₁; head (.fst r₁)
    | .snd e₁ => do let r₁ ← simplifyF n e₁; head (.snd r₁)
    | .inl e₁ => do let r₁ ← simplifyF n e₁; head (.inl r₁)
    | .inr e₁ => do let r₁ ← simplifyF n e₁; head (.inr r₁)
    | .matchSum es x₀ e₀ x₁ e₁ => do
        let rs ← simplifyF n es; let r₀ ← simplifyF n e₀; let r₁ ← simplifyF n e₁
        head (.matchSum rs x₀ r₀ x₁ r₁)
    | .ite ec et ee => do
        let rc ← simplifyF n ec; let rt ← simplifyF n et; let re ← simplifyF n ee
        head (.ite rc rt re)
    | .letIn x e₁ e₂ => do
        let r₁ ← simplifyF n e₁; let r₂ ← simplifyF n e₂; head (.letIn x r₁ r₂)
    | .lam x body => do let rb ← simplifyF n body; head (.lam x rb)
    | .app ef ea => do let rf ← simplifyF n ef; let ra ← simplifyF n ea; head (.app rf ra)
    | .call fn args => do let rs ← args.mapM (simplifyF n); head (.call fn rs)
    | .loop ei x eb => do let ri ← simplifyF n ei; let rb ← simplifyF n eb; head (.loop ri x rb)
    | .val v => head (.val v)
    | .var x => some (.var x)
    | .panic => some .panic

theorem simplifyHead_eq_of_head {n : Nat} {e e' : Expr}
    (ih : ∀ e e', simplifyF n e = some e' → simplify e = e')
    (h : (match simplifyHeadRecStep? e with
      | some e_red => simplifyF n e_red
      | none => some (simplifyHeadProj e)) = some e') :
    simplifyHead e = e' := by
  rw [simplifyHead_eq_step]
  split at h
  · rename_i e_red hstep; rw [hstep]; exact ih _ _ h
  · rename_i hstep; rw [hstep]; exact Option.some.inj h

theorem mapM_simplifyF_eq {n : Nat}
    (ih : ∀ e e', simplifyF n e = some e' → simplify e = e') :
    ∀ {args rs : List Expr}, args.mapM (simplifyF n) = some rs → args.map simplify = rs
  | [], rs, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | a :: xs, rs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    rw [List.map_cons, ih _ _ hr, mapM_simplifyF_eq ih hrs]

/-- **Soundness of the computable simplifier**: `simplifyF n e = some e'` implies `simplify e = e'`. -/
theorem simplify_eq_of_simplifyF : ∀ {n : Nat} {e e' : Expr}, simplifyF n e = some e' → simplify e = e'
  | 0, _, _, h => by simp [simplifyF] at h
  | n + 1, e, e', h => by
    have ih : ∀ e e', simplifyF n e = some e' → simplify e = e' := fun _ _ h =>
      simplify_eq_of_simplifyF h
    cases e <;> simp only [simplifyF, bind, Option.bind_eq_some_iff] at h
    all_goals first
      | (obtain ⟨r₀, h₀, r₁, h₁, r₂, h₂, h⟩ := h
         simp only [simplify_matchSum, simplify_ite, ih _ _ h₀, ih _ _ h₁, ih _ _ h₂]
         exact simplifyHead_eq_of_head ih h)
      | (obtain ⟨r₀, h₀, r₁, h₁, h⟩ := h
         simp only [simplify_binop, simplify_pair, simplify_letIn, simplify_app, simplify_loop,
           ih _ _ h₀, ih _ _ h₁]
         exact simplifyHead_eq_of_head ih h)
      | (obtain ⟨r₀, h₀, h⟩ := h
         first
         | (rw [simplify_call, mapM_simplifyF_eq ih h₀]; exact simplifyHead_eq_of_head ih h)
         | (simp only [simplify_unop, simplify_fst, simplify_snd, simplify_inl, simplify_inr,
              simplify_lam, ih _ _ h₀]
            exact simplifyHead_eq_of_head ih h))
      | (rw [simplify_val]; exact simplifyHead_eq_of_head ih h)
      | (simp only [Option.some.injEq] at h; subst h; simp)

/-- Fuel-based, structurally recursive copy of `simplifyFunDecl`. -/
def simplifyFunDeclF (n : Nat) (fd : FunDecl) : Option FunDecl :=
  (simplifyF n fd.body).map fun body => { fd with body }

/-- Fuel-based, structurally recursive copy of `simplifyProg`. -/
def simplifyProgF (n : Nat) (prog : Prog) : Option Prog :=
  prog.mapM (simplifyFunDeclF n)

theorem simplifyProg_eq_of_simplifyProgF {n : Nat} :
    ∀ {prog prog' : Prog}, simplifyProgF n prog = some prog' → simplifyProg prog = prog'
  | [], prog', h => by
    simp only [simplifyProgF, List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | fd :: fds, prog', h => by
    simp only [simplifyProgF, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨fd', hfd, fds', hfds, rfl⟩ := h
    simp only [simplifyFunDeclF, Option.map_eq_some_iff] at hfd
    obtain ⟨body, hbody, rfl⟩ := hfd
    have := simplifyProg_eq_of_simplifyProgF (n := n) (prog := fds) hfds
    simp only [simplifyProg, List.map_cons] at this ⊢
    rw [this, simplifyFunDecl, simplify_eq_of_simplifyF hbody]

/-- `ProgUnfold` instance for a simplified program `p = simplifyProg raw`, computed (by `rfl`)
    through the structurally recursive copy `simplifyProgF n raw` of the simplifier. -/
@[instance_reducible]
def Iris.ProgUnfold.ofSimplify (p raw : Prog) (hp : p = simplifyProg raw) (n : Nat)
    (h : (simplifyProgF n raw).isSome = true) : Iris.ProgUnfold p :=
  ⟨(simplifyProgF n raw).get h,
    hp.trans (simplifyProg_eq_of_simplifyProgF (Option.some_get h).symm)⟩

end LeanDev.HLLC
