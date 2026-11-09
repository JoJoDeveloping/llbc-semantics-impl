/-
  Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC` (`LeanDev/HLLC/Iris/WeakestPre.lean`).

  Defines a weakest precondition `wp prog e Φ : PROP` polymorphic over any separation logic
  `[BI PROP]`, with bubbling `panic` semantics (`RtVal := .val v | .panic`):
  - Non-recursive constructs (`val`, `lam`, `panic`, `var`, `unop`, `binop`, `pair`, `fst`, `snd`,
    `inl`, `inr`, `matchSum`, `ite`, `letIn`, plus argument evaluation) recurse directly on syntax
    (`synSize`) via `wpStep` / `wpStepArgs`.
  - Potentially recursive jumps (`app`, `call`, `loop` re-entry) tie the knot via Iris's
    greatest fixed point `bi_greatest_fixpoint` (using a Coyoneda continuation wrapper `callK`
    so `BIMonoPred` holds despite nested continuations, then collapsing `callK` via `wp_wand`).
-/
import LeanDev.HLLC.Iris.Syntax
import Iris.BI
import Iris.BI.Lib.Fixpoint
import Iris.ProofMode

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.ProofMode

/-! ## 1. Syntactic Recursion Layer (`wpStep` & `wpStepArgs`) -/

mutual
  /-- One-epoch syntactic weakest precondition for `HLLC.Expr`.
      Recursively reduces all non-jumping expression formers by substitution and `bindVal`,
      delegating beta-reduction (`app`), function bodies (`call`), and loop back-edges (`loop`)
      to the continuation `k : Cont PROP`. -/
  def wpStep {PROP : Type u} [BIBase PROP] (prog : Prog) (k : Cont PROP)
      (e : Expr) (Φ : Post PROP) : PROP :=
    match e with
    | .val v => Φ (.val v)
    | .lam x body => Φ (.val (.lam x body))
    | .panic => Φ .panic
    | .var _ => iprop(False)
    | .unop op e₀ =>
        wpStep prog k e₀ (bindVal Φ fun v =>
          match evalUnOp op v with
          | some v' => Φ (.val v')
          | none => iprop(False))
    | .binop op e₀ e₁ =>
        wpStep prog k e₀ (bindVal Φ fun v₀ =>
          wpStep prog k e₁ (bindVal Φ fun v₁ =>
            match evalBinOp op v₀ v₁ with
            | some v' => Φ (.val v')
            | none => iprop(False)))
    | .pair e₀ e₁ =>
        wpStep prog k e₀ (bindVal Φ fun v₀ =>
          wpStep prog k e₁ (bindVal Φ fun v₁ =>
            Φ (.val (.pair v₀ v₁))))
    | .fst e₀ =>
        wpStep prog k e₀ (bindVal Φ fun v =>
          match v with
          | .pair v₀ _ => Φ (.val v₀)
          | _ => iprop(False))
    | .snd e₀ =>
        wpStep prog k e₀ (bindVal Φ fun v =>
          match v with
          | .pair _ v₁ => Φ (.val v₁)
          | _ => iprop(False))
    | .inl e₀ =>
        wpStep prog k e₀ (bindVal Φ fun v => Φ (.val (.inl v)))
    | .inr e₀ =>
        wpStep prog k e₀ (bindVal Φ fun v => Φ (.val (.inr v)))
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        wpStep prog k e₀ (bindVal Φ fun v =>
          match v with
          | .inl v₀ => wpStep prog k (e_inl.subst x₀ v₀) Φ
          | .inr v₁ => wpStep prog k (e_inr.subst x₁ v₁) Φ
          | _ => iprop(False))
    | .ite ec et ee =>
        wpStep prog k ec (bindVal Φ fun v =>
          match v with
          | .lit (.bool Bool.true) => wpStep prog k et Φ
          | .lit (.bool Bool.false) => wpStep prog k ee Φ
          | _ => iprop(False))
    | .letIn x e₁ e₂ =>
        wpStep prog k e₁ (bindVal Φ fun v₁ =>
          wpStep prog k (e₂.subst x v₁) Φ)
    | .app ef ea =>
        wpStep prog k ef (bindVal Φ fun vf =>
          wpStep prog k ea (bindVal Φ fun va =>
            match vf with
            | .lam x body => k (body.subst x va) Φ
            | _ => iprop(False)))
    | .call fn args =>
        wpStepArgs prog k args Φ fun vs =>
          match prog.findFun? fn with
          | some fd =>
              if fd.params.length = vs.length then
                k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ
              else
                iprop(False)
          | none => iprop(False)
    | .loop e_init x_acc e_body =>
        wpStep prog k e_init (bindVal Φ fun v_init =>
          wpStep prog k (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => Φ (.val v_out)
            | .inl v_next => k (.loop (.val v_next) x_acc e_body) Φ
            | _ => iprop(False)))
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  /-- Left-to-right syntactic evaluation of call argument lists with panic bubbling. -/
  def wpStepArgs {PROP : Type u} [BIBase PROP] (prog : Prog) (k : Cont PROP)
      (es : List Expr) (Φ_panic : Post PROP) (K_vals : List Val → PROP) : PROP :=
    match es with
    | [] => K_vals []
    | e :: rest =>
        wpStep prog k e (bindVal Φ_panic fun v =>
          wpStepArgs prog k rest Φ_panic fun vs => K_vals (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-! ### Simp Unfolding Lemmas for `wpStep` and `wpStepArgs` -/

section WpStepEquations

variable {PROP : Type u} [BIBase PROP] (prog : Prog) (k : Cont PROP)

@[simp] theorem wpStep_val (v : Val) (Φ : Post PROP) :
    wpStep prog k (.val v) Φ = Φ (.val v) := by rw [wpStep]

@[simp] theorem wpStep_lam (x : Var) (body : Expr) (Φ : Post PROP) :
    wpStep prog k (.lam x body) Φ = Φ (.val (.lam x body)) := by rw [wpStep]

@[simp] theorem wpStep_panic (Φ : Post PROP) :
    wpStep prog k .panic Φ = Φ .panic := by rw [wpStep]

@[simp] theorem wpStep_var (x : Var) (Φ : Post PROP) :
    wpStep prog k (.var x) Φ = iprop(False) := by rw [wpStep]

@[simp] theorem wpStep_unop (op : UnOp) (e₀ : Expr) (Φ : Post PROP) :
    wpStep prog k (.unop op e₀) Φ =
      wpStep prog k e₀ (bindVal Φ fun v =>
        match evalUnOp op v with
        | some v' => Φ (.val v')
        | none => iprop(False)) := by rw [wpStep]

@[simp] theorem wpStep_binop (op : BinOp) (e₀ e₁ : Expr) (Φ : Post PROP) :
    wpStep prog k (.binop op e₀ e₁) Φ =
      wpStep prog k e₀ (bindVal Φ fun v₀ =>
        wpStep prog k e₁ (bindVal Φ fun v₁ =>
          match evalBinOp op v₀ v₁ with
          | some v' => Φ (.val v')
          | none => iprop(False))) := by rw [wpStep]

@[simp] theorem wpStep_pair (e₀ e₁ : Expr) (Φ : Post PROP) :
    wpStep prog k (.pair e₀ e₁) Φ =
      wpStep prog k e₀ (bindVal Φ fun v₀ =>
        wpStep prog k e₁ (bindVal Φ fun v₁ =>
          Φ (.val (.pair v₀ v₁)))) := by rw [wpStep]

@[simp] theorem wpStep_fst (e₀ : Expr) (Φ : Post PROP) :
    wpStep prog k (.fst e₀) Φ =
      wpStep prog k e₀ (bindVal Φ fun v =>
        match v with
        | .pair v₀ _ => Φ (.val v₀)
        | _ => iprop(False)) := by rw [wpStep]

@[simp] theorem wpStep_snd (e₀ : Expr) (Φ : Post PROP) :
    wpStep prog k (.snd e₀) Φ =
      wpStep prog k e₀ (bindVal Φ fun v =>
        match v with
        | .pair _ v₁ => Φ (.val v₁)
        | _ => iprop(False)) := by rw [wpStep]

@[simp] theorem wpStep_inl (e₀ : Expr) (Φ : Post PROP) :
    wpStep prog k (.inl e₀) Φ =
      wpStep prog k e₀ (bindVal Φ fun v => Φ (.val (.inl v))) := by rw [wpStep]

@[simp] theorem wpStep_inr (e₀ : Expr) (Φ : Post PROP) :
    wpStep prog k (.inr e₀) Φ =
      wpStep prog k e₀ (bindVal Φ fun v => Φ (.val (.inr v))) := by rw [wpStep]

@[simp] theorem wpStep_matchSum (e₀ : Expr) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post PROP) :
    wpStep prog k (.matchSum e₀ x₀ e_inl x₁ e_inr) Φ =
      wpStep prog k e₀ (bindVal Φ fun v =>
        match v with
        | .inl v₀ => wpStep prog k (e_inl.subst x₀ v₀) Φ
        | .inr v₁ => wpStep prog k (e_inr.subst x₁ v₁) Φ
        | _ => iprop(False)) := by rw [wpStep]

@[simp] theorem wpStep_ite (ec et ee : Expr) (Φ : Post PROP) :
    wpStep prog k (.ite ec et ee) Φ =
      wpStep prog k ec (bindVal Φ fun v =>
        match v with
        | .lit (.bool Bool.true) => wpStep prog k et Φ
        | .lit (.bool Bool.false) => wpStep prog k ee Φ
        | _ => iprop(False)) := by rw [wpStep]

@[simp] theorem wpStep_letIn (x : Var) (e₁ e₂ : Expr) (Φ : Post PROP) :
    wpStep prog k (.letIn x e₁ e₂) Φ =
      wpStep prog k e₁ (bindVal Φ fun v₁ =>
        wpStep prog k (e₂.subst x v₁) Φ) := by rw [wpStep]

@[simp] theorem wpStep_app (ef ea : Expr) (Φ : Post PROP) :
    wpStep prog k (.app ef ea) Φ =
      wpStep prog k ef (bindVal Φ fun vf =>
        wpStep prog k ea (bindVal Φ fun va =>
          match vf with
          | .lam x body => k (body.subst x va) Φ
          | _ => iprop(False))) := by rw [wpStep]

@[simp] theorem wpStep_call (fn : FunName) (args : List Expr) (Φ : Post PROP) :
    wpStep prog k (.call fn args) Φ =
      wpStepArgs prog k args Φ (fun vs =>
        match prog.findFun? fn with
        | some fd =>
            if fd.params.length = vs.length then
              k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ
            else
              iprop(False)
        | none => iprop(False)) := by rw [wpStep]

@[simp] theorem wpStep_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) (Φ : Post PROP) :
    wpStep prog k (.loop e_init x_acc e_body) Φ =
      wpStep prog k e_init (bindVal Φ fun v_init =>
        wpStep prog k (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
          match v_step with
          | .inr v_out => Φ (.val v_out)
          | .inl v_next => k (.loop (.val v_next) x_acc e_body) Φ
          | _ => iprop(False))) := by rw [wpStep]

@[simp] theorem wpStepArgs_nil (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    wpStepArgs prog k [] Φ_panic K_vals = K_vals [] := by rw [wpStepArgs]

@[simp] theorem wpStepArgs_cons (e : Expr) (rest : List Expr)
    (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    wpStepArgs prog k (e :: rest) Φ_panic K_vals =
      wpStep prog k e (bindVal Φ_panic fun v =>
        wpStepArgs prog k rest Φ_panic fun vs => K_vals (v :: vs)) := by rw [wpStepArgs]

@[simp] theorem wpStepArgs_valExprs (vs : List Val)
    (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    wpStepArgs prog k (EctxItem.valExprs vs) Φ_panic K_vals = K_vals vs := by
  induction vs generalizing K_vals with
  | nil => simp
  | cons v vs ih => simp [ih]

end WpStepEquations

/-! ## 2. Non-Expansiveness, Wand, and Monotonicity of `wpStep` -/

section WpStepProperties

variable {PROP : Type u} [BI PROP]

theorem bindVal_ne {n : Nat} {Φ₁ Φ₂ : Post PROP} {f₁ f₂ : Val → PROP}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hf : ∀ v, f₁ v ≡{n}≡ f₂ v) (r : RtVal) :
    bindVal Φ₁ f₁ r ≡{n}≡ bindVal Φ₂ f₂ r := by
  cases r with
  | panic => exact hΦ .panic
  | val v => exact hf v

mutual
  theorem wpStep_ne {prog : Prog} {n : Nat} {k₁ k₂ : Cont PROP}
      (hk : ∀ (e : Expr) {Φ₁ Φ₂ : Post PROP},
        (∀ r, Φ₁ r ≡{n}≡ Φ₂ r) → k₁ e Φ₁ ≡{n}≡ k₂ e Φ₂)
      (e : Expr) {Φ₁ Φ₂ : Post PROP}
      (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
      wpStep prog k₁ e Φ₁ ≡{n}≡ wpStep prog k₂ e Φ₂ := by
    match e with
    | .val v => simp only [wpStep_val]; exact hΦ (.val v)
    | .lam x body => simp only [wpStep_lam]; exact hΦ (.val (.lam x body))
    | .panic => simp only [wpStep_panic]; exact hΦ .panic
    | .var _ => simp only [wpStep_var]; exact .rfl
    | .unop op e₀ =>
        simp only [wpStep_unop]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases evalUnOp op v with
        | none => exact .rfl
        | some v' => exact hΦ (.val v')
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v₀ => ?_)
        refine wpStep_ne hk e₁ (bindVal_ne hΦ fun v₁ => ?_)
        cases evalBinOp op v₀ v₁ with
        | none => exact .rfl
        | some v' => exact hΦ (.val v')
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v₀ => ?_)
        exact wpStep_ne hk e₁ (bindVal_ne hΦ fun v₁ => hΦ (.val (.pair v₀ v₁)))
    | .fst e₀ =>
        simp only [wpStep_fst]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | pair v₀ _ => exact hΦ (.val v₀)
        | _ => exact .rfl
    | .snd e₀ =>
        simp only [wpStep_snd]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | pair _ v₁ => exact hΦ (.val v₁)
        | _ => exact .rfl
    | .inl e₀ =>
        simp only [wpStep_inl]
        exact wpStep_ne hk e₀ (bindVal_ne hΦ fun v => hΦ (.val (.inl v)))
    | .inr e₀ =>
        simp only [wpStep_inr]
        exact wpStep_ne hk e₀ (bindVal_ne hΦ fun v => hΦ (.val (.inr v)))
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | inl v₀ => exact wpStep_ne hk (e_inl.subst x₀ v₀) hΦ
        | inr v₁ => exact wpStep_ne hk (e_inr.subst x₁ v₁) hΦ
        | _ => exact .rfl
    | .ite ec et ee =>
        simp only [wpStep_ite]
        refine wpStep_ne hk ec (bindVal_ne hΦ fun v => ?_)
        cases v with
        | lit l =>
          cases l with
          | bool b =>
            cases b with
            | true => exact wpStep_ne hk et hΦ
            | false => exact wpStep_ne hk ee hΦ
          | _ => exact .rfl
        | _ => exact .rfl
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        exact wpStep_ne hk e₁ (bindVal_ne hΦ fun v₁ => wpStep_ne hk (e₂.subst x v₁) hΦ)
    | .app ef ea =>
        simp only [wpStep_app]
        refine wpStep_ne hk ef (bindVal_ne hΦ fun vf => ?_)
        refine wpStep_ne hk ea (bindVal_ne hΦ fun va => ?_)
        cases vf with
        | lam x body => exact hk (body.subst x va) hΦ
        | _ => exact .rfl
    | .call fn args =>
        simp only [wpStep_call]
        refine wpStepArgs_ne hk args hΦ fun vs => ?_
        cases prog.findFun? fn with
        | none => exact .rfl
        | some fd =>
          by_cases hlen : fd.params.length = vs.length <;> simp only [hlen, ↓reduceIte]
          · exact hk _ hΦ
          · exact .rfl
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        refine wpStep_ne hk e_init (bindVal_ne hΦ fun v_init => ?_)
        refine wpStep_ne hk (e_body.subst x_acc v_init) (bindVal_ne hΦ fun v_step => ?_)
        cases v_step with
        | inr v_out => exact hΦ (.val v_out)
        | inl v_next => exact hk (.loop (.val v_next) x_acc e_body) hΦ
        | _ => exact .rfl
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_ne {prog : Prog} {n : Nat} {k₁ k₂ : Cont PROP}
      (hk : ∀ (e : Expr) {Φ₁ Φ₂ : Post PROP},
        (∀ r, Φ₁ r ≡{n}≡ Φ₂ r) → k₁ e Φ₁ ≡{n}≡ k₂ e Φ₂)
      (es : List Expr) {Φ₁ Φ₂ : Post PROP} {K₁ K₂ : List Val → PROP}
      (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hK : ∀ vs, K₁ vs ≡{n}≡ K₂ vs) :
      wpStepArgs prog k₁ es Φ₁ K₁ ≡{n}≡ wpStepArgs prog k₂ es Φ₂ K₂ := by
    match es with
    | [] => simp only [wpStepArgs_nil]; exact hK []
    | e :: rest =>
        simp only [wpStepArgs_cons]
        refine wpStep_ne hk e (bindVal_ne hΦ fun v => ?_)
        exact wpStepArgs_ne hk rest hΦ fun vs => hK (v :: vs)
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- If `k` satisfies `wand`, then `wpStep prog k` satisfies `wand` (linearly in the wand). -/
  theorem wpStep_wand {prog : Prog} {k : Cont PROP}
      (hk : ∀ e (Φ₁ Φ₂ : Post PROP), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ₁ Φ₂ : Post PROP) :
      ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wpStep prog k e Φ₁ -∗ wpStep prog k e Φ₂ := by
    match e with
    | .val v =>
        simp only [wpStep_val]
        iintro Hw H; iapply Hw $$ H
    | .lam x body =>
        simp only [wpStep_lam]
        iintro Hw H; iapply Hw $$ H
    | .panic =>
        simp only [wpStep_panic]
        iintro Hw H; iapply Hw $$ H
    | .var _ =>
        simp only [wpStep_var]
        iintro _ %h; exact h.elim
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases evalUnOp op v with
          | none => iintro %h; exact h.elim
          | some v' => iapply Hw
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]
          iapply (wpStep_wand hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ =>
            dsimp only [bindVal]
            cases evalBinOp op v₀ v₁ with
            | none => iintro %h; exact h.elim
            | some v' => iapply Hw
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]
          iapply (wpStep_wand hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ => dsimp only [bindVal]; iapply Hw
    | .fst e₀ =>
        simp only [wpStep_fst]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair v₀ _ => iapply Hw
          | _ => iintro %h; exact h.elim
    | .snd e₀ =>
        simp only [wpStep_snd]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair _ v₁ => iapply Hw
          | _ => iintro %h; exact h.elim
    | .inl e₀ =>
        simp only [wpStep_inl]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; iapply Hw
    | .inr e₀ =>
        simp only [wpStep_inr]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; iapply Hw
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro Hw H
        iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => iapply (wpStep_wand hk (e_inl.subst x₀ v₀)) $$ Hw
          | inr v₁ => iapply (wpStep_wand hk (e_inr.subst x₁ v₁)) $$ Hw
          | _ => iintro %h; exact h.elim
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro Hw H
        iapply (wpStep_wand hk ec) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true => iapply (wpStep_wand hk et) $$ Hw
              | false => iapply (wpStep_wand hk ee) $$ Hw
            | _ => iintro %h; exact h.elim
          | _ => iintro %h; exact h.elim
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro Hw H
        iapply (wpStep_wand hk e₁) $$ [Hw] H
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₁ => dsimp only [bindVal]; iapply (wpStep_wand hk (e₂.subst x v₁)) $$ Hw
    | .app ef ea =>
        simp only [wpStep_app]
        iintro Hw H
        iapply (wpStep_wand hk ef) $$ [Hw] H
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iapply Hw
        | val vf =>
          dsimp only [bindVal]
          iapply (wpStep_wand hk ea) $$ [Hw]
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iapply Hw
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body => iapply (hk (body.subst x va) Φ₁ Φ₂) $$ Hw
            | _ => iintro %h; exact h.elim
    | .call fn args =>
        simp only [wpStep_call]
        iintro Hw H
        iapply (wpStepArgs_wand hk args) $$ [Hw] H
        iintro %o; cases o with
        | none => dsimp only []; iapply Hw
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => iintro %h; exact h.elim
          | some fd =>
            dsimp only []
            split
            · iapply (hk _ Φ₁ Φ₂) $$ Hw
            · iintro %h; exact h.elim
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro Hw H
        iapply (wpStep_wand hk e_init) $$ [Hw] H
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v_init =>
          dsimp only [bindVal]
          iapply (wpStep_wand hk (e_body.subst x_acc v_init)) $$ [Hw]
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => iapply Hw
            | inl v_next => iapply (hk (.loop (.val v_next) x_acc e_body) Φ₁ Φ₂) $$ Hw
            | _ => iintro %h; exact h.elim
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_wand {prog : Prog} {k : Cont PROP}
      (hk : ∀ e (Φ₁ Φ₂ : Post PROP), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ₁ Φ₂ : Post PROP) (K₁ K₂ : List Val → PROP) :
      ⊢ (∀ o : Option (List Val),
          match o with
          | none => Φ₁ .panic -∗ Φ₂ .panic
          | some vs => K₁ vs -∗ K₂ vs) -∗
        wpStepArgs prog k es Φ₁ K₁ -∗ wpStepArgs prog k es Φ₂ K₂ := by
    match es with
    | [] =>
        simp only [wpStepArgs_nil]
        iintro Hand H
        iapply Hand $$ %(some []) H
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro Hand H
        iapply (wpStep_wand hk e) $$ [Hand] H
        iintro %r; cases r with
        | panic =>
          dsimp only [bindVal]
          iapply Hand $$ %none
        | val v =>
          dsimp only [bindVal]
          iapply (wpStepArgs_wand hk rest) $$ [Hand]
          iintro %o; cases o with
          | none => dsimp only []; iapply Hand $$ %none
          | some vs => dsimp only []; iapply Hand $$ %(some (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- Monotonicity of `wpStep` in the continuation `k`, assuming `k₂` satisfies `wand`. -/
  theorem wpStep_mono_cont {prog : Prog} {k₁ k₂ : Cont PROP}
      (hk₂ : ∀ e (Φ₁ Φ₂ : Post PROP), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
      (e : Expr) (Φ : Post PROP) :
      ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗ wpStep prog k₁ e Φ -∗ wpStep prog k₂ e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_var]
        iintro _ $
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro #Hm H
        iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro #Hm H
        ihave H' : wpStep prog k₂ e₀ (bindVal Φ fun v₀ =>
            wpStep prog k₁ e₁ (bindVal Φ fun v₁ =>
              match evalBinOp op v₀ v₁ with
              | some v' => Φ (.val v')
              | none => iprop(False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₀ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ e₁) $$ Hm
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro #Hm H
        ihave H' : wpStep prog k₂ e₀ (bindVal Φ fun v₀ =>
            wpStep prog k₁ e₁ (bindVal Φ fun v₁ => Φ (.val (.pair v₀ v₁)))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₀ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ e₁) $$ Hm
    | .fst e₀ =>
        simp only [wpStep_fst]
        iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .snd e₀ =>
        simp only [wpStep_snd]
        iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .inl e₀ =>
        simp only [wpStep_inl]
        iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .inr e₀ =>
        simp only [wpStep_inr]
        iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro #Hm H
        ihave H' : wpStep prog k₂ e₀ (bindVal Φ fun v =>
            match v with
            | .inl v₀ => wpStep prog k₁ (e_inl.subst x₀ v₀) Φ
            | .inr v₁ => wpStep prog k₁ (e_inr.subst x₁ v₁) Φ
            | _ => iprop(False)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => iapply (wpStep_mono_cont hk₂ (e_inl.subst x₀ v₀)) $$ Hm
          | inr v₁ => iapply (wpStep_mono_cont hk₂ (e_inr.subst x₁ v₁)) $$ Hm
          | _ => iintro %h; exact h.elim
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro #Hm H
        ihave H' : wpStep prog k₂ ec (bindVal Φ fun v =>
            match v with
            | .lit (.bool Bool.true) => wpStep prog k₁ et Φ
            | .lit (.bool Bool.false) => wpStep prog k₁ ee Φ
            | _ => iprop(False)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ ec) $$ Hm H
        iapply (wpStep_wand hk₂ ec) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v =>
          dsimp only [bindVal]
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true => iapply (wpStep_mono_cont hk₂ et) $$ Hm
              | false => iapply (wpStep_mono_cont hk₂ ee) $$ Hm
            | _ => iintro %h; exact h.elim
          | _ => iintro %h; exact h.elim
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro #Hm H
        ihave H' : wpStep prog k₂ e₁ (bindVal Φ fun v₁ =>
            wpStep prog k₁ (e₂.subst x v₁) Φ) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₁) $$ Hm H
        iapply (wpStep_wand hk₂ e₁) $$ [] H'
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₁ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ (e₂.subst x v₁)) $$ Hm
    | .app ef ea =>
        simp only [wpStep_app]
        iintro #Hm H
        ihave H' : wpStep prog k₂ ef (bindVal Φ fun vf =>
            wpStep prog k₁ ea (bindVal Φ fun va =>
              match vf with
              | .lam x body => k₁ (body.subst x va) Φ
              | _ => iprop(False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ ef) $$ Hm H
        iapply (wpStep_wand hk₂ ef) $$ [] H'
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iintro $
        | val vf =>
          dsimp only [bindVal]
          ihave H'' : (wpStep prog k₁ ea (bindVal Φ fun va =>
              match vf with
              | .lam x body => k₁ (body.subst x va) Φ
              | _ => iprop(False)) -∗
            wpStep prog k₂ ea (bindVal Φ fun va =>
              match vf with
              | .lam x body => k₁ (body.subst x va) Φ
              | _ => iprop(False))) $$ []
          · iapply (wpStep_mono_cont hk₂ ea) $$ Hm
          iintro Hea
          ihave Hea₂ := H'' $$ Hea
          iapply (wpStep_wand hk₂ ea) $$ [] Hea₂
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iintro $
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body => iapply Hm
            | _ => iintro %h; exact h.elim
    | .call fn args =>
        simp only [wpStep_call]
        iintro #Hm H
        ihave H' : wpStepArgs prog k₂ args Φ (fun vs =>
            match prog.findFun? fn with
            | some fd =>
                if fd.params.length = vs.length then
                  k₁ (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ
                else
                  iprop(False)
            | none => iprop(False)) $$ [H]
        · iapply (wpStepArgs_mono_cont hk₂ args) $$ Hm H
        iapply (wpStepArgs_wand hk₂ args) $$ [] H'
        iintro %o; cases o with
        | none => dsimp only []; iintro $
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => iintro %h; exact h.elim
          | some fd =>
            dsimp only []
            split
            · iapply Hm
            · iintro %h; exact h.elim
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro #Hm H
        ihave H' : wpStep prog k₂ e_init (bindVal Φ fun v_init =>
            wpStep prog k₁ (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
              match v_step with
              | .inr v_out => Φ (.val v_out)
              | .inl v_next => k₁ (.loop (.val v_next) x_acc e_body) Φ
              | _ => iprop(False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e_init) $$ Hm H
        iapply (wpStep_wand hk₂ e_init) $$ [] H'
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iintro $
        | val v_init =>
          dsimp only [bindVal]
          iintro Hbody₁
          ihave Hbody₂ : wpStep prog k₂ (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
              match v_step with
              | .inr v_out => Φ (.val v_out)
              | .inl v_next => k₁ (.loop (.val v_next) x_acc e_body) Φ
              | _ => iprop(False)) $$ [Hbody₁]
          · iapply (wpStep_mono_cont hk₂ (e_body.subst x_acc v_init)) $$ Hm Hbody₁
          iapply (wpStep_wand hk₂ (e_body.subst x_acc v_init)) $$ [] Hbody₂
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iintro $
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => iintro $
            | inl v_next => iapply Hm
            | _ => iintro %h; exact h.elim
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_mono_cont {prog : Prog} {k₁ k₂ : Cont PROP}
      (hk₂ : ∀ e (Φ₁ Φ₂ : Post PROP), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
      (es : List Expr) (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
      ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗
        wpStepArgs prog k₁ es Φ_panic K_vals -∗ wpStepArgs prog k₂ es Φ_panic K_vals := by
    match es with
    | [] =>
        simp only [wpStepArgs_nil]
        iintro _ $
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro #Hm H
        ihave H' : wpStep prog k₂ e (bindVal Φ_panic fun v =>
            wpStepArgs prog k₁ rest Φ_panic fun vs => K_vals (v :: vs)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e) $$ Hm H
        iapply (wpStep_wand hk₂ e) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v => dsimp only [bindVal]; iapply (wpStepArgs_mono_cont hk₂ rest) $$ Hm
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

end WpStepProperties

/-! ## 3. Greatest Fixed Point Definition of `wp` -/

section FixpointDef

instance instOFEVal : OFE Val := OFE.ofDiscrete _
instance instOFEExpr : OFE Expr := OFE.ofDiscrete _
instance instOFERtVal : OFE RtVal := OFE.ofDiscrete _

/-- Argument pair `(e, Φ)` for the greatest-fixpoint functional. -/
abbrev WpArgs (PROP : Type u) := Expr × Post PROP

/-- Coyoneda continuation wrapper baking postcondition monotonicity (`wand`) into recursive
    calls so `wpPre` is a `BIMonoPred` despite nested continuations. -/
def callK {PROP : Type u} [BIBase PROP] (X : WpArgs PROP → PROP) : Cont PROP :=
  fun e Φ => iprop(∃ Ψ : Post PROP, X (e, Ψ) ∗ (∀ r, Ψ r -∗ Φ r))

section CallKLemmas

variable {PROP : Type u} [BI PROP]

theorem callK_ne₂ {n : Nat} {X₁ X₂ : WpArgs PROP → PROP}
    (hX : ∀ a, X₁ a ≡{n}≡ X₂ a)
    (e : Expr) {Φ₁ Φ₂ : Post PROP}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
    callK X₁ e Φ₁ ≡{n}≡ callK X₂ e Φ₂ := by
  refine exists_ne fun Ψ => ?_
  refine sep_ne.ne (hX (e, Ψ)) ?_
  exact forall_ne fun r => wand_ne.ne .rfl (hΦ r)

theorem callK_ne (X : WpArgs PROP → PROP) (e : Expr) {n : Nat} {Φ₁ Φ₂ : Post PROP}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
    callK X e Φ₁ ≡{n}≡ callK X e Φ₂ :=
  callK_ne₂ (fun _ => .rfl) e hΦ

theorem callK_wand (X : WpArgs PROP → PROP) (e : Expr) (Φ₁ Φ₂ : Post PROP) :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ callK X e Φ₁ -∗ callK X e Φ₂ := by
  dsimp only [callK]
  iintro Hw ⟨%Ψ, HX, HΨ⟩
  iexists Ψ
  iframe HX
  iintro %r Hr
  iapply Hw
  iapply HΨ $$ Hr

theorem callK_mono {X Y : WpArgs PROP → PROP} :
    ⊢ □ (∀ a, X a -∗ Y a) -∗ ∀ e Φ, callK X e Φ -∗ callK Y e Φ := by
  dsimp only [callK]
  iintro #HXY %e %Φ ⟨%Ψ, HX, HΨ⟩
  iexists Ψ
  isplitl [HX]
  · iapply HXY $$ HX
  · iexact HΨ

end CallKLemmas

/-- Pre-fixpoint functor for `HLLC`'s syntactic weakest precondition. -/
def wpPre {PROP : Type u} [BIBase PROP] (prog : Prog)
    (X : WpArgs PROP → PROP) : WpArgs PROP → PROP
  | (e, Φ) => wpStep prog (callK X) e Φ

instance instNonExpansiveWpPre {PROP : Type u} [BI PROP] (prog : Prog) :
    OFE.NonExpansive (wpPre (PROP := PROP) prog) where
  ne {_ _ _} hX := fun ⟨e, _⟩ =>
    wpStep_ne (fun e' {_ _} hΨ => callK_ne₂ hX e' hΨ) e (fun _ => .rfl)

instance instBIMonoPredWpPre {PROP : Type u} [BI PROP] (prog : Prog) :
    BIMonoPred (wpPre (PROP := PROP) prog) where
  mono_pred {X Y _ _} := by
    iintro #HXY %a HX
    rcases a with ⟨e, Φ⟩
    dsimp only [wpPre]
    iapply (wpStep_mono_cont (callK_wand Y) e Φ) $$ [] HX
    iapply callK_mono $$ HXY
  mono_pred_ne {X _} :=
    { ne := fun {_} ⟨e₁, _⟩ ⟨e₂, _⟩ ⟨he, hΦ⟩ => by
        obtain rfl : e₁ = e₂ := he
        exact wpStep_ne (fun e' {_ _} hΨ => callK_ne X e' hΨ) e₁ hΦ }

/-- **Syntactic Weakest Precondition (`wp`) for `HLLC`**, defined as the greatest fixed point
    of `wpPre prog` in any separation logic `[BI PROP]`. -/
def wp {PROP : Type u} [BI PROP] (prog : Prog) (e : Expr) (Φ : Post PROP) : PROP :=
  bi_greatest_fixpoint (wpPre prog) (e, Φ)

/-- `wp prog e` is non-expansive in its postcondition `Φ : Post PROP`. -/
instance instNonExpansiveWp {PROP : Type u} [BI PROP] (prog : Prog) (e : Expr) :
    OFE.NonExpansive (wp (PROP := PROP) prog e) where
  ne {_ _ _} hΦ :=
    (inferInstance : OFE.NonExpansive (bi_greatest_fixpoint (wpPre (PROP := PROP) prog))).ne ⟨rfl, hΦ⟩

/-- Left-to-right argument-list weakest precondition accompanying `wp`. -/
def wpArgs {PROP : Type u} [BI PROP] (prog : Prog)
    (es : List Expr) (Φ_panic : Post PROP) (K_vals : List Val → PROP) : PROP :=
  wpStepArgs prog (wp prog) es Φ_panic K_vals

theorem wpArgs_ne {PROP : Type u} [BI PROP] {prog : Prog} (es : List Expr)
    {n : Nat} {Φ₁ Φ₂ : Post PROP} {K₁ K₂ : List Val → PROP}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hK : ∀ vs, K₁ vs ≡{n}≡ K₂ vs) :
    wpArgs prog es Φ₁ K₁ ≡{n}≡ wpArgs prog es Φ₂ K₂ :=
  wpStepArgs_ne (fun e' {_ _} hΨ => (instNonExpansiveWp prog e').ne hΨ) es hΦ hK

/-- Notation `HLLC_WP[prog] e {{ Φ }}` and `HLLC_WP[prog] e {{ r, Q }}`. -/
scoped syntax "HLLC_WP[" term "] " term:max " {{ " ident ", " term " }}" : term
scoped syntax "HLLC_WP[" term "] " term:max " {{ " term " }}" : term

macro_rules
  | `(HLLC_WP[$prog] $e {{ $r:ident, $Q }}) => ``(wp $prog $e (fun $r => iprop($Q)))
  | `(HLLC_WP[$prog] $e {{ $Φ }}) => ``(wp $prog $e $Φ)

/-! ## 4. Core Structural Rules (`wp_wand`, `wp_frame`, `wp_eq_wpStep`) -/

section StructuralRules

variable {PROP : Type u} [BI PROP] {prog : Prog}

/-- Unfolding `wp` once to `wpStep prog (callK ...)`. -/
theorem wp_unfold_callK (e : Expr) (Φ : Post PROP) :
    wp prog e Φ = wpStep prog (callK (fun a => wp prog a.1 a.2)) e Φ :=
  greatest_fixpoint_unfold (F := wpPre prog) (x := (e, Φ))

/-- **`WP-wand`**: postcondition weakening via a separating magic wand. -/
theorem wp_wand {e : Expr} {Φ₁ Φ₂ : Post PROP} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp prog e Φ₁ -∗ wp prog e Φ₂ := by
  rw [wp_unfold_callK e Φ₁, wp_unfold_callK e Φ₂]
  exact wpStep_wand (callK_wand _) e Φ₁ Φ₂

/-- Swapped **`WP-wand`** (`wp` first, wand second), matching Iris's `wp_wand`. -/
theorem wp_wand' {e : Expr} {Φ₁ Φ₂ : Post PROP} :
    wp prog e Φ₁ ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp prog e Φ₂ := by
  iintro Hwp Hw
  iapply wp_wand $$ Hw Hwp

/-- Meta-level postcondition monotonicity of `wp`. -/
theorem wp_mono {e : Expr} {Φ₁ Φ₂ : Post PROP} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wp prog e Φ₁ ⊢ wp prog e Φ₂ := by
  iintro Hwp
  iapply wp_wand $$ [] Hwp
  iintro %r Hr
  exact h r

/-- **`WP-frame-l`**: framing a spatial resource `P` on the left. -/
theorem wp_frame_l {P : PROP} {e : Expr} {Φ : Post PROP} :
    P ∗ wp prog e Φ ⊢ wp prog e (fun r => iprop(P ∗ Φ r)) := by
  iintro ⟨HP, Hwp⟩
  iapply wp_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HP HΦ

/-- **`WP-frame-r`**: framing a spatial resource `P` on the right. -/
theorem wp_frame_r {P : PROP} {e : Expr} {Φ : Post PROP} :
    wp prog e Φ ∗ P ⊢ wp prog e (fun r => iprop(Φ r ∗ P)) := by
  iintro ⟨Hwp, HP⟩
  iapply wp_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HΦ HP

/-- ProofMode `Frame` instance so `iframe` frames directly into `wp prog e Φ`. -/
instance frameWp {p : Bool} {R : PROP} {e : Expr} {Φ Ψ : Post PROP}
    [H : ∀ r, FrameInstantiateExistDisabled p R (Φ r) (Ψ r)] :
    Frame p R (wp prog e Φ) (wp prog e Ψ) where
  frame :=
    wp_frame_l.trans (wp_mono fun r => (H r).frame_instantiatiate_exist_disabled.frame)

/-- Because `wp` satisfies `wp_wand`, the Coyoneda wrapper `callK` collapses to `wp` on the nose. -/
theorem callK_wp_eq :
    callK (PROP := PROP) (fun a => wp prog a.1 a.2) = wp prog := by
  funext e Φ
  apply BIBase.BiEntails.to_eq
  constructor
  · dsimp only [callK]
    iintro ⟨%Ψ, Hwp, Hw⟩
    iapply wp_wand $$ Hw Hwp
  · dsimp only [callK]
    iintro Hwp
    iexists Φ
    iframe Hwp
    iintro %_ $

/-- **Master Fixed-Point Equation**: `wp prog` is an exact fixed point of `wpStep prog`. -/
theorem wp_eq_wpStep (e : Expr) (Φ : Post PROP) :
    wp prog e Φ = wpStep prog (wp prog) e Φ := by
  rw [wp_unfold_callK, callK_wp_eq]

/-! ## 5. Exact Syntactic Unfolding Equations for Every `HLLC.Expr` Constructor -/

@[simp] theorem wp_val (v : Val) (Φ : Post PROP) :
    wp prog (.val v) Φ = Φ (.val v) := by
  rw [wp_eq_wpStep, wpStep_val]

@[simp] theorem wp_lam (x : Var) (body : Expr) (Φ : Post PROP) :
    wp prog (.lam x body) Φ = Φ (.val (.lam x body)) := by
  rw [wp_eq_wpStep, wpStep_lam]

@[simp] theorem wp_panic (Φ : Post PROP) :
    wp prog .panic Φ = Φ .panic := by
  rw [wp_eq_wpStep, wpStep_panic]

@[simp] theorem wp_var (x : Var) (Φ : Post PROP) :
    wp prog (.var x) Φ = iprop(False) := by
  rw [wp_eq_wpStep, wpStep_var]

theorem wp_unop (op : UnOp) (e₀ : Expr) (Φ : Post PROP) :
    wp prog (.unop op e₀) Φ =
      wp prog e₀ (bindVal Φ fun v =>
        match evalUnOp op v with
        | some v' => Φ (.val v')
        | none => iprop(False)) := by
  rw [wp_eq_wpStep, wpStep_unop, ← wp_eq_wpStep]

@[simp] theorem wp_unop_val {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v') (Φ : Post PROP) :
    wp prog (.unop op (.val v)) Φ = Φ (.val v') := by
  simp [wp_unop, hop]

theorem wp_binop (op : BinOp) (e₀ e₁ : Expr) (Φ : Post PROP) :
    wp prog (.binop op e₀ e₁) Φ =
      wp prog e₀ (bindVal Φ fun v₀ =>
        wp prog e₁ (bindVal Φ fun v₁ =>
          match evalBinOp op v₀ v₁ with
          | some v' => Φ (.val v')
          | none => iprop(False))) := by
  rw [wp_eq_wpStep, wpStep_binop, ← wp_eq_wpStep]
  congr 1; funext r₀; cases r₀ with
  | panic => rfl
  | val v₀ => simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_binop_val {op : BinOp} {v₀ v₁ v' : Val}
    (hop : evalBinOp op v₀ v₁ = some v') (Φ : Post PROP) :
    wp prog (.binop op (.val v₀) (.val v₁)) Φ = Φ (.val v') := by
  simp [wp_binop, hop]

theorem wp_pair (e₀ e₁ : Expr) (Φ : Post PROP) :
    wp prog (.pair e₀ e₁) Φ =
      wp prog e₀ (bindVal Φ fun v₀ =>
        wp prog e₁ (bindVal Φ fun v₁ =>
          Φ (.val (.pair v₀ v₁)))) := by
  rw [wp_eq_wpStep, wpStep_pair, ← wp_eq_wpStep]
  congr 1; funext r₀; cases r₀ with
  | panic => rfl
  | val v₀ => simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_pair_val (v₀ v₁ : Val) (Φ : Post PROP) :
    wp prog (.pair (.val v₀) (.val v₁)) Φ = Φ (.val (.pair v₀ v₁)) := by
  simp [wp_pair]

theorem wp_fst (e₀ : Expr) (Φ : Post PROP) :
    wp prog (.fst e₀) Φ =
      wp prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair v₀ _ => Φ (.val v₀)
        | _ => iprop(False)) := by
  rw [wp_eq_wpStep, wpStep_fst, ← wp_eq_wpStep]

@[simp] theorem wp_fst_val (v₀ v₁ : Val) (Φ : Post PROP) :
    wp prog (.fst (.val (.pair v₀ v₁))) Φ = Φ (.val v₀) := by
  simp [wp_fst]

theorem wp_snd (e₀ : Expr) (Φ : Post PROP) :
    wp prog (.snd e₀) Φ =
      wp prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair _ v₁ => Φ (.val v₁)
        | _ => iprop(False)) := by
  rw [wp_eq_wpStep, wpStep_snd, ← wp_eq_wpStep]

@[simp] theorem wp_snd_val (v₀ v₁ : Val) (Φ : Post PROP) :
    wp prog (.snd (.val (.pair v₀ v₁))) Φ = Φ (.val v₁) := by
  simp [wp_snd]

theorem wp_inl (e₀ : Expr) (Φ : Post PROP) :
    wp prog (.inl e₀) Φ =
      wp prog e₀ (bindVal Φ fun v => Φ (.val (.inl v))) := by
  rw [wp_eq_wpStep, wpStep_inl, ← wp_eq_wpStep]

@[simp] theorem wp_inl_val (v : Val) (Φ : Post PROP) :
    wp prog (.inl (.val v)) Φ = Φ (.val (.inl v)) := by
  simp [wp_inl]

theorem wp_inr (e₀ : Expr) (Φ : Post PROP) :
    wp prog (.inr e₀) Φ =
      wp prog e₀ (bindVal Φ fun v => Φ (.val (.inr v))) := by
  rw [wp_eq_wpStep, wpStep_inr, ← wp_eq_wpStep]

@[simp] theorem wp_inr_val (v : Val) (Φ : Post PROP) :
    wp prog (.inr (.val v)) Φ = Φ (.val (.inr v)) := by
  simp [wp_inr]

theorem wp_matchSum (e₀ : Expr) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post PROP) :
    wp prog (.matchSum e₀ x₀ e_inl x₁ e_inr) Φ =
      wp prog e₀ (bindVal Φ fun v =>
        match v with
        | .inl v₀ => wp prog (e_inl.subst x₀ v₀) Φ
        | .inr v₁ => wp prog (e_inr.subst x₁ v₁) Φ
        | _ => iprop(False)) := by
  rw [wp_eq_wpStep, wpStep_matchSum, ← wp_eq_wpStep]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v =>
    cases v <;> simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_matchSum_inl (v₀ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post PROP) :
    wp prog (.matchSum (.val (.inl v₀)) x₀ e_inl x₁ e_inr) Φ =
      wp prog (e_inl.subst x₀ v₀) Φ := by
  simp [wp_matchSum]

@[simp] theorem wp_matchSum_inr (v₁ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post PROP) :
    wp prog (.matchSum (.val (.inr v₁)) x₀ e_inl x₁ e_inr) Φ =
      wp prog (e_inr.subst x₁ v₁) Φ := by
  simp [wp_matchSum]

theorem wp_ite (ec et ee : Expr) (Φ : Post PROP) :
    wp prog (.ite ec et ee) Φ =
      wp prog ec (bindVal Φ fun v =>
        match v with
        | .lit (.bool Bool.true) => wp prog et Φ
        | .lit (.bool Bool.false) => wp prog ee Φ
        | _ => iprop(False)) := by
  rw [wp_eq_wpStep, wpStep_ite, ← wp_eq_wpStep]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v =>
    cases v with
    | lit l =>
      cases l with
      | bool b => cases b <;> simp only [bindVal_val, ← wp_eq_wpStep]
      | _ => rfl
    | _ => rfl

@[simp] theorem wp_ite_true (et ee : Expr) (Φ : Post PROP) :
    wp prog (.ite (.bool Bool.true) et ee) Φ = wp prog et Φ := by
  simp [wp_ite]

@[simp] theorem wp_ite_false (et ee : Expr) (Φ : Post PROP) :
    wp prog (.ite (.bool Bool.false) et ee) Φ = wp prog ee Φ := by
  simp [wp_ite]

theorem wp_letIn (x : Var) (e₁ e₂ : Expr) (Φ : Post PROP) :
    wp prog (.letIn x e₁ e₂) Φ =
      wp prog e₁ (bindVal Φ fun v₁ =>
        wp prog (e₂.subst x v₁) Φ) := by
  rw [wp_eq_wpStep, wpStep_letIn, ← wp_eq_wpStep]
  congr 1; funext r₁; cases r₁ with
  | panic => rfl
  | val v₁ => simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_letIn_val (x : Var) (v₁ : Val) (e₂ : Expr) (Φ : Post PROP) :
    wp prog (.letIn x (.val v₁) e₂) Φ = wp prog (e₂.subst x v₁) Φ := by
  simp [wp_letIn]

theorem wp_seq (e₁ e₂ : Expr) (he₂ : e₂.hasVar "_" = Bool.false) (Φ : Post PROP) :
    wp prog (.seq e₁ e₂) Φ =
      wp prog e₁ (bindVal Φ fun _ => wp prog e₂ Φ) := by
  have hsub : ∀ v : Val, e₂.subst "_" v = e₂ := fun v =>
    subst_of_hasVar_false "_" v e₂ he₂
  simp [Expr.seq, wp_letIn, hsub]

@[simp] theorem wp_assert_true (Φ : Post PROP) :
    wp prog (.assert_ (.bool Bool.true)) Φ = Φ .unit := by
  simp [Expr.assert_]

@[simp] theorem wp_assert_false (Φ : Post PROP) :
    wp prog (.assert_ (.bool Bool.false)) Φ = Φ .panic := by
  simp [Expr.assert_]

theorem wp_app (ef ea : Expr) (Φ : Post PROP) :
    wp prog (.app ef ea) Φ =
      wp prog ef (bindVal Φ fun vf =>
        wp prog ea (bindVal Φ fun va =>
          match vf with
          | .lam x body => wp prog (body.subst x va) Φ
          | _ => iprop(False))) := by
  rw [wp_eq_wpStep, wpStep_app, ← wp_eq_wpStep]
  congr 1; funext rf; cases rf with
  | panic => rfl
  | val vf => simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_app_val (x : Var) (body : Expr) (va : Val) (Φ : Post PROP) :
    wp prog (.app (.val (.lam x body)) (.val va)) Φ =
      wp prog (body.subst x va) Φ := by
  simp [wp_app]

@[simp] theorem wpArgs_nil (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    wpArgs prog [] Φ_panic K_vals = K_vals [] := by
  simp [wpArgs]

@[simp] theorem wpArgs_cons (e : Expr) (rest : List Expr)
    (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    wpArgs prog (e :: rest) Φ_panic K_vals =
      wp prog e (bindVal Φ_panic fun v =>
        wpArgs prog rest Φ_panic fun vs => K_vals (v :: vs)) := by
  simp [wpArgs, ← wp_eq_wpStep]

@[simp] theorem wpArgs_valExprs (vs : List Val)
    (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    wpArgs prog (EctxItem.valExprs vs) Φ_panic K_vals = K_vals vs := by
  simp [wpArgs]

theorem wpArgs_append (es₁ es₂ : List Expr)
    (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    wpArgs prog (es₁ ++ es₂) Φ_panic K_vals =
      wpArgs prog es₁ Φ_panic (fun vs₁ =>
        wpArgs prog es₂ Φ_panic (fun vs₂ => K_vals (vs₁ ++ vs₂))) := by
  induction es₁ generalizing K_vals with
  | nil => simp
  | cons e rest ih =>
    simp only [List.cons_append, wpArgs_cons]
    congr 1; funext r; cases r with
    | panic => rfl
    | val v => simp only [bindVal_val, ih]

theorem wp_call (fn : FunName) (args : List Expr) (Φ : Post PROP) :
    wp prog (.call fn args) Φ =
      wpArgs prog args Φ (fun vs =>
        match prog.findFun? fn with
        | some fd =>
            if fd.params.length = vs.length then
              wp prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ
            else
              iprop(False)
        | none => iprop(False)) := by
  rw [wp_eq_wpStep, wpStep_call]; rfl

theorem wp_call_vals {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Φ : Post PROP) :
    wp prog (.call fn (EctxItem.valExprs vs)) Φ =
      wp prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ := by
  simp [wp_call, hfind, hlen]

theorem wp_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) (Φ : Post PROP) :
    wp prog (.loop e_init x_acc e_body) Φ =
      wp prog e_init (bindVal Φ fun v_init =>
        wp prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
          match v_step with
          | .inr v_out => Φ (.val v_out)
          | .inl v_next => wp prog (.loop (.val v_next) x_acc e_body) Φ
          | _ => iprop(False))) := by
  rw [wp_eq_wpStep, wpStep_loop, ← wp_eq_wpStep]
  congr 1; funext r_init; cases r_init with
  | panic => rfl
  | val v_init => simp only [bindVal_val, ← wp_eq_wpStep]

theorem wp_loop_val (v_init : Val) (x_acc : Var) (e_body : Expr) (Φ : Post PROP) :
    wp prog (.loop (.val v_init) x_acc e_body) Φ =
      wp prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => Φ (.val v_out)
        | .inl v_next => wp prog (.loop (.val v_next) x_acc e_body) Φ
        | _ => iprop(False)) := by
  rw [wp_loop]
  simp only [wp_val, bindVal_val]

/-! ## 6. `WP-bind` and Panic Bubbling Across Evaluation Contexts -/

/-- **`WP-bind` for a single `EctxItem`** (holds as an exact equality `=`!). -/
theorem wp_bind_fillItem (Ki : EctxItem) (e : Expr) (Φ : Post PROP) :
    wp prog (Ki.fillItem e) Φ =
      wp prog e (bindVal Φ fun v => wp prog (Ki.fillItem (.val v)) Φ) := by
  cases Ki with
  | unop op =>
      simp [EctxItem.fillItem, wp_unop]
  | binopL op e₁ =>
      simp [EctxItem.fillItem, wp_binop]
  | binopR op v₀ =>
      simp [EctxItem.fillItem, wp_binop]
  | pairL e₁ =>
      simp [EctxItem.fillItem, wp_pair]
  | pairR v₀ =>
      simp [EctxItem.fillItem, wp_pair]
  | fst =>
      simp [EctxItem.fillItem, wp_fst]
  | snd =>
      simp [EctxItem.fillItem, wp_snd]
  | inl =>
      simp [EctxItem.fillItem, wp_inl]
  | inr =>
      simp [EctxItem.fillItem, wp_inr]
  | matchSum x₀ e₀ x₁ e₁ =>
      simp [EctxItem.fillItem, wp_matchSum]
  | ite et ee =>
      simp [EctxItem.fillItem, wp_ite]
  | letIn x e₂ =>
      simp [EctxItem.fillItem, wp_letIn]
  | appL ea =>
      simp [EctxItem.fillItem, wp_app]
  | appR vf =>
      simp [EctxItem.fillItem, wp_app]
  | callArg fn before after =>
      simp [EctxItem.fillItem, wp_call, wpArgs_append]
  | loopInit x_acc e_body =>
      dsimp only [EctxItem.fillItem]
      rw [wp_loop]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => dsimp only [bindVal]; rw [wp_loop_val]

/-- **`WP-bind` for arbitrary multi-frame evaluation contexts `K : Ectx`** (as equality `=`). -/
theorem wp_bind_eq (K : Ectx) (e : Expr) (Φ : Post PROP) :
    wp prog (K.fill e) Φ =
      wp prog e (bindVal Φ fun v => wp prog (K.fill (.val v)) Φ) := by
  induction K generalizing e with
  | nil => simp
  | cons Ki rest ih =>
    rw [Ectx.fill_cons, ih, wp_bind_fillItem]
    congr 1; funext r; cases r with
    | panic => rfl
    | val v => dsimp only [bindVal, Ectx.fill_cons]; exact (ih (Ki.fillItem (.val v))).symm

/-- **`WP-bind` bi-entailment** matching Iris's `BindAbstractWP.wp_bind`. -/
theorem wp_bind (K : Ectx) (e : Expr) (Φ : Post PROP) :
    wp prog e (bindVal Φ fun v => wp prog (K.fill (.val v)) Φ) ⊣⊢
      wp prog (K.fill e) Φ :=
  BI.equiv_iff.mp (wp_bind_eq K e Φ).symm

/-- Panic immediately bubbles out of any single evaluation context item `Ki`. -/
@[simp] theorem wp_fillItem_panic (Ki : EctxItem) (Φ : Post PROP) :
    wp prog (Ki.fillItem .panic) Φ = Φ .panic := by
  rw [wp_bind_fillItem, wp_panic, bindVal_panic]

/-- Panic immediately bubbles out of any evaluation context `K : Ectx`. -/
@[simp] theorem wp_fill_panic (K : Ectx) (Φ : Post PROP) :
    wp prog (K.fill .panic) Φ = Φ .panic := by
  rw [wp_bind_eq, wp_panic, bindVal_panic]

/-! ## 7. Coinduction Rules Without `▷` (Loops & Recursive Functions) -/

/-- **General Indexed Coinduction Principle (`wp_coind_indexed`)**:
    proves `Pre i -∗ wp prog (target i) (PostSpec i)` simultaneously for a family `i : ι`
    without needing `▷` (later) or `[NonExpansive]` side conditions on `Pre` / `PostSpec`.
    Inside the proof of each `target i`, `rec_k` provides both:
    1. All already-established `wp prog` specs (`□ (∀ e Φ, wp prog e Φ -∗ rec_k e Φ)`), and
    2. The coinductive spec for every `target j` (`□ (∀ j Φ, Pre j -∗ (∀ r, PostSpec j r -∗ Φ r) -∗ rec_k (target j) Φ)`). -/
theorem wp_coind_indexed {ι : Type _}
    (target : ι → Expr) (Pre : ι → PROP) (PostSpec : ι → Post PROP) :
    ⊢ □ (∀ (rec_k : Cont PROP)
          (_ : ∀ e (Φ₁ Φ₂ : Post PROP), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wp prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ j Φ, Pre j -∗ (∀ r, PostSpec j r -∗ Φ r) -∗ rec_k (target j) Φ) -∗
          ∀ i, Pre i -∗ wpStep prog rec_k (target i) (PostSpec i)) -∗
      ∀ i, Pre i -∗ wp prog (target i) (PostSpec i) := by
  let Ψ_inv : WpArgs PROP → PROP := fun (e, Ψ) =>
    iprop(∃ (i : ι) (_ : e = target i), Pre i ∗ (∀ r, PostSpec i r -∗ Ψ r))
  letI instNeΨ : NonExpansive Ψ_inv := by
    refine ⟨fun {n} ⟨e₁, Ψ₁⟩ ⟨e₂, Ψ₂⟩ ⟨he, hΨ⟩ => ?_⟩
    obtain rfl : e₁ = e₂ := he
    refine exists_ne fun i => exists_ne fun _ => sep_ne.ne .rfl ?_
    exact forall_ne fun r => wand_ne.ne .rfl (hΨ r)
  let pacoF : (WpArgs PROP → PROP) → (WpArgs PROP → PROP) :=
    fun X a => iprop(Ψ_inv a ∨ wpPre prog X a)
  letI instMonoPaco : BIMonoPred pacoF := by
    refine ⟨?_, ?_⟩
    · intro X Y _ _
      iintro #HXY %a ⟨HΨ | HX⟩
      · ileft; iexact HΨ
      · iright
        iapply (mono_pred (F := wpPre prog) (Φ := X)) $$ HXY HX
    · intro X _
      refine ⟨fun {n} a₁ a₂ ha => ?_⟩
      exact or_ne.ne (instNeΨ.ne ha) ((mono_pred_ne (F := wpPre prog) (Φ := X)).ne ha)
  let G : WpArgs PROP → PROP := bi_greatest_fixpoint pacoF
  iintro #Hstep %i₀ HPre₀
  ihave Hpaco : (∀ a, Ψ_inv a -∗ bi_greatest_fixpoint (wpPre prog) a) $$ []
  · iapply (greatest_fixpoint_paco (wpPre prog) Ψ_inv)
    iintro !> %a HΨ
    rcases a with ⟨e, Ψ⟩
    icases HΨ with ⟨%i, %he, HPre, Hpost⟩
    subst he
    ihave Hwp_to_G : □ (∀ e' Φ', wp prog e' Φ' -∗ callK G e' Φ') $$ []
    · dsimp only [wp, callK, G]
      iintro !> %e' %Φ' Hwp
      iexists Φ'
      isplitl [Hwp]
      · iapply (greatest_fixpoint_strong_mono (wpPre prog) pacoF) $$ [] %(e', Φ') Hwp
        iintro !> %_ %_ Hpre; iright; iexact Hpre
      · iintro %_ $
    icases Hwp_to_G with #Hwp_to_G
    ihave Hrec_G : □ (∀ j Φ', Pre j -∗ (∀ r, PostSpec j r -∗ Φ' r) -∗ callK G (target j) Φ') $$ []
    · iintro !> %j %Φ' HPre_j Hpost_j
      dsimp only [callK, G]
      iexists Φ'
      isplitl [HPre_j Hpost_j]
      · iapply (greatest_fixpoint_unfold_mpr pacoF)
        dsimp only [pacoF, Ψ_inv]
        ileft
        iexists j, rfl
        iframe HPre_j Hpost_j
      · iintro %_ $
    icases Hrec_G with #Hrec_G
    ihave Hbody : wpStep prog (callK G) (target i) (PostSpec i) $$ [HPre]
    · iapply Hstep $$ %(callK G) %(callK_wand G) [] [] %i HPre
      · iintro !>; iexact Hwp_to_G
      · iintro !>; iexact Hrec_G
    have hpre :
        wpPre prog (bi_greatest_fixpoint fun Ψ a => iprop(Ψ_inv a ∨ wpPre prog Ψ a)) (target i, Ψ) =
          wpStep prog (callK G) (target i) Ψ := rfl
    rw [hpre]
    iapply (wpStep_wand (callK_wand G) (target i)) $$ [Hpost] Hbody
    iexact Hpost
  dsimp only [wp]
  iapply Hpaco $$ %(target i₀, PostSpec i₀)
  dsimp only [Ψ_inv]
  iexists i₀, rfl
  iframe HPre₀
  iintro %_ $

/-- **Loop Invariant Rule (`wp_loop_inv`, no `▷` needed)**:
    if `Inv v` implies `wp prog (e_body.subst x_acc v)` re-establishes `Inv v_next` on `.inl v_next`
    and `Φ (.val v_out)` on `.inr v_out` (with `Φ .panic` on `.panic`), then `Inv v₀` entails
    `wp prog (.loop (.val v₀) x_acc e_body) Φ`. -/
theorem wp_loop_inv (Inv : Val → PROP) (x_acc : Var) (e_body : Expr) (Φ : Post PROP) :
    ⊢ □ (∀ v : Val, Inv v -∗
          wp prog (e_body.subst x_acc v) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => Φ (.val v_out)
            | .inl v_next => Inv v_next
            | _ => iprop(False))) -∗
      ∀ v₀ : Val, Inv v₀ -∗ wp prog (.loop (.val v₀) x_acc e_body) Φ := by
  iintro #Hbody %v₀ HInv₀
  ihave Hcoind : (∀ v : Val, Inv v -∗ wp prog (.loop (.val v) x_acc e_body) Φ) $$ []
  · iapply wp_coind_indexed (ι := Val)
      (target := fun v => .loop (.val v) x_acc e_body)
      (Pre := Inv)
      (PostSpec := fun _ => Φ)
    iintro !> %rec_k %hrec_wand #Hlift #Hrec %v HInv
    simp only [wpStep_loop, wpStep_val, bindVal_val]
    ihave Hb : wpStep prog (wp prog) (e_body.subst x_acc v) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => Φ (.val v_out)
        | .inl v_next => Inv v_next
        | _ => iprop(False)) $$ [HInv]
    · rw [← wp_eq_wpStep]
      iapply Hbody $$ %v HInv
    ihave Hb' : wpStep prog rec_k (e_body.subst x_acc v) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => Φ (.val v_out)
        | .inl v_next => Inv v_next
        | _ => iprop(False)) $$ [Hb]
    · iapply (wpStep_mono_cont hrec_wand (e_body.subst x_acc v)) $$ Hlift Hb
    iapply (wpStep_wand hrec_wand (e_body.subst x_acc v)) $$ [] Hb'
    iintro %r_step; cases r_step with
    | panic => dsimp only [bindVal]; iintro $
    | val v_step =>
      dsimp only [bindVal]
      cases v_step with
      | inr v_out => iintro $
      | inl v_next =>
        iintro HInv_next
        iapply Hrec $$ %v_next %Φ HInv_next
        iintro %_ $
      | _ => iintro %h; exact h.elim
  iapply Hcoind $$ %v₀ HInv₀

/-- **Recursive Function Coinduction Rule (`wp_call_coind`, no `▷` needed)**:
    proves `Pre vs -∗ wp prog (.call fn (valExprs vs)) (PostSpec vs)` for all `vs` of matching
    arity by verifying `fd.body.substMany ...` under a coinductive call assumption `rec_k`. -/
theorem wp_call_coind {fn : FunName} {fd : FunDecl}
    (hfind : prog.findFun? fn = some fd)
    (Pre : List Val → PROP) (PostSpec : List Val → Post PROP) :
    ⊢ □ (∀ (rec_k : Cont PROP)
          (_ : ∀ e (Φ₁ Φ₂ : Post PROP), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wp prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ (vs : List Val) (_ : fd.params.length = vs.length) (Φ : Post PROP),
              Pre vs -∗ (∀ r, PostSpec vs r -∗ Φ r) -∗
              rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ) -∗
          ∀ (vs : List Val) (_ : fd.params.length = vs.length),
            Pre vs -∗
            wpStep prog rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (PostSpec vs)) -∗
      ∀ (vs : List Val) (_ : fd.params.length = vs.length),
        Pre vs -∗
        wp prog (.call fn (EctxItem.valExprs vs)) (PostSpec vs) := by
  let ArgIdx := { vs : List Val // fd.params.length = vs.length }
  iintro #Hstep %vs₀ %hlen₀ HPre₀
  rw [wp_call_vals hfind hlen₀]
  ihave Hcoind : (∀ idx : ArgIdx,
      Pre idx.val -∗
        wp prog (fd.body.substMany ((fd.params.map Prod.fst).zip idx.val)) (PostSpec idx.val)) $$ []
  · iapply wp_coind_indexed (ι := ArgIdx)
      (target := fun idx => fd.body.substMany ((fd.params.map Prod.fst).zip idx.val))
      (Pre := fun idx => Pre idx.val)
      (PostSpec := fun idx => PostSpec idx.val)
    iintro !> %rec_k %hrec_wand #Hlift #Hrec %idx HPre
    rcases idx with ⟨vs, hlen⟩
    iapply Hstep $$ %rec_k %hrec_wand Hlift [] %vs %hlen HPre
    iintro !> %vs' %hlen' %Φ' HPre' Hpost'
    iapply Hrec $$ %(⟨vs', hlen'⟩ : ArgIdx) %Φ' HPre' Hpost'
  iapply Hcoind $$ %(⟨vs₀, hlen₀⟩ : ArgIdx) HPre₀

/-! ## 8. Pure Reduction Steps Under Evaluation Contexts (Tactic Support) -/

/-- Congruence of `wp` under an evaluation context `K` for any postcondition-uniform
    equation `∀ Ψ, wp prog e Ψ = wp prog e' Ψ` (e.g. a pure reduction step `e ↦ e'`). -/
theorem wp_ctx_congr (K : Ectx) {e e' : Expr}
    (h : ∀ Ψ : Post PROP, wp prog e Ψ = wp prog e' Ψ) (Φ : Post PROP) :
    wp prog (K.fill e) Φ = wp prog (K.fill e') Φ := by
  rw [wp_bind_eq, h, ← wp_bind_eq]

/-- `wp_ctx_congr` composed with a syntactic normalisation `e' = e''` of the reduct
    (e.g. computing a substitution). This is the single rewriting principle used by the
    `wp_pure` / `wp_call` tactics. -/
theorem wp_pure_step (K : Ectx) {e e' e'' : Expr}
    (h : ∀ Ψ : Post PROP, wp prog e Ψ = wp prog e' Ψ) (h' : e' = e'') (Φ : Post PROP) :
    wp prog (K.fill e) Φ = wp prog (K.fill e'') Φ := by
  subst h'; exact wp_ctx_congr K h Φ

theorem wp_step_lam (x : Var) (body : Expr) (Ψ : Post PROP) :
    wp prog (.lam x body) Ψ = wp prog (.val (.lam x body)) Ψ := by
  rw [wp_lam, wp_val]

theorem wp_step_unop {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v') (Ψ : Post PROP) :
    wp prog (.unop op (.val v)) Ψ = wp prog (.val v') Ψ := by
  rw [wp_unop_val hop, wp_val]

theorem wp_step_binop {op : BinOp} {v₀ v₁ v' : Val} (hop : evalBinOp op v₀ v₁ = some v')
    (Ψ : Post PROP) :
    wp prog (.binop op (.val v₀) (.val v₁)) Ψ = wp prog (.val v') Ψ := by
  rw [wp_binop_val hop, wp_val]

theorem wp_step_pair (v₀ v₁ : Val) (Ψ : Post PROP) :
    wp prog (.pair (.val v₀) (.val v₁)) Ψ = wp prog (.val (.pair v₀ v₁)) Ψ := by
  rw [wp_pair_val, wp_val]

theorem wp_step_fst (v₀ v₁ : Val) (Ψ : Post PROP) :
    wp prog (.fst (.val (.pair v₀ v₁))) Ψ = wp prog (.val v₀) Ψ := by
  rw [wp_fst_val, wp_val]

theorem wp_step_snd (v₀ v₁ : Val) (Ψ : Post PROP) :
    wp prog (.snd (.val (.pair v₀ v₁))) Ψ = wp prog (.val v₁) Ψ := by
  rw [wp_snd_val, wp_val]

theorem wp_step_inl (v : Val) (Ψ : Post PROP) :
    wp prog (.inl (.val v)) Ψ = wp prog (.val (.inl v)) Ψ := by
  rw [wp_inl_val, wp_val]

theorem wp_step_inr (v : Val) (Ψ : Post PROP) :
    wp prog (.inr (.val v)) Ψ = wp prog (.val (.inr v)) Ψ := by
  rw [wp_inr_val, wp_val]

theorem wp_step_matchSum_inl (v₀ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post PROP) :
    wp prog (.matchSum (.val (.inl v₀)) x₀ e₀ x₁ e₁) Ψ = wp prog (e₀.subst x₀ v₀) Ψ :=
  wp_matchSum_inl v₀ x₀ e₀ x₁ e₁ Ψ

theorem wp_step_matchSum_inr (v₁ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post PROP) :
    wp prog (.matchSum (.val (.inr v₁)) x₀ e₀ x₁ e₁) Ψ = wp prog (e₁.subst x₁ v₁) Ψ :=
  wp_matchSum_inr v₁ x₀ e₀ x₁ e₁ Ψ

theorem wp_step_ite_true {b : Bool} (hb : b = Bool.true) (et ee : Expr) (Ψ : Post PROP) :
    wp prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wp prog et Ψ := by
  subst hb; exact wp_ite_true et ee Ψ

theorem wp_step_ite_false {b : Bool} (hb : b = Bool.false) (et ee : Expr) (Ψ : Post PROP) :
    wp prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wp prog ee Ψ := by
  subst hb; exact wp_ite_false et ee Ψ

theorem wp_step_letIn (x : Var) (v : Val) (e₂ : Expr) (Ψ : Post PROP) :
    wp prog (.letIn x (.val v) e₂) Ψ = wp prog (e₂.subst x v) Ψ :=
  wp_letIn_val x v e₂ Ψ

theorem wp_step_app (x : Var) (body : Expr) (va : Val) (Ψ : Post PROP) :
    wp prog (.app (.val (.lam x body)) (.val va)) Ψ = wp prog (body.subst x va) Ψ :=
  wp_app_val x body va Ψ

theorem wp_step_call {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Ψ : Post PROP) :
    wp prog (.call fn (EctxItem.valExprs vs)) Ψ =
      wp prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Ψ :=
  wp_call_vals hfind hlen Ψ

theorem wp_step_loop {v_init : Val} {x_acc : Var} {e_body e_body' : Expr}
    (hsub : e_body.subst x_acc v_init = e_body') (Ψ : Post PROP) :
    wp prog (.loop (.val v_init) x_acc e_body) Ψ =
      wp prog (.matchSum e_body'
        x_acc (.loop (.var x_acc) x_acc e_body)
        x_acc (.var x_acc)) Ψ := by
  subst hsub
  rw [wp_loop_val, wp_matchSum]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v =>
    cases v <;> simp [Expr.subst, wp_val]

theorem subst_var_self (x : Var) (v : Val) :
    Expr.subst x v (.var x) = .val v := by
  simp [Expr.subst]

theorem subst_loop_self (x : Var) (v : Val) (e_body : Expr) :
    Expr.subst x v (.loop (.var x) x e_body) = .loop (.val v) x e_body := by
  simp [Expr.subst]

/-- A `panic` inside any evaluation context bubbles up to the root in one step. -/
theorem wp_step_panic_ctx (K : Ectx) (Φ : Post PROP) :
    wp prog (K.fill .panic) Φ = wp prog .panic Φ := by
  rw [wp_fill_panic, wp_panic]

/-! ## 9. Function-Level `WP-bind` (`IsEctx`) -/

/-- **`WP-bind` for function-level evaluation contexts** (exact equality; in iris-lean BIs the
    OFE equivalence `≡` on `PROP` is propositional equality, cf. `OFE.eq_dist` / `BI.equiv_iff`). -/
theorem wp_bind_ctx_eq (K : Expr → Expr) [h : IsEctx K] (prog : Prog) (e : Expr) (Φ : Post PROP) :
    wp prog (K e) Φ = wp prog e (bindVal Φ fun v => wp prog (K (.val v)) Φ) := by
  rw [h.fill_eq e, wp_bind_eq]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v => simp only [bindVal_val, h.fill_eq]

/-- **`WP-bind` for function-level evaluation contexts** as a bi-entailment. -/
theorem wp_bind_ctx (K : Expr → Expr) [IsEctx K] (prog : Prog) (e : Expr) (Φ : Post PROP) :
    wp prog (K e) Φ ⊣⊢ wp prog e (bindVal Φ fun v => wp prog (K (.val v)) Φ) :=
  BI.equiv_iff.mp (wp_bind_ctx_eq K prog e Φ)

/-- **`WP-bind` with a single result continuation** (valid in any BI): evaluate `e` under `Ψ`,
    then continue with `K (.val v)` on normal results and with `Φ .panic` on panics. -/
theorem wp_bind_wand_result (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post PROP} :
    wp prog e Ψ ∗ (∀ r, Ψ r -∗ bindVal Φ (fun v => wp prog (K (.val v)) Φ) r) ⊢
      wp prog (K e) Φ := by
  rw [wp_bind_ctx_eq K]
  iintro ⟨Hwp, Hk⟩
  iapply wp_wand $$ Hk Hwp

/-! ## 10. Pure-Postcondition Specification Chaining (Affine BIs) -/

section PureChaining

variable [BIAffine PROP]

/-- **Core pure-spec chaining**: a spec with a *pure* postcondition `⌜φ r⌝` (proved from `emp`)
    can be used in any context `P`: it suffices to establish `Ψ r` from `P` for every `r` with `φ r`.
    (In a non-affine BI the leftover `⌜φ r⌝` resource could not be discarded, hence `[BIAffine PROP]`.) -/
theorem wp_pure_spec_entails {P : PROP} {e : Expr} {φ : RtVal → Prop} {Ψ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e (fun r => iprop(⌜φ r⌝)))
    (hcont : ∀ r, φ r → (P ⊢ Ψ r)) :
    P ⊢ wp prog e Ψ := by
  refine emp_sep.2.trans ((sep_mono_left hwp).trans (wp_frame_r.trans (wp_mono fun r => ?_)))
  exact pure_elim (φ r) sep_elim_left fun h => sep_elim_right.trans (hcont r h)

/-- **`WP-bind` with explicit continuation wands**: evaluate `e` under `Ψ`, then continue with
    `K (.val v)` on normal results and transfer `Ψ .panic` into `Φ .panic` on panics
    (the unused continuation is discarded, hence `[BIAffine PROP]`). -/
theorem wp_bind_wand (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post PROP} :
    wp prog e Ψ ∗ (∀ v, Ψ (.val v) -∗ wp prog (K (.val v)) Φ) ∗ (Ψ .panic -∗ Φ .panic) ⊢
      wp prog (K e) Φ := by
  refine (sep_mono_right (forall_intro fun r => ?_)).trans (wp_bind_wand_result K)
  rcases r with v | _
  · exact sep_elim_left.trans (forall_elim v)
  · exact sep_elim_right

/-- Chain an arbitrary (possibly spatial) specification `⊢ wp prog e Ψ` into an evaluation
    context `K`: the continuation receives `Ψ (.val v)` as a resource, and panics are transferred. -/
theorem wp_bind_spec (K : Expr → Expr) [IsEctx K] {P : PROP} {e : Expr} {Φ Ψ : Post PROP}
    (hspec : ⊢@{PROP} wp prog e Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wp prog (K (.val v)) Φ)
    (hpanic : Ψ .panic ⊢ Φ .panic) :
    P ⊢ wp prog (K e) Φ := by
  refine .trans ?_ (wp_bind_wand K (Ψ := Ψ))
  refine emp_sep.2.trans (sep_mono hspec ?_)
  refine .trans ?_ (sep_mono hcont (entails_wand_emp hpanic))
  exact sep_emp.2

/-- Chain an arbitrary specification `⊢ wp prog e₁ Ψ` into `let x = e₁ in e₂`. -/
theorem wp_letIn_spec {P : PROP} {x : Var} {e₁ e₂ : Expr} {Φ Ψ : Post PROP}
    (hspec : ⊢@{PROP} wp prog e₁ Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wp prog (e₂.subst x v) Φ)
    (hpanic : Ψ .panic ⊢ Φ .panic) :
    P ⊢ wp prog (.letIn x e₁ e₂) Φ := by
  refine wp_bind_spec (fun e => Expr.letIn x e e₂) hspec ?_ hpanic
  simp only [wp_letIn_val]
  exact hcont

/-- Pure spec chaining under a function-level evaluation context, in context `P`. -/
theorem wp_bind_pure_entails (K : Expr → Expr) [IsEctx K] {P : PROP} {e : Expr}
    {φ : RtVal → Prop} {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wp prog (K (.val v)) Φ)) :
    P ⊢ wp prog (K e) Φ := by
  rw [wp_bind_ctx_eq K]
  refine wp_pure_spec_entails hwp fun r hr => ?_
  cases r with
  | panic => exact (hnot_panic hr).elim
  | val v => exact hcont v hr

/-- **Pure spec chaining** under a function-level evaluation context `K`. -/
theorem wp_bind_pure {K : Expr → Expr} [IsEctx K] {prog : Prog} {e : Expr}
    {φ : RtVal → Prop} {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (⊢@{PROP} wp prog (K (.val v)) Φ)) :
    ⊢@{PROP} wp prog (K e) Φ :=
  wp_bind_pure_entails K hwp hnot_panic hcont

/-- Exact-value spec chaining under a function-level evaluation context, in context `P`. -/
theorem wp_bind_eq_val_entails (K : Expr → Expr) [IsEctx K] {P : PROP} {e : Expr} {v : Val}
    {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wp prog (K (.val v)) Φ) :
    P ⊢ wp prog (K e) Φ :=
  wp_bind_pure_entails K hwp nofun fun _ hv => by cases hv; exact hcont

/-- **Exact-value spec chaining** under a function-level evaluation context `K`. -/
theorem wp_bind_eq_val {K : Expr → Expr} [IsEctx K] {prog : Prog} {e : Expr} {v : Val}
    {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{PROP} wp prog (K (.val v)) Φ) :
    ⊢@{PROP} wp prog (K e) Φ :=
  wp_bind_eq_val_entails K hwp hcont

/-- Pure spec chaining through `let x = e₁ in e₂`, in context `P`. -/
theorem wp_letIn_pure_entails {P : PROP} {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop}
    {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wp prog (e₂.subst x v) Φ)) :
    P ⊢ wp prog (.letIn x e₁ e₂) Φ := by
  rw [wp_letIn]
  refine wp_pure_spec_entails hwp fun r hr => ?_
  cases r with
  | panic => exact (hnot_panic hr).elim
  | val v => exact hcont v hr

/-- **Pure spec chaining through `let`**: the pervasive sequencing construct of HLLC programs. -/
theorem wp_letIn_pure {prog : Prog} {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop} {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic := by nofun)
    (hcont : ∀ v, φ (.val v) → (⊢@{PROP} wp prog (e₂.subst x v) Φ)) :
    ⊢@{PROP} wp prog (.letIn x e₁ e₂) Φ :=
  wp_letIn_pure_entails hwp hnot_panic hcont

/-- Exact-value spec chaining through `let x = e₁ in e₂`, in context `P`. -/
theorem wp_letIn_eq_val_entails {P : PROP} {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wp prog (e₂.subst x v) Φ) :
    P ⊢ wp prog (.letIn x e₁ e₂) Φ :=
  wp_letIn_pure_entails hwp nofun fun _ hv => by cases hv; exact hcont

/-- **Exact-value spec chaining through `let`**. -/
theorem wp_letIn_eq_val {prog : Prog} {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post PROP}
    (hwp : ⊢@{PROP} wp prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{PROP} wp prog (e₂.subst x v) Φ) :
    ⊢@{PROP} wp prog (.letIn x e₁ e₂) Φ :=
  wp_letIn_eq_val_entails hwp hcont

end PureChaining

/-- Finishing a value goal with a pure postcondition. -/
theorem wp_val_pure {P : PROP} {v : Val} {φ : RtVal → Prop} (h : φ (.val v)) :
    P ⊢ wp prog (.val v) (fun r => iprop(⌜φ r⌝)) := by
  rw [wp_val]; exact pure_intro h

/-! ## 11. Pure Loop Invariants -/

/-- Pure postcondition of a loop body w.r.t. a pure invariant `Inv` and the loop's own
    pure postcondition `φ`: `inl v_next` must re-establish `Inv v_next`, `inr v_out` must satisfy
    `φ (.val v_out)`, and a panic must satisfy `φ .panic`. -/
def LoopPost (Inv : Val → Prop) (φ : RtVal → Prop) : RtVal → Prop
  | .val (.inl v_next) => Inv v_next
  | .val (.inr v_out) => φ (.val v_out)
  | .panic => φ .panic
  | .val _ => False

@[simp] theorem LoopPost_inl (Inv : Val → Prop) (φ : RtVal → Prop) (v : Val) :
    LoopPost Inv φ (.val (.inl v)) = Inv v := rfl
@[simp] theorem LoopPost_inr (Inv : Val → Prop) (φ : RtVal → Prop) (v : Val) :
    LoopPost Inv φ (.val (.inr v)) = φ (.val v) := rfl
@[simp] theorem LoopPost_panic (Inv : Val → Prop) (φ : RtVal → Prop) :
    LoopPost Inv φ .panic = φ .panic := rfl
@[simp] theorem LoopPost_lit (Inv : Val → Prop) (φ : RtVal → Prop) (l : Lit) :
    LoopPost Inv φ (.val (.lit l)) = False := rfl
@[simp] theorem LoopPost_pair (Inv : Val → Prop) (φ : RtVal → Prop) (v₀ v₁ : Val) :
    LoopPost Inv φ (.val (.pair v₀ v₁)) = False := rfl
@[simp] theorem LoopPost_lam (Inv : Val → Prop) (φ : RtVal → Prop) (x : Var) (body : Expr) :
    LoopPost Inv φ (.val (.lam x body)) = False := rfl

/-- Pure loop-body postcondition when the loop is used as a (non-panicking) value producer:
    `inr v_out` must satisfy `ψ v_out`. -/
def LoopPostVal (Inv : Val → Prop) (ψ : Val → Prop) : RtVal → Prop
  | .val (.inl v_next) => Inv v_next
  | .val (.inr v_out) => ψ v_out
  | _ => False

@[simp] theorem LoopPostVal_inl (Inv : Val → Prop) (ψ : Val → Prop) (v : Val) :
    LoopPostVal Inv ψ (.val (.inl v)) = Inv v := rfl
@[simp] theorem LoopPostVal_inr (Inv : Val → Prop) (ψ : Val → Prop) (v : Val) :
    LoopPostVal Inv ψ (.val (.inr v)) = ψ v := rfl
@[simp] theorem LoopPostVal_panic (Inv : Val → Prop) (ψ : Val → Prop) :
    LoopPostVal Inv ψ .panic = False := rfl
@[simp] theorem LoopPostVal_lit (Inv : Val → Prop) (ψ : Val → Prop) (l : Lit) :
    LoopPostVal Inv ψ (.val (.lit l)) = False := rfl
@[simp] theorem LoopPostVal_pair (Inv : Val → Prop) (ψ : Val → Prop) (v₀ v₁ : Val) :
    LoopPostVal Inv ψ (.val (.pair v₀ v₁)) = False := rfl
@[simp] theorem LoopPostVal_lam (Inv : Val → Prop) (ψ : Val → Prop) (x : Var) (body : Expr) :
    LoopPostVal Inv ψ (.val (.lam x body)) = False := rfl

/-- Loop-body postcondition (in `PROP`) for a pure invariant `Inv` and an arbitrary loop
    postcondition `Φ`. -/
def loopPost (Inv : Val → Prop) (Φ : Post PROP) : Post PROP
  | .val (.inl v_next) => iprop(⌜Inv v_next⌝)
  | .val (.inr v_out) => Φ (.val v_out)
  | .panic => Φ .panic
  | .val _ => iprop(False)

@[simp] theorem loopPost_inl (Inv : Val → Prop) (Φ : Post PROP) (v : Val) :
    loopPost Inv Φ (.val (.inl v)) = iprop(⌜Inv v⌝) := rfl
@[simp] theorem loopPost_inr (Inv : Val → Prop) (Φ : Post PROP) (v : Val) :
    loopPost Inv Φ (.val (.inr v)) = Φ (.val v) := rfl
@[simp] theorem loopPost_panic (Inv : Val → Prop) (Φ : Post PROP) :
    loopPost Inv Φ .panic = Φ .panic := rfl
@[simp] theorem loopPost_lit (Inv : Val → Prop) (Φ : Post PROP) (l : Lit) :
    loopPost Inv Φ (.val (.lit l)) = iprop(False) := rfl
@[simp] theorem loopPost_pair (Inv : Val → Prop) (Φ : Post PROP) (v₀ v₁ : Val) :
    loopPost Inv Φ (.val (.pair v₀ v₁)) = iprop(False) := rfl
@[simp] theorem loopPost_lam (Inv : Val → Prop) (Φ : Post PROP) (x : Var) (body : Expr) :
    loopPost Inv Φ (.val (.lam x body)) = iprop(False) := rfl

/-- Converting a pure `LoopPost` body postcondition into `loopPost`. -/
theorem loopPost_of_LoopPost (Inv : Val → Prop) (φ : RtVal → Prop) (r : RtVal) :
    (iprop(⌜LoopPost Inv φ r⌝) : PROP) ⊢ loopPost Inv (fun r => iprop(⌜φ r⌝)) r := by
  rcases r with w | _
  · cases w <;> exact .rfl
  · exact .rfl

section PureLoops

variable [BIAffine PROP]

/-- **Pure loop invariant rule (arbitrary postcondition `Φ`)**: if `Inv v₀` holds and every body
    iteration from an `Inv`-state satisfies `loopPost Inv Φ`, then the loop satisfies `Φ`. -/
theorem wp_loop_inv_pure (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {Φ : Post PROP} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v → ⊢@{PROP} wp prog (e_body.subst x_acc v) (loopPost Inv Φ)) :
    ⊢@{PROP} wp prog (.loop (.val v₀) x_acc e_body) Φ := by
  iapply (wp_loop_inv (prog := prog) (fun v => iprop(⌜Inv v⌝)) x_acc e_body Φ) $$ [] %v₀
  · iintro !> %v %hv
    refine affine.trans ((hbody v hv).trans (wp_mono fun r => ?_))
    rcases r with w | _
    · cases w <;> exact .rfl
    · exact .rfl
  · exact pure_intro hinit

/-- **Pure loop invariant rule for pure postconditions `⌜φ r⌝`**
    (`loop (val v₀) (x_acc => e_body)` satisfies `⌜φ r⌝` from a pure invariant `Inv`). -/
theorem wp_loop_pure_inv (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {φ : RtVal → Prop} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{PROP} wp prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPost Inv φ r⌝))) :
    ⊢@{PROP} wp prog (.loop (.val v₀) x_acc e_body) (fun r => iprop(⌜φ r⌝)) :=
  wp_loop_inv_pure Inv hinit fun v hv =>
    (hbody v hv).trans (wp_mono fun r => loopPost_of_LoopPost Inv φ r)

/-- `LoopPostVal Inv ψ` is `LoopPost Inv` for the value-only postcondition `∃ v, r = .val v ∧ ψ v`. -/
theorem LoopPostVal_imp_LoopPost (Inv : Val → Prop) (ψ : Val → Prop) (r : RtVal)
    (h : LoopPostVal Inv ψ r) : LoopPost Inv (fun r => ∃ v, r = .val v ∧ ψ v) r := by
  rcases r with w | _
  · cases w with
    | inl v => exact h
    | inr v => exact ⟨v, rfl, h⟩
    | _ => exact h.elim
  · exact h.elim

/-- **Pure loop invariant rule for `let x = loop (val v₀) (x_acc => e_body) in e₂`**:
    the loop never panics and its `inr v_out` results satisfy `ψ`, after which the continuation
    `e₂[x := v_out]` is verified for each such `v_out`. -/
theorem wp_letIn_loop_inv {P : PROP} {x x_acc : Var} {e_body e₂ : Expr} {v₀ : Val} {Φ : Post PROP}
    (Inv : Val → Prop) (ψ : Val → Prop) (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{PROP} wp prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPostVal Inv ψ r⌝)))
    (hcont : ∀ v_out, ψ v_out → (P ⊢ wp prog (e₂.subst x v_out) Φ)) :
    P ⊢ wp prog (.letIn x (.loop (.val v₀) x_acc e_body) e₂) Φ := by
  refine wp_letIn_pure_entails (φ := fun r => ∃ v, r = .val v ∧ ψ v) ?_ (by nofun) ?_
  · exact wp_loop_pure_inv Inv hinit fun v hv =>
      (hbody v hv).trans (wp_mono fun r => pure_mono (LoopPostVal_imp_LoopPost Inv ψ r))
  · intro v hv
    obtain ⟨v', hv', hψ⟩ := hv
    cases hv'
    exact hcont _ hψ

end PureLoops

end StructuralRules

end FixpointDef

end LeanDev.HLLC.Iris
