/-
  Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC` in `IProp GF`
  (`LeanDev/HLLC/Iris/WeakestPre.lean`).

  Defines a single weakest precondition `wp E prog e Φ : IProp GF` directly over Iris's
  `IProp GF` (for any `{hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]`) and mask
  `E : CoPset`, supporting non-mask-changing fancy updates `|={E}=>` before and after every step
  and bubbling `panic` outcomes (`RtVal := .val v | .panic`):
  - Non-recursive constructs (`val`, `lam`, `panic`, `var`, `unop`, `binop`, `pair`, `fst`, `snd`,
    `inl`, `inr`, `matchSum`, `ite`, `letIn`, plus argument evaluation) recurse directly on syntax
    (`synSize`) via `wpStep` / `wpStepArgs`.
  - Potentially recursive jumps (`app`, `call`, `loop` re-entry) tie the knot via Iris's
    greatest fixed point `bi_greatest_fixpoint` (using a Coyoneda continuation wrapper `callK`
    so `BIMonoPred` holds despite nested continuations, then collapsing `callK` via `wp_wand_fupd`).
-/
import LeanDev.HLLC.Iris.Syntax
import Iris.BI
import Iris.BI.Lib.Fixpoint
import Iris.Std.CoPset
import Iris.Instances.IProp
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.Invariants
import Iris.ProofMode

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.OFE _root_.Iris.ProofMode

/-! ## 0. Non-Mask-Changing Fancy-Update (`|={E}=>`) Helper Lemmas -/

section FUpdHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset}

theorem fupd_idem_eq {P : IProp GF} :
    iprop(|={E}=> |={E}=> P) = iprop(|={E}=> P) :=
  BIBase.BiEntails.to_eq fupd_idem

theorem fupd_intro_wand {P : IProp GF} :
    ⊢ P ={E}=∗ P :=
  entails_wand fupd_intro

theorem fupd_wand_wand {P Q : IProp GF} :
    ⊢ (P -∗ Q) -∗ (|={E}=> P) ={E}=∗ Q :=
  entails_wand (wand_intro fupd_wand_left)

theorem fupd_wand_fupd_wand {P Q : IProp GF} :
    ⊢ (P ={E}=∗ Q) -∗ (|={E}=> P) ={E}=∗ Q :=
  entails_wand (wand_intro (fupd_wand_left.trans fupd_trans))

theorem fupd_false_wand {P : IProp GF} :
    P ⊢ (|={E}=> False) ={E}=∗ False :=
  wand_intro sep_elim_right

end FUpdHelpers

/-! ## 1. Syntactic Recursion Layer (`wpStep` and `wpStepArgs`) -/

mutual
  /-- One-epoch syntactic weakest precondition for `HLLC.Expr` at mask `E : CoPset`.
      Recursively reduces all non-jumping expression formers by substitution and `bindVal`,
      wrapping every leaf outcome and continuation jump (`app`, `call`, `loop`) in `|={E}=>`. -/
  def wpStep {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
      (E : CoPset) (prog : Prog) (k : Cont GF) (e : Expr) (Φ : Post GF) : IProp GF :=
    match e with
    | .val v => iprop(|={E}=> Φ (.val v))
    | .lam x body => iprop(|={E}=> Φ (.val (.lam x body)))
    | .panic => iprop(|={E}=> Φ .panic)
    | .var _ => iprop(|={E}=> False)
    | .unop op e₀ =>
        wpStep E prog k e₀ (bindVal Φ fun v =>
          match evalUnOp op v with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))
    | .binop op e₀ e₁ =>
        wpStep E prog k e₀ (bindVal Φ fun v₀ =>
          wpStep E prog k e₁ (bindVal Φ fun v₁ =>
            match evalBinOp op v₀ v₁ with
            | some v' => iprop(|={E}=> Φ (.val v'))
            | none => iprop(|={E}=> False)))
    | .pair e₀ e₁ =>
        wpStep E prog k e₀ (bindVal Φ fun v₀ =>
          wpStep E prog k e₁ (bindVal Φ fun v₁ =>
            iprop(|={E}=> Φ (.val (.pair v₀ v₁)))))
    | .fst e₀ =>
        wpStep E prog k e₀ (bindVal Φ fun v =>
          match v with
          | .pair v₀ _ => iprop(|={E}=> Φ (.val v₀))
          | _ => iprop(|={E}=> False))
    | .snd e₀ =>
        wpStep E prog k e₀ (bindVal Φ fun v =>
          match v with
          | .pair _ v₁ => iprop(|={E}=> Φ (.val v₁))
          | _ => iprop(|={E}=> False))
    | .inl e₀ =>
        wpStep E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inl v))))
    | .inr e₀ =>
        wpStep E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inr v))))
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        wpStep E prog k e₀ (bindVal Φ fun v =>
          match v with
          | .inl v₀ => wpStep E prog k (e_inl.subst x₀ v₀) Φ
          | .inr v₁ => wpStep E prog k (e_inr.subst x₁ v₁) Φ
          | _ => iprop(|={E}=> False))
    | .ite ec et ee =>
        wpStep E prog k ec (bindVal Φ fun v =>
          match v with
          | .lit (.bool Bool.true) => wpStep E prog k et Φ
          | .lit (.bool Bool.false) => wpStep E prog k ee Φ
          | _ => iprop(|={E}=> False))
    | .letIn x e₁ e₂ =>
        wpStep E prog k e₁ (bindVal Φ fun v₁ =>
          wpStep E prog k (e₂.subst x v₁) Φ)
    | .app ef ea =>
        wpStep E prog k ef (bindVal Φ fun vf =>
          wpStep E prog k ea (bindVal Φ fun va =>
            match vf with
            | .lam x body => iprop(|={E}=> k (body.subst x va) Φ)
            | _ => iprop(|={E}=> False)))
    | .call fn args =>
        wpStepArgs E prog k args Φ fun vs =>
          match prog.findFun? fn with
          | some fd =>
              if fd.params.length = vs.length then
                iprop(|={E}=> k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ)
              else
                iprop(|={E}=> False)
          | none => iprop(|={E}=> False)
    | .loop e_init x_acc e_body =>
        wpStep E prog k e_init (bindVal Φ fun v_init =>
          wpStep E prog k (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => iprop(|={E}=> Φ (.val v_out))
            | .inl v_next => iprop(|={E}=> k (.loop (.val v_next) x_acc e_body) Φ)
            | _ => iprop(|={E}=> False)))
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  /-- Left-to-right syntactic evaluation of call argument lists at mask `E : CoPset`. -/
  def wpStepArgs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
      (E : CoPset) (prog : Prog) (k : Cont GF) (es : List Expr)
      (Φ_panic : Post GF) (K_vals : List Val → IProp GF) : IProp GF :=
    match es with
    | [] => iprop(|={E}=> K_vals [])
    | e :: rest =>
        wpStep E prog k e (bindVal Φ_panic fun v =>
          wpStepArgs E prog k rest Φ_panic fun vs => K_vals (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-! ### Simp Unfolding Lemmas and `fupd` Absorption for `wpStep` and `wpStepArgs` -/

section WpStepEquations

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : CoPset} {prog : Prog} {k : Cont GF}

@[simp] theorem wpStep_val (v : Val) (Φ : Post GF) :
    wpStep E prog k (.val v) Φ = iprop(|={E}=> Φ (.val v)) := by rw [wpStep]

@[simp] theorem wpStep_lam (x : Var) (body : Expr) (Φ : Post GF) :
    wpStep E prog k (.lam x body) Φ = iprop(|={E}=> Φ (.val (.lam x body))) := by rw [wpStep]

@[simp] theorem wpStep_panic (Φ : Post GF) :
    wpStep E prog k .panic Φ = iprop(|={E}=> Φ .panic) := by rw [wpStep]

@[simp] theorem wpStep_var (x : Var) (Φ : Post GF) :
    wpStep E prog k (.var x) Φ = iprop(|={E}=> False) := by rw [wpStep]

@[simp] theorem wpStep_unop (op : UnOp) (e₀ : Expr) (Φ : Post GF) :
    wpStep E prog k (.unop op e₀) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v =>
        match evalUnOp op v with
        | some v' => iprop(|={E}=> Φ (.val v'))
        | none => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_binop (op : BinOp) (e₀ e₁ : Expr) (Φ : Post GF) :
    wpStep E prog k (.binop op e₀ e₁) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v₀ =>
        wpStep E prog k e₁ (bindVal Φ fun v₁ =>
          match evalBinOp op v₀ v₁ with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))) := by rw [wpStep]

@[simp] theorem wpStep_pair (e₀ e₁ : Expr) (Φ : Post GF) :
    wpStep E prog k (.pair e₀ e₁) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v₀ =>
        wpStep E prog k e₁ (bindVal Φ fun v₁ =>
          iprop(|={E}=> Φ (.val (.pair v₀ v₁))))) := by rw [wpStep]

@[simp] theorem wpStep_fst (e₀ : Expr) (Φ : Post GF) :
    wpStep E prog k (.fst e₀) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v =>
        match v with
        | .pair v₀ _ => iprop(|={E}=> Φ (.val v₀))
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_snd (e₀ : Expr) (Φ : Post GF) :
    wpStep E prog k (.snd e₀) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v =>
        match v with
        | .pair _ v₁ => iprop(|={E}=> Φ (.val v₁))
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_inl (e₀ : Expr) (Φ : Post GF) :
    wpStep E prog k (.inl e₀) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inl v)))) := by rw [wpStep]

@[simp] theorem wpStep_inr (e₀ : Expr) (Φ : Post GF) :
    wpStep E prog k (.inr e₀) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inr v)))) := by rw [wpStep]

@[simp] theorem wpStep_matchSum (e₀ : Expr) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wpStep E prog k (.matchSum e₀ x₀ e_inl x₁ e_inr) Φ =
      wpStep E prog k e₀ (bindVal Φ fun v =>
        match v with
        | .inl v₀ => wpStep E prog k (e_inl.subst x₀ v₀) Φ
        | .inr v₁ => wpStep E prog k (e_inr.subst x₁ v₁) Φ
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_ite (ec et ee : Expr) (Φ : Post GF) :
    wpStep E prog k (.ite ec et ee) Φ =
      wpStep E prog k ec (bindVal Φ fun v =>
        match v with
        | .lit (.bool Bool.true) => wpStep E prog k et Φ
        | .lit (.bool Bool.false) => wpStep E prog k ee Φ
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_letIn (x : Var) (e₁ e₂ : Expr) (Φ : Post GF) :
    wpStep E prog k (.letIn x e₁ e₂) Φ =
      wpStep E prog k e₁ (bindVal Φ fun v₁ =>
        wpStep E prog k (e₂.subst x v₁) Φ) := by rw [wpStep]

@[simp] theorem wpStep_app (ef ea : Expr) (Φ : Post GF) :
    wpStep E prog k (.app ef ea) Φ =
      wpStep E prog k ef (bindVal Φ fun vf =>
        wpStep E prog k ea (bindVal Φ fun va =>
          match vf with
          | .lam x body => iprop(|={E}=> k (body.subst x va) Φ)
          | _ => iprop(|={E}=> False))) := by rw [wpStep]

@[simp] theorem wpStep_call (fn : FunName) (args : List Expr) (Φ : Post GF) :
    wpStep E prog k (.call fn args) Φ =
      wpStepArgs E prog k args Φ (fun vs =>
        match prog.findFun? fn with
        | some fd =>
            if fd.params.length = vs.length then
              iprop(|={E}=> k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ)
            else
              iprop(|={E}=> False)
        | none => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wpStep E prog k (.loop e_init x_acc e_body) Φ =
      wpStep E prog k e_init (bindVal Φ fun v_init =>
        wpStep E prog k (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
          match v_step with
          | .inr v_out => iprop(|={E}=> Φ (.val v_out))
          | .inl v_next => iprop(|={E}=> k (.loop (.val v_next) x_acc e_body) Φ)
          | _ => iprop(|={E}=> False))) := by rw [wpStep]

@[simp] theorem wpStepArgs_nil (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpStepArgs E prog k [] Φ_panic K_vals = iprop(|={E}=> K_vals []) := by rw [wpStepArgs]

@[simp] theorem wpStepArgs_cons (e : Expr) (rest : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpStepArgs E prog k (e :: rest) Φ_panic K_vals =
      wpStep E prog k e (bindVal Φ_panic fun v =>
        wpStepArgs E prog k rest Φ_panic fun vs => K_vals (v :: vs)) := by rw [wpStepArgs]

mutual
  /-- Every outcome leaf of `wpStep E` is wrapped in `|={E}=>`, so `|={E}=>` absorbs into `wpStep E`. -/
  theorem fupd_wpStep (e : Expr) (Φ : Post GF) :
      iprop(|={E}=> wpStep E prog k e Φ) = wpStep E prog k e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_var, fupd_idem_eq]
    | .unop _ e₀ => simp only [wpStep_unop]; exact fupd_wpStep e₀ _
    | .binop _ e₀ _ => simp only [wpStep_binop]; exact fupd_wpStep e₀ _
    | .pair e₀ _ => simp only [wpStep_pair]; exact fupd_wpStep e₀ _
    | .fst e₀ => simp only [wpStep_fst]; exact fupd_wpStep e₀ _
    | .snd e₀ => simp only [wpStep_snd]; exact fupd_wpStep e₀ _
    | .inl e₀ => simp only [wpStep_inl]; exact fupd_wpStep e₀ _
    | .inr e₀ => simp only [wpStep_inr]; exact fupd_wpStep e₀ _
    | .matchSum e₀ _ _ _ _ => simp only [wpStep_matchSum]; exact fupd_wpStep e₀ _
    | .ite ec _ _ => simp only [wpStep_ite]; exact fupd_wpStep ec _
    | .letIn _ e₁ _ => simp only [wpStep_letIn]; exact fupd_wpStep e₁ _
    | .app ef _ => simp only [wpStep_app]; exact fupd_wpStep ef _
    | .call _ args => simp only [wpStep_call]; exact fupd_wpStepArgs args Φ _
    | .loop e_init _ _ => simp only [wpStep_loop]; exact fupd_wpStep e_init _
  termination_by synSize e
  decreasing_by
    all_goals simp_wf; simp only [synSize]; omega

  /-- Fancy-update absorption for `wpStepArgs E`. -/
  theorem fupd_wpStepArgs (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      iprop(|={E}=> wpStepArgs E prog k es Φ_panic K_vals) =
        wpStepArgs E prog k es Φ_panic K_vals := by
    match es with
    | [] => simp only [wpStepArgs_nil, fupd_idem_eq]
    | e :: _ => simp only [wpStepArgs_cons]; exact fupd_wpStep e _
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

attribute [simp] fupd_wpStep fupd_wpStepArgs

@[simp] theorem wpStepArgs_valExprs (vs : List Val)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpStepArgs E prog k (EctxItem.valExprs vs) Φ_panic K_vals = iprop(|={E}=> K_vals vs) := by
  induction vs generalizing K_vals with
  | nil => simp
  | cons v vs ih => simp [ih, fupd_idem_eq]

end WpStepEquations

/-! ## 2. Non-Expansiveness, Wand, Monotonicity, and Mask Monotonicity of `wpStep` -/

section WpStepProperties

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem bindVal_ne {n : Nat} {Φ₁ Φ₂ : Post GF} {f₁ f₂ : Val → IProp GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hf : ∀ v, f₁ v ≡{n}≡ f₂ v) (r : RtVal) :
    bindVal Φ₁ f₁ r ≡{n}≡ bindVal Φ₂ f₂ r := by
  cases r with
  | panic => exact hΦ .panic
  | val v => exact hf v

mutual
  theorem wpStep_ne {E : CoPset} {prog : Prog} {n : Nat} {k₁ k₂ : Cont GF}
      (hk : ∀ (e : Expr) {Φ₁ Φ₂ : Post GF},
        (∀ r, Φ₁ r ≡{n}≡ Φ₂ r) → k₁ e Φ₁ ≡{n}≡ k₂ e Φ₂)
      (e : Expr) {Φ₁ Φ₂ : Post GF}
      (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
      wpStep E prog k₁ e Φ₁ ≡{n}≡ wpStep E prog k₂ e Φ₂ := by
    match e with
    | .val v => simp only [wpStep_val]; exact BIFUpdate.ne.ne (hΦ (.val v))
    | .lam x body => simp only [wpStep_lam]; exact BIFUpdate.ne.ne (hΦ (.val (.lam x body)))
    | .panic => simp only [wpStep_panic]; exact BIFUpdate.ne.ne (hΦ .panic)
    | .var _ => simp only [wpStep_var]; exact .rfl
    | .unop op e₀ =>
        simp only [wpStep_unop]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases evalUnOp op v with
        | none => exact .rfl
        | some v' => exact BIFUpdate.ne.ne (hΦ (.val v'))
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v₀ => ?_)
        refine wpStep_ne hk e₁ (bindVal_ne hΦ fun v₁ => ?_)
        cases evalBinOp op v₀ v₁ with
        | none => exact .rfl
        | some v' => exact BIFUpdate.ne.ne (hΦ (.val v'))
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v₀ => ?_)
        exact wpStep_ne hk e₁
          (bindVal_ne hΦ fun v₁ => BIFUpdate.ne.ne (hΦ (.val (.pair v₀ v₁))))
    | .fst e₀ =>
        simp only [wpStep_fst]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | pair v₀ _ => exact BIFUpdate.ne.ne (hΦ (.val v₀))
        | _ => exact .rfl
    | .snd e₀ =>
        simp only [wpStep_snd]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | pair _ v₁ => exact BIFUpdate.ne.ne (hΦ (.val v₁))
        | _ => exact .rfl
    | .inl e₀ =>
        simp only [wpStep_inl]
        exact wpStep_ne hk e₀ (bindVal_ne hΦ fun v => BIFUpdate.ne.ne (hΦ (.val (.inl v))))
    | .inr e₀ =>
        simp only [wpStep_inr]
        exact wpStep_ne hk e₀ (bindVal_ne hΦ fun v => BIFUpdate.ne.ne (hΦ (.val (.inr v))))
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
        | lam x body => exact BIFUpdate.ne.ne (hk (body.subst x va) hΦ)
        | _ => exact .rfl
    | .call fn args =>
        simp only [wpStep_call]
        refine wpStepArgs_ne hk args hΦ fun vs => ?_
        cases prog.findFun? fn with
        | none => exact .rfl
        | some fd =>
          by_cases hlen : fd.params.length = vs.length <;> simp only [hlen, ↓reduceIte]
          · exact BIFUpdate.ne.ne (hk _ hΦ)
          · exact .rfl
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        refine wpStep_ne hk e_init (bindVal_ne hΦ fun v_init => ?_)
        refine wpStep_ne hk (e_body.subst x_acc v_init) (bindVal_ne hΦ fun v_step => ?_)
        cases v_step with
        | inr v_out => exact BIFUpdate.ne.ne (hΦ (.val v_out))
        | inl v_next => exact BIFUpdate.ne.ne (hk (.loop (.val v_next) x_acc e_body) hΦ)
        | _ => exact .rfl
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_ne {E : CoPset} {prog : Prog} {n : Nat} {k₁ k₂ : Cont GF}
      (hk : ∀ (e : Expr) {Φ₁ Φ₂ : Post GF},
        (∀ r, Φ₁ r ≡{n}≡ Φ₂ r) → k₁ e Φ₁ ≡{n}≡ k₂ e Φ₂)
      (es : List Expr) {Φ₁ Φ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
      (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hK : ∀ vs, K₁ vs ≡{n}≡ K₂ vs) :
      wpStepArgs E prog k₁ es Φ₁ K₁ ≡{n}≡ wpStepArgs E prog k₂ es Φ₂ K₂ := by
    match es with
    | [] => simp only [wpStepArgs_nil]; exact BIFUpdate.ne.ne (hK [])
    | e :: rest =>
        simp only [wpStepArgs_cons]
        refine wpStep_ne hk e (bindVal_ne hΦ fun v => ?_)
        exact wpStepArgs_ne hk rest hΦ fun vs => hK (v :: vs)
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- If `k` satisfies fancy-update wand `wand_fupd`, then `wpStep E prog k` satisfies `wand_fupd`. -/
  theorem wpStep_wand_fupd {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ₁ Φ₂ : Post GF) :
      ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wpStep E prog k e Φ₁ -∗ wpStep E prog k e Φ₂ := by
    match e with
    | .val v =>
        simp only [wpStep_val]
        iintro Hw H; iapply fupd_wand_fupd_wand $$ [Hw] H; iapply Hw
    | .lam x body =>
        simp only [wpStep_lam]
        iintro Hw H; iapply fupd_wand_fupd_wand $$ [Hw] H; iapply Hw
    | .panic =>
        simp only [wpStep_panic]
        iintro Hw H; iapply fupd_wand_fupd_wand $$ [Hw] H; iapply Hw
    | .var _ =>
        simp only [wpStep_var]; iintro _; exact fupd_false_wand
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro Hw H
        iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases evalUnOp op v with
          | none => rw [fupd_idem_eq]; exact fupd_false_wand
          | some v' => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro Hw H
        iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ =>
            dsimp only [bindVal]
            cases evalBinOp op v₀ v₁ with
            | none => rw [fupd_idem_eq]; exact fupd_false_wand
            | some v' => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro Hw H
        iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ =>
            dsimp only [bindVal]; rw [fupd_idem_eq]
            iapply fupd_wand_fupd_wand; iapply Hw
    | .fst e₀ =>
        simp only [wpStep_fst]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair v₀ _ => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .snd e₀ =>
        simp only [wpStep_snd]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair _ v₁ => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .inl e₀ =>
        simp only [wpStep_inl]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .inr e₀ =>
        simp only [wpStep_inr]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk (e_inl.subst x₀ v₀)) $$ Hw
          | inr v₁ => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk (e_inr.subst x₁ v₁)) $$ Hw
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro Hw H; iapply (wpStep_wand_fupd hk ec) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk et) $$ Hw
              | false => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk ee) $$ Hw
            | _ => rw [fupd_idem_eq]; exact fupd_false_wand
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₁) $$ [Hw] H
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₁ => dsimp only [bindVal]; rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk (e₂.subst x v₁)) $$ Hw
    | .app ef ea =>
        simp only [wpStep_app]
        iintro Hw H; iapply (wpStep_wand_fupd hk ef) $$ [Hw] H
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iapply Hw
        | val vf =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk ea) $$ [Hw]
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iapply Hw
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body =>
              rw [fupd_idem_eq]; iapply fupd_wand_wand
              iapply (hk (body.subst x va) Φ₁ Φ₂) $$ Hw
            | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .call fn args =>
        simp only [wpStep_call]
        iintro Hw H; iapply (wpStepArgs_wand_fupd hk args) $$ [Hw] H
        iintro %o; cases o with
        | none => dsimp only []; iapply Hw
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => rw [fupd_idem_eq]; exact fupd_false_wand
          | some fd =>
            dsimp only []; split
            · rw [fupd_idem_eq]; iapply fupd_wand_wand; iapply (hk _ Φ₁ Φ₂) $$ Hw
            · rw [fupd_idem_eq]; exact fupd_false_wand
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro Hw H; iapply (wpStep_wand_fupd hk e_init) $$ [Hw] H
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v_init =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk (e_body.subst x_acc v_init)) $$ [Hw]
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
            | inl v_next =>
              rw [fupd_idem_eq]; iapply fupd_wand_wand
              iapply (hk (.loop (.val v_next) x_acc e_body) Φ₁ Φ₂) $$ Hw
            | _ => rw [fupd_idem_eq]; exact fupd_false_wand
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_wand_fupd {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ₁ Φ₂ : Post GF) (K₁ K₂ : List Val → IProp GF) :
      ⊢ (∀ o : Option (List Val),
          match o with
          | none => Φ₁ .panic ={E}=∗ Φ₂ .panic
          | some vs => K₁ vs ={E}=∗ K₂ vs) -∗
        wpStepArgs E prog k es Φ₁ K₁ -∗ wpStepArgs E prog k es Φ₂ K₂ := by
    match es with
    | [] =>
        simp only [wpStepArgs_nil]
        iintro Hand H; iapply fupd_wand_fupd_wand $$ [Hand] H; iapply Hand $$ %(some [])
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro Hand H; iapply (wpStep_wand_fupd hk e) $$ [Hand] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hand $$ %none
        | val v =>
          dsimp only [bindVal]; rw [fupd_wpStepArgs]
          iapply (wpStepArgs_wand_fupd hk rest) $$ [Hand]
          iintro %o; cases o with
          | none => dsimp only []; iapply Hand $$ %none
          | some vs => dsimp only []; iapply Hand $$ %(some (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- If `k` satisfies `wand`, then `wpStep E prog k` satisfies `wand` (linearly in the wand). -/
  theorem wpStep_wand {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ₁ Φ₂ : Post GF) :
      ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wpStep E prog k e Φ₁ -∗ wpStep E prog k e Φ₂ := by
    match e with
    | .val v =>
        simp only [wpStep_val]
        iintro Hw H; iapply fupd_wand_wand $$ [Hw] H; iapply Hw
    | .lam x body =>
        simp only [wpStep_lam]
        iintro Hw H; iapply fupd_wand_wand $$ [Hw] H; iapply Hw
    | .panic =>
        simp only [wpStep_panic]
        iintro Hw H; iapply fupd_wand_wand $$ [Hw] H; iapply Hw
    | .var _ =>
        simp only [wpStep_var]; iintro _; exact fupd_false_wand
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases evalUnOp op v with
          | none => exact fupd_false_wand
          | some v' => iapply fupd_wand_wand; iapply Hw
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; iapply (wpStep_wand hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ =>
            dsimp only [bindVal]
            cases evalBinOp op v₀ v₁ with
            | none => exact fupd_false_wand
            | some v' => iapply fupd_wand_wand; iapply Hw
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; iapply (wpStep_wand hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ => dsimp only [bindVal]; iapply fupd_wand_wand; iapply Hw
    | .fst e₀ =>
        simp only [wpStep_fst]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair v₀ _ => iapply fupd_wand_wand; iapply Hw
          | _ => exact fupd_false_wand
    | .snd e₀ =>
        simp only [wpStep_snd]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair _ v₁ => iapply fupd_wand_wand; iapply Hw
          | _ => exact fupd_false_wand
    | .inl e₀ =>
        simp only [wpStep_inl]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; iapply fupd_wand_wand; iapply Hw
    | .inr e₀ =>
        simp only [wpStep_inr]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; iapply fupd_wand_wand; iapply Hw
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => iapply (wpStep_wand hk (e_inl.subst x₀ v₀)) $$ Hw
          | inr v₁ => iapply (wpStep_wand hk (e_inr.subst x₁ v₁)) $$ Hw
          | _ => exact fupd_false_wand
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro Hw H; iapply (wpStep_wand hk ec) $$ [Hw] H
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
            | _ => exact fupd_false_wand
          | _ => exact fupd_false_wand
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro Hw H; iapply (wpStep_wand hk e₁) $$ [Hw] H
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₁ => dsimp only [bindVal]; iapply (wpStep_wand hk (e₂.subst x v₁)) $$ Hw
    | .app ef ea =>
        simp only [wpStep_app]
        iintro Hw H; iapply (wpStep_wand hk ef) $$ [Hw] H
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iapply Hw
        | val vf =>
          dsimp only [bindVal]; iapply (wpStep_wand hk ea) $$ [Hw]
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iapply Hw
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body => iapply fupd_wand_wand; iapply (hk (body.subst x va) Φ₁ Φ₂) $$ Hw
            | _ => exact fupd_false_wand
    | .call fn args =>
        simp only [wpStep_call]
        iintro Hw H; iapply (wpStepArgs_wand hk args) $$ [Hw] H
        iintro %o; cases o with
        | none => dsimp only []; iapply Hw
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => exact fupd_false_wand
          | some fd =>
            dsimp only []; split
            · iapply fupd_wand_wand; iapply (hk _ Φ₁ Φ₂) $$ Hw
            · exact fupd_false_wand
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro Hw H; iapply (wpStep_wand hk e_init) $$ [Hw] H
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v_init =>
          dsimp only [bindVal]; iapply (wpStep_wand hk (e_body.subst x_acc v_init)) $$ [Hw]
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => iapply fupd_wand_wand; iapply Hw
            | inl v_next =>
              iapply fupd_wand_wand
              iapply (hk (.loop (.val v_next) x_acc e_body) Φ₁ Φ₂) $$ Hw
            | _ => exact fupd_false_wand
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_wand {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ₁ Φ₂ : Post GF) (K₁ K₂ : List Val → IProp GF) :
      ⊢ (∀ o : Option (List Val),
          match o with
          | none => Φ₁ .panic -∗ Φ₂ .panic
          | some vs => K₁ vs -∗ K₂ vs) -∗
        wpStepArgs E prog k es Φ₁ K₁ -∗ wpStepArgs E prog k es Φ₂ K₂ := by
    match es with
    | [] =>
        simp only [wpStepArgs_nil]
        iintro Hand H; iapply fupd_wand_wand $$ [Hand] H; iapply Hand $$ %(some [])
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro Hand H; iapply (wpStep_wand hk e) $$ [Hand] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hand $$ %none
        | val v =>
          dsimp only [bindVal]; iapply (wpStepArgs_wand hk rest) $$ [Hand]
          iintro %o; cases o with
          | none => dsimp only []; iapply Hand $$ %none
          | some vs => dsimp only []; iapply Hand $$ %(some (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- Monotonicity of `wpStep E` in the continuation `k`, assuming `k₂` satisfies `wand`. -/
  theorem wpStep_mono_cont {E : CoPset} {prog : Prog} {k₁ k₂ : Cont GF}
      (hk₂ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
      (e : Expr) (Φ : Post GF) :
      ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗ wpStep E prog k₁ e Φ -∗ wpStep E prog k₂ e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_var]
        iintro _ $
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ e₀ (bindVal Φ fun v₀ =>
            wpStep E prog k₁ e₁ (bindVal Φ fun v₁ =>
              match evalBinOp op v₀ v₁ with
              | some v' => iprop(|={E}=> Φ (.val v'))
              | none => iprop(|={E}=> False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₀ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ e₁) $$ Hm
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ e₀ (bindVal Φ fun v₀ =>
            wpStep E prog k₁ e₁ (bindVal Φ fun v₁ => iprop(|={E}=> Φ (.val (.pair v₀ v₁))))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₀ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ e₁) $$ Hm
    | .fst e₀ =>
        simp only [wpStep_fst]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .snd e₀ =>
        simp only [wpStep_snd]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .inl e₀ =>
        simp only [wpStep_inl]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .inr e₀ =>
        simp only [wpStep_inr]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ e₀ (bindVal Φ fun v =>
            match v with
            | .inl v₀ => wpStep E prog k₁ (e_inl.subst x₀ v₀) Φ
            | .inr v₁ => wpStep E prog k₁ (e_inr.subst x₁ v₁) Φ
            | _ => iprop(|={E}=> False)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => iapply (wpStep_mono_cont hk₂ (e_inl.subst x₀ v₀)) $$ Hm
          | inr v₁ => iapply (wpStep_mono_cont hk₂ (e_inr.subst x₁ v₁)) $$ Hm
          | _ => iintro $
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ ec (bindVal Φ fun v =>
            match v with
            | .lit (.bool Bool.true) => wpStep E prog k₁ et Φ
            | .lit (.bool Bool.false) => wpStep E prog k₁ ee Φ
            | _ => iprop(|={E}=> False)) $$ [H]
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
            | _ => iintro $
          | _ => iintro $
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ e₁ (bindVal Φ fun v₁ =>
            wpStep E prog k₁ (e₂.subst x v₁) Φ) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₁) $$ Hm H
        iapply (wpStep_wand hk₂ e₁) $$ [] H'
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₁ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ (e₂.subst x v₁)) $$ Hm
    | .app ef ea =>
        simp only [wpStep_app]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ ef (bindVal Φ fun vf =>
            wpStep E prog k₁ ea (bindVal Φ fun va =>
              match vf with
              | .lam x body => iprop(|={E}=> k₁ (body.subst x va) Φ)
              | _ => iprop(|={E}=> False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ ef) $$ Hm H
        iapply (wpStep_wand hk₂ ef) $$ [] H'
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iintro $
        | val vf =>
          dsimp only [bindVal]
          iintro Hea
          ihave Hea₂ : wpStep E prog k₂ ea (bindVal Φ fun va =>
              match vf with
              | .lam x body => iprop(|={E}=> k₁ (body.subst x va) Φ)
              | _ => iprop(|={E}=> False)) $$ [Hea]
          · iapply (wpStep_mono_cont hk₂ ea) $$ Hm Hea
          iapply (wpStep_wand hk₂ ea) $$ [] Hea₂
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iintro $
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body => iapply fupd_wand_wand; iapply Hm
            | _ => iintro $
    | .call fn args =>
        simp only [wpStep_call]
        iintro #Hm H
        ihave H' : wpStepArgs E prog k₂ args Φ (fun vs =>
            match prog.findFun? fn with
            | some fd =>
                if fd.params.length = vs.length then
                  iprop(|={E}=> k₁ (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ)
                else iprop(|={E}=> False)
            | none => iprop(|={E}=> False)) $$ [H]
        · iapply (wpStepArgs_mono_cont hk₂ args) $$ Hm H
        iapply (wpStepArgs_wand hk₂ args) $$ [] H'
        iintro %o; cases o with
        | none => dsimp only []; iintro $
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => iintro $
          | some fd =>
            dsimp only []; split
            · iapply fupd_wand_wand; iapply Hm
            · iintro $
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ e_init (bindVal Φ fun v_init =>
            wpStep E prog k₁ (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
              match v_step with
              | .inr v_out => iprop(|={E}=> Φ (.val v_out))
              | .inl v_next => iprop(|={E}=> k₁ (.loop (.val v_next) x_acc e_body) Φ)
              | _ => iprop(|={E}=> False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e_init) $$ Hm H
        iapply (wpStep_wand hk₂ e_init) $$ [] H'
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iintro $
        | val v_init =>
          dsimp only [bindVal]
          iintro Hbody₁
          ihave Hbody₂ : wpStep E prog k₂ (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
              match v_step with
              | .inr v_out => iprop(|={E}=> Φ (.val v_out))
              | .inl v_next => iprop(|={E}=> k₁ (.loop (.val v_next) x_acc e_body) Φ)
              | _ => iprop(|={E}=> False)) $$ [Hbody₁]
          · iapply (wpStep_mono_cont hk₂ (e_body.subst x_acc v_init)) $$ Hm Hbody₁
          iapply (wpStep_wand hk₂ (e_body.subst x_acc v_init)) $$ [] Hbody₂
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iintro $
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => iintro $
            | inl v_next => iapply fupd_wand_wand; iapply Hm
            | _ => iintro $
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_mono_cont {E : CoPset} {prog : Prog} {k₁ k₂ : Cont GF}
      (hk₂ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
      (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗
        wpStepArgs E prog k₁ es Φ_panic K_vals -∗ wpStepArgs E prog k₂ es Φ_panic K_vals := by
    match es with
    | [] => simp only [wpStepArgs_nil]; iintro _ $
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro #Hm H
        ihave H' : wpStep E prog k₂ e (bindVal Φ_panic fun v =>
            wpStepArgs E prog k₁ rest Φ_panic fun vs => K_vals (v :: vs)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e) $$ Hm H
        iapply (wpStep_wand hk₂ e) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v => dsimp only [bindVal]; iapply (wpStepArgs_mono_cont hk₂ rest) $$ Hm
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

private theorem bindVal_mono {Φ₁ Φ₂ : Post GF} {f₁ f₂ : Val → IProp GF}
    (hΦ : Φ₁ .panic ⊢ Φ₂ .panic) (hf : ∀ v, f₁ v ⊢ f₂ v) (r : RtVal) :
    bindVal Φ₁ f₁ r ⊢ bindVal Φ₂ f₂ r := by
  cases r with
  | panic => exact hΦ
  | val v => exact hf v

theorem wpStep_mono_post {E : CoPset} {prog : Prog} {k : Cont GF}
    (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
    (e : Expr) {Φ₁ Φ₂ : Post GF} (hΦ : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpStep E prog k e Φ₁ ⊢ wpStep E prog k e Φ₂ := by
  iintro H; iapply (wpStep_wand hk e) $$ [] H; iintro %r Hr; exact hΦ r

theorem wpStepArgs_mono_post {E : CoPset} {prog : Prog} {k : Cont GF}
    (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
    (es : List Expr) {Φ₁ Φ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hΦ : Φ₁ .panic ⊢ Φ₂ .panic) (hK : ∀ vs, K₁ vs ⊢ K₂ vs) :
    wpStepArgs E prog k es Φ₁ K₁ ⊢ wpStepArgs E prog k es Φ₂ K₂ := by
  iintro H; iapply (wpStepArgs_wand hk es) $$ [] H
  iintro %o; cases o with
  | none => dsimp only []; iintro Hr; exact hΦ
  | some vs => dsimp only []; iintro Hvs; exact hK vs

private theorem cont_wand_of_wand_fupd {E : CoPset} {k : Cont GF}
    (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
    (e : Expr) (Φ₁ Φ₂ : Post GF) :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂ := by
  iintro Hw Hk
  iapply (hk e Φ₁ Φ₂) $$ [Hw] Hk
  iintro %r Hr
  ihave H₂ := Hw $$ %r Hr
  exact fupd_intro

mutual
  theorem wpStep_mask_mono_same {E₁ E₂ : CoPset} {prog : Prog} {k : Cont GF}
      (hE : E₁ ⊆ E₂)
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ : Post GF) :
      wpStep E₁ prog k e Φ ⊢ wpStep E₂ prog k e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_var]; exact fupd_mask_mono hE
    | .unop op e₀ =>
        simp only [wpStep_unop]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases evalUnOp op v <;> exact fupd_mask_mono hE
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v₀ => ?_))
        refine (wpStep_mask_mono_same hE hk e₁ _).trans
          (wpStep_mono_post hk e₁ (bindVal_mono .rfl fun v₁ => ?_))
        cases evalBinOp op v₀ v₁ <;> exact fupd_mask_mono hE
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v₀ => ?_))
        exact (wpStep_mask_mono_same hE hk e₁ _).trans
          (wpStep_mono_post hk e₁ (bindVal_mono .rfl fun _ => fupd_mask_mono hE))
    | .fst e₀ =>
        simp only [wpStep_fst]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases v <;> exact fupd_mask_mono hE
    | .snd e₀ =>
        simp only [wpStep_snd]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases v <;> exact fupd_mask_mono hE
    | .inl e₀ =>
        simp only [wpStep_inl]
        exact (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun _ => fupd_mask_mono hE))
    | .inr e₀ =>
        simp only [wpStep_inr]
        exact (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun _ => fupd_mask_mono hE))
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases v with
        | inl v₀ => exact wpStep_mask_mono_same hE hk (e_inl.subst x₀ v₀) Φ
        | inr v₁ => exact wpStep_mask_mono_same hE hk (e_inr.subst x₁ v₁) Φ
        | _ => exact fupd_mask_mono hE
    | .ite ec et ee =>
        simp only [wpStep_ite]
        refine (wpStep_mask_mono_same hE hk ec _).trans
          (wpStep_mono_post hk ec (bindVal_mono .rfl fun v => ?_))
        cases v with
        | lit l =>
          cases l with
          | bool b =>
            cases b with
            | true => exact wpStep_mask_mono_same hE hk et Φ
            | false => exact wpStep_mask_mono_same hE hk ee Φ
          | _ => exact fupd_mask_mono hE
        | _ => exact fupd_mask_mono hE
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        exact (wpStep_mask_mono_same hE hk e₁ _).trans
          (wpStep_mono_post hk e₁
            (bindVal_mono .rfl fun v₁ => wpStep_mask_mono_same hE hk (e₂.subst x v₁) Φ))
    | .app ef ea =>
        simp only [wpStep_app]
        refine (wpStep_mask_mono_same hE hk ef _).trans
          (wpStep_mono_post hk ef (bindVal_mono .rfl fun vf => ?_))
        refine (wpStep_mask_mono_same hE hk ea _).trans
          (wpStep_mono_post hk ea (bindVal_mono .rfl fun va => ?_))
        cases vf <;> exact fupd_mask_mono hE
    | .call fn args =>
        simp only [wpStep_call]
        refine (wpStepArgs_mask_mono_same hE hk args _ _).trans
          (wpStepArgs_mono_post hk args .rfl fun vs => ?_)
        cases prog.findFun? fn with
        | none => exact fupd_mask_mono hE
        | some fd =>
          by_cases hlen : fd.params.length = vs.length <;>
            simp only [hlen, ↓reduceIte] <;> exact fupd_mask_mono hE
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        refine (wpStep_mask_mono_same hE hk e_init _).trans
          (wpStep_mono_post hk e_init (bindVal_mono .rfl fun v_init => ?_))
        refine (wpStep_mask_mono_same hE hk (e_body.subst x_acc v_init) _).trans
          (wpStep_mono_post hk (e_body.subst x_acc v_init) (bindVal_mono .rfl fun v_step => ?_))
        cases v_step <;> exact fupd_mask_mono hE
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_mask_mono_same {E₁ E₂ : CoPset} {prog : Prog} {k : Cont GF}
      (hE : E₁ ⊆ E₂)
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      wpStepArgs E₁ prog k es Φ_panic K_vals ⊢ wpStepArgs E₂ prog k es Φ_panic K_vals := by
    match es with
    | [] => simp only [wpStepArgs_nil]; exact fupd_mask_mono hE
    | e :: rest =>
        simp only [wpStepArgs_cons]
        exact (wpStep_mask_mono_same hE hk e _).trans
          (wpStep_mono_post hk e
            (bindVal_mono .rfl fun _ => wpStepArgs_mask_mono_same hE hk rest _ _))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- Combined mask (`E₁ ⊆ E₂`) and continuation (`k₁ → k₂`) monotonicity of `wpStep`. -/
theorem wpStep_mask_mono {E₁ E₂ : CoPset} {prog : Prog} {k₁ k₂ : Cont GF}
    (hE : E₁ ⊆ E₂)
    (hk₂ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E₂}=∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
    (e : Expr) (Φ : Post GF) :
    ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗ wpStep E₁ prog k₁ e Φ -∗ wpStep E₂ prog k₂ e Φ := by
  iintro #Hm H₁
  ihave H₂ : wpStep E₁ prog k₂ e Φ $$ [H₁]
  · iapply (wpStep_mono_cont (cont_wand_of_wand_fupd hk₂) e Φ) $$ Hm H₁
  exact sep_elim_right.trans (wpStep_mask_mono_same hE (cont_wand_of_wand_fupd hk₂) e Φ)

end WpStepProperties

/-! ## 3. Greatest Fixed Point Definition of `wp` and `wpArgs` -/

section FixpointDef

instance instOFEVal : OFE Val := OFE.ofDiscrete _
instance instOFEExpr : OFE Expr := OFE.ofDiscrete _
instance instOFERtVal : OFE RtVal := OFE.ofDiscrete _

/-- Argument pair `(e, Φ)` for the greatest-fixpoint functional. -/
abbrev WpArgs (GF : BundledGFunctors) := Expr × Post GF

/-- Coyoneda continuation wrapper baking fancy-update postcondition monotonicity (`wand_fupd`)
    into recursive calls so `wpPre` is a `BIMonoPred` despite nested continuations. -/
@[implicit_reducible]
def callK {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (X : WpArgs GF → IProp GF) : Cont GF :=
  fun e Φ => iprop(∃ Ψ : Post GF, X (e, Ψ) ∗ (∀ r, Ψ r ={E}=∗ Φ r))

section CallKLemmas

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem callK_ne₂ {E : CoPset} {n : Nat} {X₁ X₂ : WpArgs GF → IProp GF}
    (hX : ∀ a, X₁ a ≡{n}≡ X₂ a)
    (e : Expr) {Φ₁ Φ₂ : Post GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
    callK E X₁ e Φ₁ ≡{n}≡ callK E X₂ e Φ₂ := by
  refine exists_ne fun Ψ => sep_ne.ne (hX (e, Ψ)) ?_
  exact forall_ne fun r => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΦ r))

theorem callK_ne {E : CoPset} (X : WpArgs GF → IProp GF)
    (e : Expr) {n : Nat} {Φ₁ Φ₂ : Post GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
    callK E X e Φ₁ ≡{n}≡ callK E X e Φ₂ :=
  callK_ne₂ (fun _ => .rfl) e hΦ

theorem callK_wand_fupd {E : CoPset} (X : WpArgs GF → IProp GF)
    (e : Expr) (Φ₁ Φ₂ : Post GF) :
    ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ callK E X e Φ₁ -∗ callK E X e Φ₂ := by
  dsimp only [callK]
  iintro Hw ⟨%Ψ, HX, HΨ⟩
  iexists Ψ; iframe HX
  iintro %r Hr
  iapply fupd_wand_fupd_wand $$ [Hw] [HΨ Hr]
  · iapply Hw
  · iapply HΨ $$ Hr

theorem callK_wand {E : CoPset} (X : WpArgs GF → IProp GF)
    (e : Expr) (Φ₁ Φ₂ : Post GF) :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ callK E X e Φ₁ -∗ callK E X e Φ₂ :=
  cont_wand_of_wand_fupd (callK_wand_fupd X) e Φ₁ Φ₂

theorem callK_mono {E : CoPset} {X Y : WpArgs GF → IProp GF} :
    ⊢ □ (∀ a, X a -∗ Y a) -∗ ∀ e Φ, callK E X e Φ -∗ callK E Y e Φ := by
  dsimp only [callK]
  iintro #HXY %e %Φ ⟨%Ψ, HX, HΨ⟩
  iexists Ψ
  isplitl [HX]
  · iapply HXY $$ HX
  · iexact HΨ

theorem callK_mask_mono {E₁ E₂ : CoPset} (hE : E₁ ⊆ E₂)
    (X : WpArgs GF → IProp GF) (e : Expr) (Φ : Post GF) :
    callK E₁ X e Φ ⊢ callK E₂ X e Φ := by
  dsimp only [callK]
  iintro ⟨%Ψ, HX, HΨ⟩
  iexists Ψ; iframe HX
  iintro %r Hr
  ihave H₁ := HΨ $$ %r Hr
  exact fupd_mask_mono hE

end CallKLemmas

/-- Pre-fixpoint functor for `HLLC`'s syntactic weakest precondition in `IProp GF`. -/
@[implicit_reducible]
def wpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (X : WpArgs GF → IProp GF) : WpArgs GF → IProp GF
  | (e, Φ) => wpStep E prog (callK E X) e Φ

instance instNonExpansiveWpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) : OFE.NonExpansive (wpPre (GF := GF) E prog) where
  ne {_ _ _} hX := fun ⟨e, _⟩ =>
    wpStep_ne (fun e' {_ _} hΨ => callK_ne₂ hX e' hΨ) e (fun _ => .rfl)

instance instBIMonoPredWpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) : BIMonoPred (wpPre (GF := GF) E prog) where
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

/-- **Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC` in `IProp GF`**,
    supporting non-mask-changing fancy updates `|={E}=>` before and after every step. -/
def wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (e : Expr) (Φ : Post GF) : IProp GF :=
  bi_greatest_fixpoint (wpPre E prog) (e, Φ)

/-- `wp E prog e` is non-expansive in its postcondition `Φ : Post GF`. -/
instance instNonExpansiveWp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (e : Expr) : OFE.NonExpansive (wp (GF := GF) E prog e) where
  ne {_ _ _} hΦ :=
    (inferInstance : OFE.NonExpansive (bi_greatest_fixpoint (wpPre (GF := GF) E prog))).ne ⟨rfl, hΦ⟩

/-- Left-to-right argument-list weakest precondition accompanying `wp`. -/
def wpArgs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (es : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) : IProp GF :=
  wpStepArgs E prog (wp E prog) es Φ_panic K_vals

theorem wpArgs_ne {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} (es : List Expr)
    {n : Nat} {Φ₁ Φ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hK : ∀ vs, K₁ vs ≡{n}≡ K₂ vs) :
    wpArgs E prog es Φ₁ K₁ ≡{n}≡ wpArgs E prog es Φ₂ K₂ :=
  wpStepArgs_ne (fun e' {_ _} hΨ => (instNonExpansiveWp E prog e').ne hΨ) es hΦ hK

instance fromAssumption_greatest_fixpoint_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} {e : Expr} {Φ : Post GF} (p : Bool) :
    FromAssumption p .in (bi_greatest_fixpoint (wpPre E prog) (e, Φ)) (wp E prog e Φ) where
  from_assumption := intuitionisticallyIf_elim

instance intoWand_greatest_fixpoint_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} {e : Expr} {Φ : Post GF}
    (p q : Bool) (P P' : IProp GF) [h : FromAssumption q (WandMode.matching .result).argIO P P'] :
    IntoWand p q iprop(P' -∗ bi_greatest_fixpoint (wpPre E prog) (e, Φ))
      (WandMode.matching .result) P (wp E prog e Φ) where
  into_wand :=
    intuitionisticallyIf_elim.trans <|
      wand_intro <| (sep_mono_right h.from_assumption).trans wand_elim_left

/-- Notations `HLLC_WP[prog] e @ E {{ r, Q }}`, `HLLC_WP[prog] e @ E {{ Φ }}`,
    `HLLC_WP[prog] e {{ r, Q }}`, and `HLLC_WP[prog] e {{ Φ }}` (mask defaults to `⊤`). -/
scoped syntax "HLLC_WP[" term "] " term:max " @ " term " {{ " ident ", " term " }}" : term
scoped syntax "HLLC_WP[" term "] " term:max " @ " term " {{ " term " }}" : term
scoped syntax "HLLC_WP[" term "] " term:max " {{ " ident ", " term " }}" : term
scoped syntax "HLLC_WP[" term "] " term:max " {{ " term " }}" : term

macro_rules
  | `(HLLC_WP[$prog] $e @ $E {{ $r:ident, $Q }}) => ``(wp $E $prog $e (fun $r => iprop($Q)))
  | `(HLLC_WP[$prog] $e @ $E {{ $Φ }}) => ``(wp $E $prog $e $Φ)
  | `(HLLC_WP[$prog] $e {{ $r:ident, $Q }}) => ``(wp ⊤ $prog $e (fun $r => iprop($Q)))
  | `(HLLC_WP[$prog] $e {{ $Φ }}) => ``(wp ⊤ $prog $e $Φ)

/-! ## 4. Core Structural Rules, `fupd` Absorption, Mask Monotonicity, and ProofMode Instances -/

section StructuralRules

section SameMask

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- Unfolding `wp` once to `wpStep E prog (callK E ...)`. -/
theorem wp_unfold_callK (e : Expr) (Φ : Post GF) :
    wp E prog e Φ = wpStep E prog (callK E (fun a => wp E prog a.1 a.2)) e Φ :=
  greatest_fixpoint_unfold (F := wpPre E prog) (x := (e, Φ))

/-- **`WP-wand-fupd`**: postcondition weakening with fancy update `Φ₁ r ={E}=∗ Φ₂ r`. -/
theorem wp_wand_fupd {e : Expr} {Φ₁ Φ₂ : Post GF} :
    ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wp E prog e Φ₁ -∗ wp E prog e Φ₂ := by
  rw [wp_unfold_callK e Φ₁, wp_unfold_callK e Φ₂]
  exact wpStep_wand_fupd (callK_wand_fupd _) e Φ₁ Φ₂

/-- **`WP-wand`**: postcondition weakening via a separating magic wand. -/
theorem wp_wand {e : Expr} {Φ₁ Φ₂ : Post GF} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp E prog e Φ₁ -∗ wp E prog e Φ₂ :=
  cont_wand_of_wand_fupd (fun _ _ _ => wp_wand_fupd) e Φ₁ Φ₂

/-- Swapped **`WP-wand`** (`wp` first, wand second), matching Iris's `wp_wand`. -/
theorem wp_wand' {e : Expr} {Φ₁ Φ₂ : Post GF} :
    wp E prog e Φ₁ ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp E prog e Φ₂ := by
  iintro Hwp Hw
  iapply wp_wand $$ Hw Hwp

/-- Swapped **`WP-wand-fupd`** (`wp` first, wand second). -/
theorem wp_wand_fupd' {e : Expr} {Φ₁ Φ₂ : Post GF} :
    wp E prog e Φ₁ ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wp E prog e Φ₂ := by
  iintro Hwp Hw
  iapply wp_wand_fupd $$ Hw Hwp

/-- Meta-level postcondition monotonicity of `wp`. -/
theorem wp_mono {e : Expr} {Φ₁ Φ₂ : Post GF} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wp E prog e Φ₁ ⊢ wp E prog e Φ₂ := by
  iintro Hwp
  iapply wp_wand $$ [] Hwp
  iintro %r Hr
  exact h r

/-- Meta-level fancy-update postcondition monotonicity of `wp`. -/
theorem wp_mono_fupd {e : Expr} {Φ₁ Φ₂ : Post GF} (h : ∀ r, Φ₁ r ⊢ |={E}=> Φ₂ r) :
    wp E prog e Φ₁ ⊢ wp E prog e Φ₂ := by
  iintro Hwp
  iapply wp_wand_fupd $$ [] Hwp
  iintro %r Hr
  exact h r

/-- **`WP-frame-l`**: framing a spatial resource `P` on the left. -/
theorem wp_frame_l {P : IProp GF} {e : Expr} {Φ : Post GF} :
    P ∗ wp E prog e Φ ⊢ wp E prog e (fun r => iprop(P ∗ Φ r)) := by
  iintro ⟨HP, Hwp⟩
  iapply wp_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HP HΦ

/-- **`WP-frame-r`**: framing a spatial resource `P` on the right. -/
theorem wp_frame_r {P : IProp GF} {e : Expr} {Φ : Post GF} :
    wp E prog e Φ ∗ P ⊢ wp E prog e (fun r => iprop(Φ r ∗ P)) := by
  iintro ⟨Hwp, HP⟩
  iapply wp_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HΦ HP

/-- Because `wp` satisfies `wp_wand_fupd`, the Coyoneda wrapper `callK E` collapses to `wp E`. -/
theorem callK_wp_eq :
    callK (GF := GF) E (fun a => wp E prog a.1 a.2) = wp E prog := by
  funext e Φ
  apply BIBase.BiEntails.to_eq
  constructor
  · dsimp only [callK]
    iintro ⟨%Ψ, Hwp, Hw⟩
    iapply wp_wand_fupd $$ Hw Hwp
  · dsimp only [callK]
    iintro Hwp
    iexists Φ; iframe Hwp
    iintro %_ Hr
    exact fupd_intro

/-- **Master Fixed-Point Equation**: `wp E prog` is an exact fixed point of `wpStep E prog`. -/
theorem wp_eq_wpStep (e : Expr) (Φ : Post GF) :
    wp E prog e Φ = wpStep E prog (wp E prog) e Φ := by
  rw [wp_unfold_callK, callK_wp_eq]

/-- **Fancy-Update Absorption Before `wp`**: `(|={E}=> wp E prog e Φ) = wp E prog e Φ`. -/
@[simp] theorem fupd_wp (e : Expr) (Φ : Post GF) :
    iprop(|={E}=> wp E prog e Φ) = wp E prog e Φ := by
  rw [wp_eq_wpStep, fupd_wpStep]

/-- **Fancy-Update Absorption Before `wpArgs`**: `(|={E}=> wpArgs E prog es Φ K) = wpArgs E prog es Φ K`. -/
@[simp] theorem fupd_wpArgs (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    iprop(|={E}=> wpArgs E prog es Φ_panic K_vals) = wpArgs E prog es Φ_panic K_vals :=
  fupd_wpStepArgs es Φ_panic K_vals

/-- **Postcondition Congruence Modulo `|={E}=>`**: if `(|={E}=> Φ₁ r) = (|={E}=> Φ₂ r)` for all `r`,
    then `wp E prog e Φ₁ = wp E prog e Φ₂`. -/
theorem wp_congr_fupd {e : Expr} {Φ₁ Φ₂ : Post GF}
    (hΦ : ∀ r, iprop(|={E}=> Φ₁ r) = iprop(|={E}=> Φ₂ r)) :
    wp E prog e Φ₁ = wp E prog e Φ₂ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · exact wp_mono_fupd fun r => by rw [← hΦ r]; exact fupd_intro
  · exact wp_mono_fupd fun r => by rw [hΦ r]; exact fupd_intro

/-- **Fancy-Update Absorption in Postcondition**: `wp E prog e (fun r => |={E}=> Φ r) = wp E prog e Φ`. -/
@[simp] theorem wp_fupd (e : Expr) (Φ : Post GF) :
    wp E prog e (fun r => iprop(|={E}=> Φ r)) = wp E prog e Φ :=
  wp_congr_fupd fun _ => fupd_idem_eq

/-- ProofMode `Frame` instance so `iframe` frames directly into `wp E prog e Φ`. -/
instance frameWp {p : Bool} {R : IProp GF} {e : Expr} {Φ Ψ : Post GF}
    [H : ∀ r, FrameInstantiateExistDisabled p R (Φ r) (Ψ r)] :
    Frame p R (wp E prog e Φ) (wp E prog e Ψ) where
  frame :=
    wp_frame_l.trans (wp_mono fun r => (H r).frame_instantiatiate_exist_disabled.frame)

/-- ProofMode `ElimModal` instance so `imod` eliminates `|={E}=> P` directly into `wp E prog e Φ`. -/
instance (priority := default + 10) elimModalFupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|={E}=> P) P (wp E prog e Φ) (wp E prog e Φ) where
  elim_modal _ := by
    calc
      iprop(□?p (|={E}=> P) ∗ (P -∗ wp E prog e Φ))
        ⊢ (|={E}=> P) ∗ (P -∗ wp E prog e Φ) := sep_mono_left intuitionisticallyIf_elim
      _ ⊢ |={E}=> wp E prog e Φ := fupd_wand_right
      _ ⊢ wp E prog e Φ := by rw [fupd_wp]

/-- ProofMode `ElimModal` instance eliminating basic updates `|==> P` into `wp E prog e Φ`. -/
instance (priority := default + 10) elimModalBupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|==> P) P (wp E prog e Φ) (wp E prog e Φ) where
  elim_modal _ :=
    (sep_mono_left (intuitionisticallyIf_mono (BIUpdateFUpdate.fupd_of_bupd (E := E)))).trans
      ((elimModalFupdWp (io := io)).elim_modal trivial)

/-- ProofMode `AddModal` instance for `wp E prog e Φ` (used by `ispecialize` subgoals). -/
instance addModalFupdWp {P : IProp GF} {e : Expr} {Φ : Post GF} :
    AddModal iprop(|={E}=> P) P (wp E prog e Φ) where
  add_modal := by
    refine fupd_wand_right.trans ?_
    rw [fupd_wp]

/-- ProofMode `IsExcept0` instance on `wp E prog e Φ` (strips `◇` / timeless `▷`). -/
instance isExcept0Wp {e : Expr} {Φ : Post GF} :
    IsExcept0 (wp E prog e Φ) where
  is_except0 := by
    calc
      iprop(◇ wp E prog e Φ)
        ⊢ ◇ |={E}=> wp E prog e Φ := except0_mono fupd_intro
      _ ⊢ |={E}=> wp E prog e Φ := BIFUpdate.except0
      _ ⊢ wp E prog e Φ := by rw [fupd_wp]

/-- ProofMode `ElimAcc` instance on `wp E prog e Φ` for opening non-mask-changing accessors. -/
instance elimAccWp {X : Type _} (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {e : Expr} {Φ : Post GF} :
    ElimAcc True (fupd E E) (fupd E E) α β γ (wp E prog e Φ)
      (fun x => wp E prog e (fun r => iprop(|={E}=> β x ∗ (γ x -∗? Φ r)))) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    rw [← wp_fupd (E := E) (prog := prog) e Φ]
    iapply wp_wand' $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %r >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases γ x with
      | none => iexact HΦ
      | some R => iapply HΦ $$ Hclose

end SameMask

section MaskMono

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {prog : Prog}

/-- **Mask Monotonicity of `wp`**: if `E₁ ⊆ E₂`, then `wp E₁ prog e Φ ⊢ wp E₂ prog e Φ`. -/
theorem wp_mask_mono {E₁ E₂ : CoPset} {e : Expr} {Φ : Post GF} (hE : E₁ ⊆ E₂) :
    wp E₁ prog e Φ ⊢ wp E₂ prog e Φ := by
  dsimp only [wp]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono (wpPre E₁ prog) (wpPre E₂ prog)) $$ [] %(e, Φ) Hwp
  iintro !> %X %a Hpre
  rcases a with ⟨e', Φ'⟩
  dsimp only [wpPre]
  iapply (wpStep_mask_mono hE (callK_wand_fupd X) e' Φ') $$ [] Hpre
  iintro !> %e'' %Ψ Hk
  exact callK_mask_mono hE X e'' Ψ

/-- Lift a specification `⊢ wp E₁ prog e Ψ` to mask `E₂` when `E₁ ⊆ E₂`. -/
theorem wp_spec_mask_mono {E₁ E₂ : CoPset} {e : Expr} {Ψ : Post GF}
    (hE : E₁ ⊆ E₂) (h : ⊢ wp E₁ prog e Ψ) : ⊢ wp E₂ prog e Ψ :=
  h.trans (wp_mask_mono hE)

end MaskMono

end StructuralRules

/-! ## 5. Exact Syntactic Unfolding Equations for Every `HLLC.Expr` Constructor -/

section WpUnfold

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

@[simp] theorem wp_val (v : Val) (Φ : Post GF) :
    wp E prog (.val v) Φ = iprop(|={E}=> Φ (.val v)) := by
  rw [wp_eq_wpStep, wpStep_val]

@[simp] theorem wp_lam (x : Var) (body : Expr) (Φ : Post GF) :
    wp E prog (.lam x body) Φ = iprop(|={E}=> Φ (.val (.lam x body))) := by
  rw [wp_eq_wpStep, wpStep_lam]

@[simp] theorem wp_panic (Φ : Post GF) :
    wp E prog .panic Φ = iprop(|={E}=> Φ .panic) := by
  rw [wp_eq_wpStep, wpStep_panic]

@[simp] theorem wp_var (x : Var) (Φ : Post GF) :
    wp E prog (.var x) Φ = iprop(|={E}=> False) := by
  rw [wp_eq_wpStep, wpStep_var]

theorem wp_unop (op : UnOp) (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.unop op e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match evalUnOp op v with
        | some v' => iprop(|={E}=> Φ (.val v'))
        | none => iprop(|={E}=> False)) := by
  rw [wp_eq_wpStep, wpStep_unop, ← wp_eq_wpStep]

@[simp] theorem wp_unop_val {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v')
    (Φ : Post GF) :
    wp E prog (.unop op (.val v)) Φ = iprop(|={E}=> Φ (.val v')) := by
  simp [wp_unop, hop, fupd_idem_eq]

theorem wp_binop (op : BinOp) (e₀ e₁ : Expr) (Φ : Post GF) :
    wp E prog (.binop op e₀ e₁) Φ =
      wp E prog e₀ (bindVal Φ fun v₀ =>
        wp E prog e₁ (bindVal Φ fun v₁ =>
          match evalBinOp op v₀ v₁ with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))) := by
  rw [wp_eq_wpStep, wpStep_binop, ← wp_eq_wpStep]
  congr 1; funext r₀; cases r₀ with
  | panic => rfl
  | val v₀ => simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_binop_val {op : BinOp} {v₀ v₁ v' : Val}
    (hop : evalBinOp op v₀ v₁ = some v') (Φ : Post GF) :
    wp E prog (.binop op (.val v₀) (.val v₁)) Φ = iprop(|={E}=> Φ (.val v')) := by
  simp [wp_binop, hop, fupd_idem_eq]

theorem wp_pair (e₀ e₁ : Expr) (Φ : Post GF) :
    wp E prog (.pair e₀ e₁) Φ =
      wp E prog e₀ (bindVal Φ fun v₀ =>
        wp E prog e₁ (bindVal Φ fun v₁ =>
          iprop(|={E}=> Φ (.val (.pair v₀ v₁))))) := by
  rw [wp_eq_wpStep, wpStep_pair, ← wp_eq_wpStep]
  congr 1; funext r₀; cases r₀ with
  | panic => rfl
  | val v₀ => simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_pair_val (v₀ v₁ : Val) (Φ : Post GF) :
    wp E prog (.pair (.val v₀) (.val v₁)) Φ = iprop(|={E}=> Φ (.val (.pair v₀ v₁))) := by
  simp [wp_pair, fupd_idem_eq]

theorem wp_fst (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.fst e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair v₀ _ => iprop(|={E}=> Φ (.val v₀))
        | _ => iprop(|={E}=> False)) := by
  rw [wp_eq_wpStep, wpStep_fst, ← wp_eq_wpStep]

@[simp] theorem wp_fst_val (v₀ v₁ : Val) (Φ : Post GF) :
    wp E prog (.fst (.val (.pair v₀ v₁))) Φ = iprop(|={E}=> Φ (.val v₀)) := by
  simp [wp_fst, fupd_idem_eq]

theorem wp_snd (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.snd e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair _ v₁ => iprop(|={E}=> Φ (.val v₁))
        | _ => iprop(|={E}=> False)) := by
  rw [wp_eq_wpStep, wpStep_snd, ← wp_eq_wpStep]

@[simp] theorem wp_snd_val (v₀ v₁ : Val) (Φ : Post GF) :
    wp E prog (.snd (.val (.pair v₀ v₁))) Φ = iprop(|={E}=> Φ (.val v₁)) := by
  simp [wp_snd, fupd_idem_eq]

theorem wp_inl (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.inl e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inl v)))) := by
  rw [wp_eq_wpStep, wpStep_inl, ← wp_eq_wpStep]

@[simp] theorem wp_inl_val (v : Val) (Φ : Post GF) :
    wp E prog (.inl (.val v)) Φ = iprop(|={E}=> Φ (.val (.inl v))) := by
  simp [wp_inl, fupd_idem_eq]

theorem wp_inr (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.inr e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inr v)))) := by
  rw [wp_eq_wpStep, wpStep_inr, ← wp_eq_wpStep]

@[simp] theorem wp_inr_val (v : Val) (Φ : Post GF) :
    wp E prog (.inr (.val v)) Φ = iprop(|={E}=> Φ (.val (.inr v))) := by
  simp [wp_inr, fupd_idem_eq]

theorem wp_matchSum (e₀ : Expr) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wp E prog (.matchSum e₀ x₀ e_inl x₁ e_inr) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match v with
        | .inl v₀ => wp E prog (e_inl.subst x₀ v₀) Φ
        | .inr v₁ => wp E prog (e_inr.subst x₁ v₁) Φ
        | _ => iprop(|={E}=> False)) := by
  rw [wp_eq_wpStep, wpStep_matchSum, ← wp_eq_wpStep]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v => cases v <;> simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_matchSum_inl (v₀ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wp E prog (.matchSum (.val (.inl v₀)) x₀ e_inl x₁ e_inr) Φ =
      wp E prog (e_inl.subst x₀ v₀) Φ := by
  simp [wp_matchSum]

@[simp] theorem wp_matchSum_inr (v₁ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wp E prog (.matchSum (.val (.inr v₁)) x₀ e_inl x₁ e_inr) Φ =
      wp E prog (e_inr.subst x₁ v₁) Φ := by
  simp [wp_matchSum]

theorem wp_ite (ec et ee : Expr) (Φ : Post GF) :
    wp E prog (.ite ec et ee) Φ =
      wp E prog ec (bindVal Φ fun v =>
        match v with
        | .lit (.bool Bool.true) => wp E prog et Φ
        | .lit (.bool Bool.false) => wp E prog ee Φ
        | _ => iprop(|={E}=> False)) := by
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

@[simp] theorem wp_ite_true (et ee : Expr) (Φ : Post GF) :
    wp E prog (.ite (.bool Bool.true) et ee) Φ = wp E prog et Φ := by
  simp [wp_ite]

@[simp] theorem wp_ite_false (et ee : Expr) (Φ : Post GF) :
    wp E prog (.ite (.bool Bool.false) et ee) Φ = wp E prog ee Φ := by
  simp [wp_ite]

theorem wp_letIn (x : Var) (e₁ e₂ : Expr) (Φ : Post GF) :
    wp E prog (.letIn x e₁ e₂) Φ =
      wp E prog e₁ (bindVal Φ fun v₁ =>
        wp E prog (e₂.subst x v₁) Φ) := by
  rw [wp_eq_wpStep, wpStep_letIn, ← wp_eq_wpStep]
  congr 1; funext r₁; cases r₁ with
  | panic => rfl
  | val v₁ => simp only [bindVal_val, ← wp_eq_wpStep]

@[simp] theorem wp_letIn_val (x : Var) (v₁ : Val) (e₂ : Expr) (Φ : Post GF) :
    wp E prog (.letIn x (.val v₁) e₂) Φ = wp E prog (e₂.subst x v₁) Φ := by
  simp [wp_letIn]

theorem wp_seq (e₁ e₂ : Expr) (he₂ : e₂.hasVar "_" = Bool.false) (Φ : Post GF) :
    wp E prog (.seq e₁ e₂) Φ =
      wp E prog e₁ (bindVal Φ fun _ => wp E prog e₂ Φ) := by
  have hsub : ∀ v : Val, e₂.subst "_" v = e₂ := fun v =>
    subst_of_hasVar_false "_" v e₂ he₂
  simp [Expr.seq, wp_letIn, hsub]

@[simp] theorem wp_assert_true (Φ : Post GF) :
    wp E prog (.assert_ (.bool Bool.true)) Φ = iprop(|={E}=> Φ .unit) := by
  simp [Expr.assert_]

@[simp] theorem wp_assert_false (Φ : Post GF) :
    wp E prog (.assert_ (.bool Bool.false)) Φ = iprop(|={E}=> Φ .panic) := by
  simp [Expr.assert_]

theorem wp_app (ef ea : Expr) (Φ : Post GF) :
    wp E prog (.app ef ea) Φ =
      wp E prog ef (bindVal Φ fun vf =>
        wp E prog ea (bindVal Φ fun va =>
          match vf with
          | .lam x body => wp E prog (body.subst x va) Φ
          | _ => iprop(|={E}=> False))) := by
  rw [wp_eq_wpStep, wpStep_app, ← wp_eq_wpStep]
  congr 1; funext rf; cases rf with
  | panic => rfl
  | val vf =>
    simp only [bindVal_val, ← wp_eq_wpStep]
    congr 1; funext ra; cases ra with
    | panic => rfl
    | val va => cases vf <;> simp only [bindVal_val, fupd_wp]

@[simp] theorem wp_app_val (x : Var) (body : Expr) (va : Val) (Φ : Post GF) :
    wp E prog (.app (.val (.lam x body)) (.val va)) Φ =
      wp E prog (body.subst x va) Φ := by
  simp [wp_app]

@[simp] theorem wpArgs_nil (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog [] Φ_panic K_vals = iprop(|={E}=> K_vals []) := by
  simp [wpArgs]

@[simp] theorem wpArgs_cons (e : Expr) (rest : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog (e :: rest) Φ_panic K_vals =
      wp E prog e (bindVal Φ_panic fun v =>
        wpArgs E prog rest Φ_panic fun vs => K_vals (v :: vs)) := by
  dsimp only [wpArgs]
  rw [wpStepArgs_cons, ← wp_eq_wpStep]

@[simp] theorem wpArgs_valExprs (vs : List Val)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog (EctxItem.valExprs vs) Φ_panic K_vals = iprop(|={E}=> K_vals vs) := by
  simp [wpArgs]

theorem wpArgs_append (es₁ es₂ : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog (es₁ ++ es₂) Φ_panic K_vals =
      wpArgs E prog es₁ Φ_panic (fun vs₁ =>
        wpArgs E prog es₂ Φ_panic (fun vs₂ => K_vals (vs₁ ++ vs₂))) := by
  induction es₁ generalizing K_vals with
  | nil =>
      simp only [List.nil_append, wpArgs_nil, fupd_wpArgs]
  | cons e rest ih =>
      simp only [List.cons_append, wpArgs_cons]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => simp only [bindVal_val, ih]

theorem wp_call (fn : FunName) (args : List Expr) (Φ : Post GF) :
    wp E prog (.call fn args) Φ =
      wpArgs E prog args Φ (fun vs =>
        match prog.findFun? fn with
        | some fd =>
            if fd.params.length = vs.length then
              wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ
            else
              iprop(|={E}=> False)
        | none => iprop(|={E}=> False)) := by
  rw [wp_eq_wpStep, wpStep_call]
  dsimp only [wpArgs]
  congr 1; funext vs
  cases prog.findFun? fn with
  | none => rfl
  | some fd => by_cases hlen : fd.params.length = vs.length <;> simp only [hlen, ↓reduceIte, fupd_wp]

theorem wp_call_vals {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Φ : Post GF) :
    wp E prog (.call fn (EctxItem.valExprs vs)) Φ =
      wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ := by
  simp [wp_call, hfind, hlen]

theorem wp_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wp E prog (.loop e_init x_acc e_body) Φ =
      wp E prog e_init (bindVal Φ fun v_init =>
        wp E prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
          match v_step with
          | .inr v_out => iprop(|={E}=> Φ (.val v_out))
          | .inl v_next => wp E prog (.loop (.val v_next) x_acc e_body) Φ
          | _ => iprop(|={E}=> False))) := by
  rw [wp_eq_wpStep, wpStep_loop, ← wp_eq_wpStep]
  congr 1; funext r_init; cases r_init with
  | panic => rfl
  | val v_init =>
    simp only [bindVal_val, ← wp_eq_wpStep]
    congr 1; funext r_step; cases r_step with
    | panic => rfl
    | val v_step => cases v_step <;> simp only [bindVal_val, fupd_wp]

theorem wp_loop_val (v_init : Val) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wp E prog (.loop (.val v_init) x_acc e_body) Φ =
      wp E prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Φ (.val v_out))
        | .inl v_next => wp E prog (.loop (.val v_next) x_acc e_body) Φ
        | _ => iprop(|={E}=> False)) := by
  rw [wp_loop, wp_val, bindVal_val, fupd_wp]

end WpUnfold

/-! ## 6. `WP-bind` and Panic Bubbling Across Evaluation Contexts -/

section WpBind

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- **`WP-bind` for a single `EctxItem`** (holds as an exact equality `=`!). -/
theorem wp_bind_fillItem (Ki : EctxItem) (e : Expr) (Φ : Post GF) :
    wp E prog (Ki.fillItem e) Φ =
      wp E prog e (bindVal Φ fun v => wp E prog (Ki.fillItem (.val v)) Φ) := by
  cases Ki with
  | unop op =>
      simp only [EctxItem.fillItem, wp_unop, wp_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases h : evalUnOp op v <;> simp only [bindVal_val, h, fupd_idem_eq]
  | binopL op e₁ =>
      simp only [EctxItem.fillItem, wp_binop, wp_val, bindVal_val, fupd_wp]
  | binopR op v₀ =>
      simp only [EctxItem.fillItem, wp_binop, wp_val, bindVal_val, fupd_wp]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v₁ => cases h : evalBinOp op v₀ v₁ <;> simp only [bindVal_val, h, fupd_idem_eq]
  | pairL e₁ =>
      simp only [EctxItem.fillItem, wp_pair, wp_val, bindVal_val, fupd_wp]
  | pairR v₀ =>
      simp only [EctxItem.fillItem, wp_pair, wp_val, bindVal_val, fupd_wp, fupd_idem_eq]
  | fst =>
      simp only [EctxItem.fillItem, wp_fst, wp_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases v <;> simp only [bindVal_val, fupd_idem_eq]
  | snd =>
      simp only [EctxItem.fillItem, wp_snd, wp_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases v <;> simp only [bindVal_val, fupd_idem_eq]
  | inl =>
      simp only [EctxItem.fillItem, wp_inl, wp_val, bindVal_val, fupd_idem_eq]
  | inr =>
      simp only [EctxItem.fillItem, wp_inr, wp_val, bindVal_val, fupd_idem_eq]
  | matchSum x₀ e₀ x₁ e₁ =>
      simp only [EctxItem.fillItem, wp_matchSum, wp_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases v <;> simp only [bindVal_val, fupd_wp, fupd_idem_eq]
  | ite et ee =>
      simp only [EctxItem.fillItem, wp_ite, wp_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v =>
        cases v with
        | lit l =>
          cases l with
          | bool b => cases b <;> simp only [bindVal_val, fupd_wp]
          | _ => simp only [bindVal_val, fupd_idem_eq]
        | _ => simp only [bindVal_val, fupd_idem_eq]
  | letIn x e₂ =>
      simp only [EctxItem.fillItem, wp_letIn, wp_val, bindVal_val, fupd_wp]
  | appL ea =>
      simp only [EctxItem.fillItem, wp_app, wp_val, bindVal_val, fupd_wp]
  | appR vf =>
      simp only [EctxItem.fillItem, wp_app, wp_val, bindVal_val, fupd_wp]
      congr 1; funext r; cases r with
      | panic => rfl
      | val va => cases vf <;> simp only [bindVal_val, fupd_wp, fupd_idem_eq]
  | callArg fn before after =>
      simp only [EctxItem.fillItem, wp_call, wpArgs_append, wpArgs_valExprs,
        wpArgs_cons, wp_val, bindVal_val, fupd_wp, fupd_wpArgs]
  | loopInit x_acc e_body =>
      dsimp only [EctxItem.fillItem]
      rw [wp_loop]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => dsimp only [bindVal]; rw [wp_loop_val]

/-- **`WP-bind` for arbitrary multi-frame evaluation contexts `K : Ectx`** (as equality `=`). -/
theorem wp_bind_eq (K : Ectx) (e : Expr) (Φ : Post GF) :
    wp E prog (K.fill e) Φ =
      wp E prog e (bindVal Φ fun v => wp E prog (K.fill (.val v)) Φ) := by
  induction K generalizing e with
  | nil =>
    simp only [Ectx.fill_nil, wp_val]
    refine (wp_congr_fupd fun r => ?_).symm
    cases r <;> simp [fupd_idem_eq]
  | cons Ki rest ih =>
    rw [Ectx.fill_cons, ih, wp_bind_fillItem]
    congr 1; funext r; cases r with
    | panic => rfl
    | val v => dsimp only [bindVal, Ectx.fill_cons]; exact (ih (Ki.fillItem (.val v))).symm

/-- **`WP-bind` bi-entailment** matching Iris's `BindAbstractWP.wp_bind`. -/
theorem wp_bind (K : Ectx) (e : Expr) (Φ : Post GF) :
    wp E prog e (bindVal Φ fun v => wp E prog (K.fill (.val v)) Φ) ⊣⊢
      wp E prog (K.fill e) Φ :=
  BI.equiv_iff.mp (wp_bind_eq K e Φ).symm

/-- Panic immediately bubbles out of any single evaluation context item `Ki`. -/
@[simp] theorem wp_fillItem_panic (Ki : EctxItem) (Φ : Post GF) :
    wp E prog (Ki.fillItem .panic) Φ = iprop(|={E}=> Φ .panic) := by
  rw [wp_bind_fillItem, wp_panic, bindVal_panic]

/-- Panic immediately bubbles out of any evaluation context `K : Ectx`. -/
@[simp] theorem wp_fill_panic (K : Ectx) (Φ : Post GF) :
    wp E prog (K.fill .panic) Φ = iprop(|={E}=> Φ .panic) := by
  rw [wp_bind_eq, wp_panic, bindVal_panic]

end WpBind

/-! ## 7. Coinduction Rules Without `▷` (Loops & Recursive Functions) -/

section WpCoind

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- **General Indexed Coinduction Principle (`wp_coind_indexed`)**:
    proves `Pre i -∗ wp E prog (target i) (PostSpec i)` simultaneously for a family `i : ι`
    without needing `▷` (later) or `[NonExpansive]` side conditions on `Pre` / `PostSpec`. -/
theorem wp_coind_indexed {ι : Type _}
    (target : ι → Expr) (Pre : ι → IProp GF) (PostSpec : ι → Post GF) :
    ⊢ □ (∀ (rec_k : Cont GF)
          (_ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wp E prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ j Φ, Pre j -∗ (∀ r, PostSpec j r ={E}=∗ Φ r) -∗ rec_k (target j) Φ) -∗
          ∀ i, Pre i -∗ wpStep E prog rec_k (target i) (PostSpec i)) -∗
      ∀ i, Pre i -∗ wp E prog (target i) (PostSpec i) := by
  let Ψ_inv : WpArgs GF → IProp GF := fun (e, Ψ) =>
    iprop(∃ (i : ι) (_ : e = target i), Pre i ∗ (∀ r, PostSpec i r ={E}=∗ Ψ r))
  letI instNeΨ : NonExpansive Ψ_inv := by
    refine ⟨fun {n} ⟨e₁, Ψ₁⟩ ⟨e₂, Ψ₂⟩ ⟨he, hΨ⟩ => ?_⟩
    obtain rfl : e₁ = e₂ := he
    refine exists_ne fun i => exists_ne fun _ => sep_ne.ne .rfl ?_
    exact forall_ne fun r => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ r))
  let pacoF : (WpArgs GF → IProp GF) → (WpArgs GF → IProp GF) :=
    fun X a => iprop(Ψ_inv a ∨ wpPre E prog X a)
  letI instMonoPaco : BIMonoPred pacoF := by
    refine ⟨?_, ?_⟩
    · intro X Y _ _
      iintro #HXY %a ⟨HΨ | HX⟩
      · ileft; iexact HΨ
      · iright
        iapply (mono_pred (F := wpPre E prog) (Φ := X)) $$ HXY HX
    · intro X _
      refine ⟨fun {n} a₁ a₂ ha => ?_⟩
      exact or_ne.ne (instNeΨ.ne ha) ((mono_pred_ne (F := wpPre E prog) (Φ := X)).ne ha)
  let G : WpArgs GF → IProp GF := bi_greatest_fixpoint pacoF
  iintro #Hstep %i₀ HPre₀
  ihave Hpaco : (∀ a, Ψ_inv a -∗ bi_greatest_fixpoint (wpPre E prog) a) $$ []
  · iapply (greatest_fixpoint_paco (wpPre E prog) Ψ_inv)
    iintro !> %a HΨ
    rcases a with ⟨e, Ψ⟩
    icases HΨ with ⟨%i, %he, HPre, Hpost⟩
    subst he
    ihave Hwp_to_G : □ (∀ e' Φ', wp E prog e' Φ' -∗ callK E G e' Φ') $$ []
    · dsimp only [wp, callK, G]
      iintro !> %e' %Φ' Hwp
      iexists Φ'
      isplitl [Hwp]
      · iapply (greatest_fixpoint_strong_mono (wpPre E prog) pacoF) $$ [] %(e', Φ') Hwp
        iintro !> %_ %_ Hpre; iright; iexact Hpre
      · iintro %_; iapply fupd_intro_wand
    icases Hwp_to_G with #Hwp_to_G
    ihave Hrec_G : □ (∀ j Φ', Pre j -∗ (∀ r, PostSpec j r ={E}=∗ Φ' r) -∗ callK E G (target j) Φ') $$ []
    · iintro !> %j %Φ' HPre_j Hpost_j
      dsimp only [callK, G]
      iexists Φ'
      isplitl [HPre_j Hpost_j]
      · iapply (greatest_fixpoint_unfold_mpr pacoF)
        dsimp only [pacoF, Ψ_inv]
        ileft
        iexists j, rfl
        iframe HPre_j Hpost_j
      · iintro %_; iapply fupd_intro_wand
    icases Hrec_G with #Hrec_G
    ihave Hbody : wpStep E prog (callK E G) (target i) (PostSpec i) $$ [HPre]
    · iapply Hstep $$ %(callK E G) %(callK_wand_fupd G) [] [] %i HPre
      · iintro !>; iexact Hwp_to_G
      · iintro !>; iexact Hrec_G
    have hpre :
        wpPre E prog (bi_greatest_fixpoint fun Ψ a => iprop(Ψ_inv a ∨ wpPre E prog Ψ a)) (target i, Ψ) =
          wpStep E prog (callK E G) (target i) Ψ := rfl
    rw [hpre]
    iapply (wpStep_wand_fupd (callK_wand_fupd G) (target i)) $$ [Hpost] Hbody
    iexact Hpost
  dsimp only [wp]
  iapply Hpaco $$ %(target i₀, PostSpec i₀)
  dsimp only [Ψ_inv]
  iexists i₀, rfl
  iframe HPre₀
  iintro %_; iapply fupd_intro_wand

/-- **Loop Invariant Rule (`wp_loop_inv`, no `▷` needed, with `|={E}=>` allowed on branches)**:
    if `Inv v` implies `wp E prog (e_body.subst x_acc v)` re-establishes `|={E}=> Inv v_next` on
    `.inl v_next` and `|={E}=> Φ (.val v_out)` on `.inr v_out` (with `Φ .panic` on `.panic`), then
    `Inv v₀` entails `wp E prog (.loop (.val v₀) x_acc e_body) Φ`. -/
theorem wp_loop_inv (Inv : Val → IProp GF) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    ⊢ □ (∀ v : Val, Inv v -∗
          wp E prog (e_body.subst x_acc v) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => iprop(|={E}=> Φ (.val v_out))
            | .inl v_next => iprop(|={E}=> Inv v_next)
            | _ => iprop(|={E}=> False))) -∗
      ∀ v₀ : Val, Inv v₀ -∗ wp E prog (.loop (.val v₀) x_acc e_body) Φ := by
  iintro #Hbody %v₀ HInv₀
  ihave Hcoind : (∀ v : Val, Inv v -∗ wp E prog (.loop (.val v) x_acc e_body) Φ) $$ []
  · iapply wp_coind_indexed (ι := Val)
      (target := fun v => .loop (.val v) x_acc e_body)
      (Pre := Inv)
      (PostSpec := fun _ => Φ)
    iintro !> %rec_k %hrec_wand #Hlift #Hrec %v HInv
    simp only [wpStep_loop, wpStep_val, bindVal_val, fupd_wpStep]
    ihave Hb : wpStep E prog (wp E prog) (e_body.subst x_acc v) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Φ (.val v_out))
        | .inl v_next => iprop(|={E}=> Inv v_next)
        | _ => iprop(|={E}=> False)) $$ [HInv]
    · rw [← wp_eq_wpStep]
      iapply Hbody $$ %v HInv
    ihave Hb' : wpStep E prog rec_k (e_body.subst x_acc v) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Φ (.val v_out))
        | .inl v_next => iprop(|={E}=> Inv v_next)
        | _ => iprop(|={E}=> False)) $$ [Hb]
    · iapply (wpStep_mono_cont (cont_wand_of_wand_fupd hrec_wand) (e_body.subst x_acc v)) $$ Hlift Hb
    iapply (wpStep_wand_fupd hrec_wand (e_body.subst x_acc v)) $$ [] Hb'
    iintro %r_step; cases r_step with
    | panic => dsimp only [bindVal]; iapply fupd_intro_wand
    | val v_step =>
      dsimp only [bindVal]
      cases v_step with
      | inr v_out => rw [fupd_idem_eq]; iintro H; iexact H
      | inl v_next =>
        rw [fupd_idem_eq]
        iintro HMInv
        iapply fupd_wand_wand $$ [] HMInv
        iintro HInv_next
        iapply Hrec $$ %v_next %Φ HInv_next
        iintro %_; iapply fupd_intro_wand
      | _ => rw [fupd_idem_eq]; iintro H; iexact H
  iapply Hcoind $$ %v₀ HInv₀

/-- **Loop Invariant Rule (`wp_loop_inv'`, direct postcondition branches without explicit `|={E}=>`)**:
    note that `wp_val` already introduces `|={E}=>` when evaluating `.val (.inl v_next)` / `.val (.inr v_out)`. -/
theorem wp_loop_inv' (Inv : Val → IProp GF) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    ⊢ □ (∀ v : Val, Inv v -∗
          wp E prog (e_body.subst x_acc v) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => Φ (.val v_out)
            | .inl v_next => Inv v_next
            | _ => iprop(False))) -∗
      ∀ v₀ : Val, Inv v₀ -∗ wp E prog (.loop (.val v₀) x_acc e_body) Φ := by
  iintro #Hbody %v₀ HInv₀
  iapply wp_loop_inv Inv x_acc e_body Φ $$ [] %v₀ HInv₀
  iintro !> %v HInv
  ihave Hb := Hbody $$ %v HInv
  iapply wp_wand $$ [] Hb
  iintro %r; cases r with
  | panic => dsimp only [bindVal]; iintro H; iexact H
  | val v_step => dsimp only [bindVal]; cases v_step <;> iapply fupd_intro_wand

/-- **Recursive Function Coinduction Rule (`wp_call_coind`, no `▷` needed)**:
    proves `Pre vs -∗ wp E prog (.call fn (valExprs vs)) (PostSpec vs)` for all `vs` of matching
    arity by verifying `fd.body.substMany ...` under a coinductive call assumption `rec_k`. -/
theorem wp_call_coind {fn : FunName} {fd : FunDecl}
    (hfind : prog.findFun? fn = some fd)
    (Pre : List Val → IProp GF) (PostSpec : List Val → Post GF) :
    ⊢ □ (∀ (rec_k : Cont GF)
          (_ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wp E prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ (vs : List Val) (_ : fd.params.length = vs.length) (Φ : Post GF),
              Pre vs -∗ (∀ r, PostSpec vs r ={E}=∗ Φ r) -∗
              rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ) -∗
          ∀ (vs : List Val) (_ : fd.params.length = vs.length),
            Pre vs -∗
            wpStep E prog rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (PostSpec vs)) -∗
      ∀ (vs : List Val) (_ : fd.params.length = vs.length),
        Pre vs -∗
        wp E prog (.call fn (EctxItem.valExprs vs)) (PostSpec vs) := by
  let ArgIdx := { vs : List Val // fd.params.length = vs.length }
  iintro #Hstep %vs₀ %hlen₀ HPre₀
  rw [wp_call_vals hfind hlen₀]
  ihave Hcoind : (∀ idx : ArgIdx,
      Pre idx.val -∗
        wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip idx.val)) (PostSpec idx.val)) $$ []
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

end WpCoind

/-! ## 8. Pure Reduction Steps Under Evaluation Contexts (Tactic Support) -/

section WpPureSteps

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- Congruence of `wp` under an evaluation context `K` for any postcondition-uniform
    equation `∀ Ψ, wp E prog e Ψ = wp E prog e' Ψ` (e.g. a pure reduction step `e ↦ e'`). -/
theorem wp_ctx_congr (K : Ectx) {e e' : Expr}
    (h : ∀ Ψ : Post GF, wp E prog e Ψ = wp E prog e' Ψ) (Φ : Post GF) :
    wp E prog (K.fill e) Φ = wp E prog (K.fill e') Φ := by
  rw [wp_bind_eq, h, ← wp_bind_eq]

/-- `wp_ctx_congr` composed with a syntactic normalisation `e' = e''` of the reduct
    (e.g. computing a substitution). -/
theorem wp_pure_step (K : Ectx) {e e' e'' : Expr}
    (h : ∀ Ψ : Post GF, wp E prog e Ψ = wp E prog e' Ψ) (h' : e' = e'') (Φ : Post GF) :
    wp E prog (K.fill e) Φ = wp E prog (K.fill e'') Φ := by
  subst h'; exact wp_ctx_congr K h Φ

theorem wp_step_lam (x : Var) (body : Expr) (Ψ : Post GF) :
    wp E prog (.lam x body) Ψ = wp E prog (.val (.lam x body)) Ψ := by
  rw [wp_lam, wp_val]

theorem wp_step_unop {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v') (Ψ : Post GF) :
    wp E prog (.unop op (.val v)) Ψ = wp E prog (.val v') Ψ := by
  rw [wp_unop_val hop, wp_val]

theorem wp_step_binop {op : BinOp} {v₀ v₁ v' : Val} (hop : evalBinOp op v₀ v₁ = some v')
    (Ψ : Post GF) :
    wp E prog (.binop op (.val v₀) (.val v₁)) Ψ = wp E prog (.val v') Ψ := by
  rw [wp_binop_val hop, wp_val]

theorem wp_step_pair (v₀ v₁ : Val) (Ψ : Post GF) :
    wp E prog (.pair (.val v₀) (.val v₁)) Ψ = wp E prog (.val (.pair v₀ v₁)) Ψ := by
  rw [wp_pair_val, wp_val]

theorem wp_step_fst (v₀ v₁ : Val) (Ψ : Post GF) :
    wp E prog (.fst (.val (.pair v₀ v₁))) Ψ = wp E prog (.val v₀) Ψ := by
  rw [wp_fst_val, wp_val]

theorem wp_step_snd (v₀ v₁ : Val) (Ψ : Post GF) :
    wp E prog (.snd (.val (.pair v₀ v₁))) Ψ = wp E prog (.val v₁) Ψ := by
  rw [wp_snd_val, wp_val]

theorem wp_step_inl (v : Val) (Ψ : Post GF) :
    wp E prog (.inl (.val v)) Ψ = wp E prog (.val (.inl v)) Ψ := by
  rw [wp_inl_val, wp_val]

theorem wp_step_inr (v : Val) (Ψ : Post GF) :
    wp E prog (.inr (.val v)) Ψ = wp E prog (.val (.inr v)) Ψ := by
  rw [wp_inr_val, wp_val]

theorem wp_step_matchSum_inl (v₀ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post GF) :
    wp E prog (.matchSum (.val (.inl v₀)) x₀ e₀ x₁ e₁) Ψ = wp E prog (e₀.subst x₀ v₀) Ψ :=
  wp_matchSum_inl v₀ x₀ e₀ x₁ e₁ Ψ

theorem wp_step_matchSum_inr (v₁ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post GF) :
    wp E prog (.matchSum (.val (.inr v₁)) x₀ e₀ x₁ e₁) Ψ = wp E prog (e₁.subst x₁ v₁) Ψ :=
  wp_matchSum_inr v₁ x₀ e₀ x₁ e₁ Ψ

theorem wp_step_ite_true {b : Bool} (hb : b = Bool.true) (et ee : Expr) (Ψ : Post GF) :
    wp E prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wp E prog et Ψ := by
  subst hb; exact wp_ite_true et ee Ψ

theorem wp_step_ite_false {b : Bool} (hb : b = Bool.false) (et ee : Expr) (Ψ : Post GF) :
    wp E prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wp E prog ee Ψ := by
  subst hb; exact wp_ite_false et ee Ψ

theorem wp_step_letIn (x : Var) (v : Val) (e₂ : Expr) (Ψ : Post GF) :
    wp E prog (.letIn x (.val v) e₂) Ψ = wp E prog (e₂.subst x v) Ψ :=
  wp_letIn_val x v e₂ Ψ

theorem wp_step_app (x : Var) (body : Expr) (va : Val) (Ψ : Post GF) :
    wp E prog (.app (.val (.lam x body)) (.val va)) Ψ = wp E prog (body.subst x va) Ψ :=
  wp_app_val x body va Ψ

theorem wp_step_call {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Ψ : Post GF) :
    wp E prog (.call fn (EctxItem.valExprs vs)) Ψ =
      wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Ψ :=
  wp_call_vals hfind hlen Ψ

theorem wp_step_loop {v_init : Val} {x_acc : Var} {e_body e_body' : Expr}
    (hsub : e_body.subst x_acc v_init = e_body') (Ψ : Post GF) :
    wp E prog (.loop (.val v_init) x_acc e_body) Ψ =
      wp E prog (.matchSum e_body'
        x_acc (.loop (.var x_acc) x_acc e_body)
        x_acc (.var x_acc)) Ψ := by
  subst hsub
  rw [wp_loop_val, wp_matchSum]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v => cases v <;> simp [Expr.subst, wp_val]

/-- A `panic` inside any evaluation context bubbles up to the root in one step. -/
theorem wp_step_panic_ctx (K : Ectx) (Φ : Post GF) :
    wp E prog (K.fill .panic) Φ = wp E prog .panic Φ := by
  rw [wp_fill_panic, wp_panic]

end WpPureSteps

theorem subst_var_self (x : Var) (v : Val) :
    Expr.subst x v (.var x) = .val v := by
  simp [Expr.subst]

theorem subst_loop_self (x : Var) (v : Val) (e_body : Expr) :
    Expr.subst x v (.loop (.var x) x e_body) = .loop (.val v) x e_body := by
  simp [Expr.subst]

/-! ## 9. Function-Level `WP-bind` (`IsEctx`) -/

section WpBindCtx

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- **`WP-bind` for function-level evaluation contexts** (exact equality `=`). -/
theorem wp_bind_ctx_eq (K : Expr → Expr) [h : IsEctx K] (e : Expr) (Φ : Post GF) :
    wp E prog (K e) Φ = wp E prog e (bindVal Φ fun v => wp E prog (K (.val v)) Φ) := by
  rw [h.fill_eq e, wp_bind_eq]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v => simp only [bindVal_val, h.fill_eq]

/-- **`WP-bind` for function-level evaluation contexts** as a bi-entailment. -/
theorem wp_bind_ctx (K : Expr → Expr) [IsEctx K] (e : Expr) (Φ : Post GF) :
    wp E prog (K e) Φ ⊣⊢ wp E prog e (bindVal Φ fun v => wp E prog (K (.val v)) Φ) :=
  BI.equiv_iff.mp (wp_bind_ctx_eq K e Φ)

/-- **`WP-bind` with a single result continuation under fancy update `|={E}=>`**. -/
theorem wp_bind_wand_result_fupd (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wp E prog e Ψ ∗ (∀ r, Ψ r ={E}=∗ bindVal Φ (fun v => wp E prog (K (.val v)) Φ) r) ⊢
      wp E prog (K e) Φ := by
  rw [wp_bind_ctx_eq K]
  iintro ⟨Hwp, Hk⟩
  iapply wp_wand_fupd $$ Hk Hwp

/-- **`WP-bind` with a single result continuation**. -/
theorem wp_bind_wand_result (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wp E prog e Ψ ∗ (∀ r, Ψ r -∗ bindVal Φ (fun v => wp E prog (K (.val v)) Φ) r) ⊢
      wp E prog (K e) Φ := by
  rw [wp_bind_ctx_eq K]
  iintro ⟨Hwp, Hk⟩
  iapply wp_wand $$ Hk Hwp

end WpBindCtx

/-! ## 10. Specification Chaining -/

section SpecChaining

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- **Core pure-spec chaining**: a spec with a *pure* postcondition `⌜φ r⌝`
    can be used in any context `P`: it suffices to establish `Ψ r` from `P` for every `r` with `φ r`. -/
theorem wp_pure_spec_entails {P : IProp GF} {e : Expr} {φ : RtVal → Prop} {Ψ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hcont : ∀ r, φ r → (P ⊢ Ψ r)) :
    P ⊢ wp E prog e Ψ := by
  refine emp_sep.2.trans ((sep_mono_left hwp).trans (wp_frame_r.trans (wp_mono fun r => ?_)))
  exact pure_elim (φ r) sep_elim_left fun h => sep_elim_right.trans (hcont r h)

/-- **Core pure-spec chaining with fancy update `|={E}=>` in continuation** (`P ⊢ |={E}=> Ψ r`). -/
theorem wp_pure_spec_entails_fupd {P : IProp GF} {e : Expr} {φ : RtVal → Prop} {Ψ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hcont : ∀ r, φ r → (P ⊢ |={E}=> Ψ r)) :
    P ⊢ wp E prog e Ψ := by
  rw [← wp_fupd (E := E) (prog := prog) e Ψ]
  exact wp_pure_spec_entails hwp hcont

/-- **`WP-bind` with explicit continuation wands**: evaluate `e` under `Ψ`, continue with
    `K (.val v)` on normal results, and transfer `Ψ .panic` into `|={E}=> Φ .panic` on panics. -/
theorem wp_bind_wand (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wp E prog e Ψ ∗ (∀ v, Ψ (.val v) -∗ wp E prog (K (.val v)) Φ) ∗
      (Ψ .panic ={E}=∗ Φ .panic) ⊢ wp E prog (K e) Φ := by
  refine (sep_mono_right (forall_intro fun r => ?_)).trans (wp_bind_wand_result_fupd K)
  rcases r with v | _
  · dsimp only [bindVal]; rw [fupd_wp]; exact sep_elim_left.trans (forall_elim v)
  · exact sep_elim_right

/-- Chain an arbitrary (possibly spatial) specification `⊢ wp E prog e Ψ` into an evaluation
    context `K`: the continuation receives `Ψ (.val v)`, and panics transfer into `|={E}=> Φ .panic`. -/
theorem wp_bind_spec (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr} {Φ Ψ : Post GF}
    (hspec : ⊢ wp E prog e Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wp E prog (K (.val v)) Φ)
    (hpanic : Ψ .panic ⊢ |={E}=> Φ .panic) :
    P ⊢ wp E prog (K e) Φ := by
  refine .trans ?_ (wp_bind_wand K (Ψ := Ψ))
  refine emp_sep.2.trans (sep_mono hspec ?_)
  refine .trans ?_ (sep_mono hcont (entails_wand_emp hpanic))
  exact sep_emp.2

/-- Chain an arbitrary specification `⊢ wp E prog e₁ Ψ` into `let x = e₁ in e₂`. -/
theorem wp_letIn_spec {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {Φ Ψ : Post GF}
    (hspec : ⊢ wp E prog e₁ Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wp E prog (e₂.subst x v) Φ)
    (hpanic : Ψ .panic ⊢ |={E}=> Φ .panic) :
    P ⊢ wp E prog (.letIn x e₁ e₂) Φ := by
  refine wp_bind_spec (fun e => Expr.letIn x e e₂) hspec ?_ hpanic
  simp only [wp_letIn_val]
  exact hcont

/-- Pure spec chaining under a function-level evaluation context, in context `P`. -/
theorem wp_bind_pure_entails (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr}
    {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wp E prog (K (.val v)) Φ)) :
    P ⊢ wp E prog (K e) Φ := by
  rw [wp_bind_ctx_eq K]
  refine wp_pure_spec_entails hwp fun r hr => ?_
  cases r with
  | panic => exact (hnot_panic hr).elim
  | val v => exact hcont v hr

/-- **Pure spec chaining** under a function-level evaluation context `K`. -/
theorem wp_bind_pure {K : Expr → Expr} [IsEctx K] {e : Expr}
    {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (⊢@{IProp GF} wp E prog (K (.val v)) Φ)) :
    ⊢@{IProp GF} wp E prog (K e) Φ :=
  wp_bind_pure_entails K hwp hnot_panic hcont

/-- Exact-value spec chaining under a function-level evaluation context, in context `P`. -/
theorem wp_bind_eq_val_entails (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr} {v : Val}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wp E prog (K (.val v)) Φ) :
    P ⊢ wp E prog (K e) Φ :=
  wp_bind_pure_entails K hwp nofun fun _ hv => by cases hv; exact hcont

/-- **Exact-value spec chaining** under a function-level evaluation context `K`. -/
theorem wp_bind_eq_val {K : Expr → Expr} [IsEctx K] {e : Expr} {v : Val}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{IProp GF} wp E prog (K (.val v)) Φ) :
    ⊢@{IProp GF} wp E prog (K e) Φ :=
  wp_bind_eq_val_entails K hwp hcont

/-- Pure spec chaining through `let x = e₁ in e₂`, in context `P`. -/
theorem wp_letIn_pure_entails {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wp E prog (e₂.subst x v) Φ)) :
    P ⊢ wp E prog (.letIn x e₁ e₂) Φ := by
  rw [wp_letIn]
  refine wp_pure_spec_entails hwp fun r hr => ?_
  cases r with
  | panic => exact (hnot_panic hr).elim
  | val v => exact hcont v hr

/-- **Pure spec chaining through `let`**: the pervasive sequencing construct of HLLC programs. -/
theorem wp_letIn_pure {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic := by nofun)
    (hcont : ∀ v, φ (.val v) → (⊢@{IProp GF} wp E prog (e₂.subst x v) Φ)) :
    ⊢@{IProp GF} wp E prog (.letIn x e₁ e₂) Φ :=
  wp_letIn_pure_entails hwp hnot_panic hcont

/-- Exact-value spec chaining through `let x = e₁ in e₂`, in context `P`. -/
theorem wp_letIn_eq_val_entails {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wp E prog (e₂.subst x v) Φ) :
    P ⊢ wp E prog (.letIn x e₁ e₂) Φ :=
  wp_letIn_pure_entails hwp nofun fun _ hv => by cases hv; exact hcont

/-- **Exact-value spec chaining through `let`**. -/
theorem wp_letIn_eq_val {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{IProp GF} wp E prog (e₂.subst x v) Φ) :
    ⊢@{IProp GF} wp E prog (.letIn x e₁ e₂) Φ :=
  wp_letIn_eq_val_entails hwp hcont

/-- Finishing a value goal with a pure postcondition. -/
theorem wp_val_pure {P : IProp GF} {v : Val} {φ : RtVal → Prop} (h : φ (.val v)) :
    P ⊢ wp E prog (.val v) (fun r => iprop(⌜φ r⌝)) := by
  rw [wp_val]; exact (pure_intro h).trans fupd_intro

end SpecChaining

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

/-- Loop-body postcondition (in `IProp GF`) for a pure invariant `Inv` and an arbitrary loop
    postcondition `Φ`. -/
def loopPost {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) : Post GF
  | .val (.inl v_next) => iprop(⌜Inv v_next⌝)
  | .val (.inr v_out) => Φ (.val v_out)
  | .panic => Φ .panic
  | .val _ => iprop(False)

@[simp] theorem loopPost_inl {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (v : Val) :
    loopPost Inv Φ (.val (.inl v)) = iprop(⌜Inv v⌝) := rfl
@[simp] theorem loopPost_inr {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (v : Val) :
    loopPost Inv Φ (.val (.inr v)) = Φ (.val v) := rfl
@[simp] theorem loopPost_panic {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) :
    loopPost Inv Φ .panic = Φ .panic := rfl
@[simp] theorem loopPost_lit {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (l : Lit) :
    loopPost Inv Φ (.val (.lit l)) = iprop(False) := rfl
@[simp] theorem loopPost_pair {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (v₀ v₁ : Val) :
    loopPost Inv Φ (.val (.pair v₀ v₁)) = iprop(False) := rfl
@[simp] theorem loopPost_lam {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (x : Var) (body : Expr) :
    loopPost Inv Φ (.val (.lam x body)) = iprop(False) := rfl

/-- Converting a pure `LoopPost` body postcondition into `loopPost`. -/
theorem loopPost_of_LoopPost {GF : BundledGFunctors} (Inv : Val → Prop) (φ : RtVal → Prop) (r : RtVal) :
    (iprop(⌜LoopPost Inv φ r⌝) : IProp GF) ⊢ loopPost Inv (fun r => iprop(⌜φ r⌝)) r := by
  rcases r with w | _
  · cases w <;> exact .rfl
  · exact .rfl

/-- `LoopPostVal Inv ψ` is `LoopPost Inv` for the value-only postcondition `∃ v, r = .val v ∧ ψ v`. -/
theorem LoopPostVal_imp_LoopPost (Inv : Val → Prop) (ψ : Val → Prop) (r : RtVal)
    (h : LoopPostVal Inv ψ r) : LoopPost Inv (fun r => ∃ v, r = .val v ∧ ψ v) r := by
  rcases r with w | _
  · cases w with
    | inl v => exact h
    | inr v => exact ⟨v, rfl, h⟩
    | _ => exact h.elim
  · exact h.elim

section PureLoops

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- **Pure loop invariant rule (arbitrary postcondition `Φ`)**: if `Inv v₀` holds and
    every body iteration from an `Inv`-state satisfies `loopPost Inv Φ`, then the loop satisfies `Φ`. -/
theorem wp_loop_inv_pure (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {Φ : Post GF} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v → ⊢ wp E prog (e_body.subst x_acc v) (loopPost Inv Φ)) :
    ⊢ wp E prog (.loop (.val v₀) x_acc e_body) Φ := by
  iapply (wp_loop_inv' (E := E) (prog := prog) (fun v => iprop(⌜Inv v⌝)) x_acc e_body Φ) $$ [] %v₀
  · iintro !> %v %hv
    refine affine.trans ((hbody v hv).trans (wp_mono fun r => ?_))
    rcases r with w | _
    · cases w <;> exact .rfl
    · exact .rfl
  · exact pure_intro hinit

/-- **Pure loop invariant rule for pure postconditions `⌜φ r⌝`**. -/
theorem wp_loop_pure_inv (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {φ : RtVal → Prop} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{IProp GF} wp E prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPost Inv φ r⌝))) :
    ⊢@{IProp GF} wp E prog (.loop (.val v₀) x_acc e_body) (fun r => iprop(⌜φ r⌝)) :=
  wp_loop_inv_pure Inv hinit fun v hv =>
    (hbody v hv).trans (wp_mono fun r => loopPost_of_LoopPost Inv φ r)

/-- **Pure loop invariant rule for `let x = loop (val v₀) (x_acc => e_body) in e₂`**. -/
theorem wp_letIn_loop_inv {P : IProp GF} {x x_acc : Var} {e_body e₂ : Expr} {v₀ : Val} {Φ : Post GF}
    (Inv : Val → Prop) (ψ : Val → Prop) (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{IProp GF} wp E prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPostVal Inv ψ r⌝)))
    (hcont : ∀ v_out, ψ v_out → (P ⊢ wp E prog (e₂.subst x v_out) Φ)) :
    P ⊢ wp E prog (.letIn x (.loop (.val v₀) x_acc e_body) e₂) Φ := by
  refine wp_letIn_pure_entails (φ := fun r => ∃ v, r = .val v ∧ ψ v) ?_ (by nofun) ?_
  · exact wp_loop_pure_inv Inv hinit fun v hv =>
      (hbody v hv).trans (wp_mono fun r => pure_mono (LoopPostVal_imp_LoopPost Inv ψ r))
  · intro v hv
    obtain ⟨v', hv', hψ⟩ := hv
    cases hv'
    exact hcont _ hψ

-- ProofMode regression check: `imod` on `|={E}=> P` and `|==> R`, plus `iframe` directly on `wp`.
example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {prog : Prog}
    (E : CoPset) (P R : IProp GF) (v : Val) :
    iprop((|={E}=> P) ∗ (|==> R) ⊢ HLLC_WP[prog] (.val v) @ E {{ r, P ∗ R ∗ ⌜r = .val v⌝ }}) := by
  iintro ⟨HP, HR⟩
  imod HP
  imod HR
  iframe HP HR
  rw [wp_val]
  exact (pure_intro rfl).trans fupd_intro

end PureLoops

end FixpointDef

end LeanDev.HLLC.Iris
