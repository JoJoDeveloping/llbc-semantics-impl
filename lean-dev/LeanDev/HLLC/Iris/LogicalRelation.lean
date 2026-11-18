/-
  Direct Coinductive Type Safety and a Unary Logical Relation for `HLLC`
  (`LeanDev/HLLC/Iris/LogicalRelation.lean`).

  1. **Syntactic type safety via `wp` (`wp_of_hasType`)**: every closed well-typed expression of a
     well-typed program satisfies `wp E prog e (fun r => <affine> ⌜RtValHasType prog r τ⌝)` in
     `IProp GF` (`[InvGS_gen hlc GF]`). The proof uses no fuel and no `StepEval`: a one-epoch
     structural lemma (`wpStep_of_hasType`, by recursion on `synSize`) handles all non-jumping
     constructs, and the recursive jumps (`app`, `call`, `loop` back-edges) are closed by
     `wp_coind_indexed` over the index type `TypedExpr prog` of closed well-typed expressions.
  2. **Big-step corollaries (`HLLC.type_safety`, `HLLC.stepEval_valHasType`)**, obtained from
     `wp_of_hasType` (at `GF := InvGF`, `E := ⊤`) via `wp_adequacy`.
  3. **Unary semantic logical relation** (`ValInterp`, `RtValInterp`, `ExprInterp`, `EnvInterp`),
     its agreement with syntactic value typing, the semantic compatibility lemmas, and the
     fundamental theorem (`hasType_fundamental`, `hasType_fundamental_closed`).
-/
import LeanDev.HLLC.Typing
import LeanDev.HLLC.Iris.Adequacy
import LeanDev.HLLC.Simplifier.Semantics

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Syntactic Typing of Runtime Outcomes -/

/-- Typing of runtime outcomes: a value must have type `τ`; a `panic` has every type. -/
def RtValHasType (prog : Prog) : RtVal → Ty → Prop
  | .val v, τ => ValHasType prog v τ
  | .panic, _ => True

@[simp] theorem RtValHasType_val {prog : Prog} {v : Val} {τ : Ty} :
    RtValHasType prog (.val v) τ = ValHasType prog v τ := rfl

@[simp] theorem RtValHasType_panic {prog : Prog} {τ : Ty} :
    RtValHasType prog .panic τ = True := rfl

/-- Index type of the type-safety coinduction: closed well-typed expressions. -/
abbrev TypedExpr (prog : Prog) := { p : Expr × Ty // HasType prog [] p.1 p.2 }

/-! ## 2. One-Epoch Structural Type Safety (`wpStep_of_hasType`) -/

section WpStepTyped

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- Opaque Prop wrapper around `P ⊢ Q` so Lean's mutual well-founded equation compiler never
    runs `whnf` on `BIBase.Entails` over `IProp GF`. -/
private structure HoldTS (P Q : IProp GF) : Prop where
  out : P ⊢ Q

mutual
  private theorem wpStep_of_hasType_aux (hprog : ProgWellTyped prog) {k : Cont GF} {P : IProp GF}
      (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ →
        (∀ r, RtValHasType prog r τ → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
      {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) {Φ : Post GF}
      (hΦ : ∀ r, RtValHasType prog r τ → P ⊢ |={E}=> Φ r) :
      HoldTS P (wpStep E prog k e Φ) := by
    match e, ht with
    | .val v, .val hv => refine ⟨?_⟩; rw [wpStep_val]; exact hΦ _ hv
    | .var _, .var hlook => simp at hlook
    | .panic, .panic => refine ⟨?_⟩; rw [wpStep_panic]; exact hΦ _ trivial
    | .lam _ _, .lam hbody => refine ⟨?_⟩; rw [wpStep_lam]; exact hΦ _ (.lam hbody)
    | .unop op e₀, .unop he hop =>
      refine ⟨?_⟩; rw [wpStep_unop]
      refine (wpStep_of_hasType_aux hprog hk he fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v =>
        obtain ⟨v', hev, hv'⟩ := UnOpHasType.eval_sound hop hr
        simp only [bindVal_val, hev, fupd_idem_eq]; exact hΦ _ hv'
    | .binop op e₀ e₁, .binop he₀ he₁ hop =>
      refine ⟨?_⟩; rw [wpStep_binop]
      refine (wpStep_of_hasType_aux hprog hk he₀ fun r₀ hr₀ => ?_).out
      cases r₀ with
      | panic => exact hΦ .panic trivial
      | val v₀ =>
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hk he₁ fun r₁ hr₁ => ?_).out
        cases r₁ with
        | panic => exact hΦ .panic trivial
        | val v₁ =>
          obtain ⟨v', hev, hv'⟩ := BinOpHasType.eval_sound hop hr₀ hr₁
          simp only [bindVal_val, hev, fupd_idem_eq]; exact hΦ _ hv'
    | .pair e₀ e₁, .pair he₀ he₁ =>
      refine ⟨?_⟩; rw [wpStep_pair]
      refine (wpStep_of_hasType_aux hprog hk he₀ fun r₀ hr₀ => ?_).out
      cases r₀ with
      | panic => exact hΦ .panic trivial
      | val v₀ =>
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hk he₁ fun r₁ hr₁ => ?_).out
        cases r₁ with
        | panic => exact hΦ .panic trivial
        | val v₁ =>
          simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ (.pair hr₀ hr₁)
    | .fst e₀, .fst he =>
      refine ⟨?_⟩; rw [wpStep_fst]
      refine (wpStep_of_hasType_aux hprog hk he fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v =>
        obtain ⟨v₀, v₁, rfl, hv₀, _⟩ := ValHasType.canonical_pair hr
        simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ hv₀
    | .snd e₀, .snd he =>
      refine ⟨?_⟩; rw [wpStep_snd]
      refine (wpStep_of_hasType_aux hprog hk he fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v =>
        obtain ⟨v₀, v₁, rfl, _, hv₁⟩ := ValHasType.canonical_pair hr
        simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ hv₁
    | .inl e₀, .inl he =>
      refine ⟨?_⟩; rw [wpStep_inl]
      refine (wpStep_of_hasType_aux hprog hk he fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v => simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ (.inl hr)
    | .inr e₀, .inr he =>
      refine ⟨?_⟩; rw [wpStep_inr]
      refine (wpStep_of_hasType_aux hprog hk he fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v => simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ (.inr hr)
    | .matchSum e₀ x₀ e_inl x₁ e_inr, .matchSum he he₀ he₁ =>
      refine ⟨?_⟩; rw [wpStep_matchSum]
      refine (wpStep_of_hasType_aux hprog hk he fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v =>
        rcases ValHasType.canonical_sum hr with ⟨v₀, rfl, hv₀⟩ | ⟨v₁, rfl, hv₁⟩
        · simp only [bindVal_val, fupd_wpStep]
          exact (wpStep_of_hasType_aux hprog hk (HasType.subst he₀ hv₀) hΦ).out
        · simp only [bindVal_val, fupd_wpStep]
          exact (wpStep_of_hasType_aux hprog hk (HasType.subst he₁ hv₁) hΦ).out
    | .ite ec et ee, .ite hc ht' he' =>
      refine ⟨?_⟩; rw [wpStep_ite]
      refine (wpStep_of_hasType_aux hprog hk hc fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v =>
        obtain ⟨b, rfl⟩ := ValHasType.canonical_bool hr
        cases b
        · simp only [bindVal_val, fupd_wpStep]; exact (wpStep_of_hasType_aux hprog hk he' hΦ).out
        · simp only [bindVal_val, fupd_wpStep]; exact (wpStep_of_hasType_aux hprog hk ht' hΦ).out
    | .letIn x e₁ e₂, .letIn he₁ he₂ =>
      refine ⟨?_⟩; rw [wpStep_letIn]
      refine (wpStep_of_hasType_aux hprog hk he₁ fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v =>
        simp only [bindVal_val, fupd_wpStep]
        exact (wpStep_of_hasType_aux hprog hk (HasType.subst he₂ hr) hΦ).out
    | .app ef ea, .app hef hea =>
      refine ⟨?_⟩; rw [wpStep_app]
      refine (wpStep_of_hasType_aux hprog hk hef fun rf hrf => ?_).out
      cases rf with
      | panic => exact hΦ .panic trivial
      | val vf =>
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hk hea fun ra hra => ?_).out
        cases ra with
        | panic => exact hΦ .panic trivial
        | val va =>
          obtain ⟨x, body, rfl, hbody⟩ := ValHasType.canonical_fn hrf
          simp only [bindVal_val, fupd_idem_eq]
          exact (hk (HasType.subst hbody hra) hΦ).trans fupd_intro
    | .call fn args, .call (fd := fd) hfind hargs =>
      refine ⟨?_⟩; rw [wpStep_call]
      refine (wpStepArgs_of_argsHaveType_aux hprog hk hargs (hΦ .panic trivial) fun vs hvs => ?_).out
      have hlen : fd.params.length = vs.length := by
        have := hvs.length_eq; simp only [List.length_map] at this; omega
      simp only [hfind, hlen, ↓reduceIte, fupd_idem_eq]
      have hwt : HasType prog (fd.params ++ []) fd.body fd.retTy := by
        rw [List.append_nil]; exact hprog fd (Prog.findFun?_mem hfind)
      exact (hk (HasType.substMany hwt hvs) hΦ).trans fupd_intro
    | .loop e_init x_acc e_body, .loop hinit hbody =>
      refine ⟨?_⟩; rw [wpStep_loop]
      refine (wpStep_of_hasType_aux hprog hk hinit fun r hr => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial
      | val v_init =>
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hk (HasType.subst hbody hr) fun r' hr' => ?_).out
        cases r' with
        | panic => exact hΦ .panic trivial
        | val v_step =>
          rcases ValHasType.canonical_sum hr' with ⟨v_next, rfl, hv_next⟩ | ⟨v_out, rfl, hv_out⟩
          · simp only [bindVal_val, fupd_idem_eq]
            exact (hk (HasType.loop (HasType.val hv_next) hbody) hΦ).trans fupd_intro
          · simp only [bindVal_val, fupd_idem_eq]
            exact hΦ _ hv_out
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem wpStepArgs_of_argsHaveType_aux (hprog : ProgWellTyped prog)
      {k : Cont GF} {P : IProp GF}
      (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ →
        (∀ r, RtValHasType prog r τ → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
      {es : List Expr} {τs : List Ty} (hes : ArgsHaveType prog [] es τs)
      {Φ : Post GF} {K : List Val → IProp GF}
      (hΦ : P ⊢ |={E}=> Φ .panic)
      (hK : ∀ vs, HLLC.List.Forall₂ (ValHasType prog) vs τs → P ⊢ |={E}=> K vs) :
      HoldTS P (wpStepArgs E prog k es Φ K) := by
    match es, hes with
    | [], .nil => refine ⟨?_⟩; rw [wpStepArgs_nil]; exact hK [] .nil
    | _ :: _, .cons he hrest =>
      refine ⟨?_⟩; rw [wpStepArgs_cons]
      refine (wpStep_of_hasType_aux hprog hk he fun r hr => ?_).out
      cases r with
      | panic => exact hΦ
      | val v =>
        simp only [bindVal_val, fupd_wpStepArgs]
        exact (wpStepArgs_of_argsHaveType_aux hprog hk hrest hΦ
          fun vs hvs => hK (v :: vs) (.cons hr hvs)).out
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- **One-epoch type safety**: for any continuation `k` that is type-safe from context `P`
    (`hk`), every closed well-typed `e : τ` satisfies `wpStep E prog k e Φ` from `P`, provided
    `P` proves `|={E}=> Φ r` for every outcome `r` of type `τ`. -/
theorem wpStep_of_hasType (hprog : ProgWellTyped prog) {k : Cont GF} {P : IProp GF}
    (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ →
      (∀ r, RtValHasType prog r τ → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
    {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) {Φ : Post GF}
    (hΦ : ∀ r, RtValHasType prog r τ → P ⊢ |={E}=> Φ r) :
    P ⊢ wpStep E prog k e Φ :=
  (wpStep_of_hasType_aux hprog hk ht hΦ).out

/-- Argument-list companion of `wpStep_of_hasType`. -/
theorem wpStepArgs_of_argsHaveType (hprog : ProgWellTyped prog) {k : Cont GF} {P : IProp GF}
    (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ →
      (∀ r, RtValHasType prog r τ → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
    {es : List Expr} {τs : List Ty} (hes : ArgsHaveType prog [] es τs)
    {Φ : Post GF} {K : List Val → IProp GF}
    (hΦ : P ⊢ |={E}=> Φ .panic)
    (hK : ∀ vs, HLLC.List.Forall₂ (ValHasType prog) vs τs → P ⊢ |={E}=> K vs) :
    P ⊢ wpStepArgs E prog k es Φ K :=
  (wpStepArgs_of_argsHaveType_aux hprog hk hes hΦ hK).out

/-- The coinductive hypothesis of the type-safety knot: `rec_k` is type-safe on every closed
    well-typed expression. -/
private abbrev RecSpec (E : CoPset) (prog : Prog) (rec_k : Cont GF) : IProp GF :=
  iprop(∀ (j : TypedExpr prog) (Φ : Post GF),
    emp -∗ (∀ r, <affine> ⌜RtValHasType prog r j.1.2⌝ ={E}=∗ Φ r) -∗ rec_k j.1.1 Φ)

/-- One coinduction epoch: under the (persistent) coinductive hypothesis, every closed well-typed
    expression satisfies `wpStep E prog rec_k`. -/
private theorem wpStep_of_hasType_rec (hprog : ProgWellTyped prog) (rec_k : Cont GF)
    {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) :
    iprop(□ RecSpec E prog rec_k) ⊢
      wpStep E prog rec_k e (fun r => iprop(<affine> ⌜RtValHasType prog r τ⌝)) := by
  refine wpStep_of_hasType hprog (fun {e' τ' Φ} ht' hΦ => ?_) ht fun r hr => ?_
  · iintro #H
    iapply H $$ %(⟨(e', τ'), ht'⟩ : TypedExpr prog) %Φ
    · iempintro
    · iintro %r %hr
      iapply (hΦ r hr)
      iintro !>
      iexact H
  · iintro #_
    imodintro
    ipureintro
    exact hr

/-- **Pure-postcondition type safety** (internal): closes the coinductive knot of
    `wpStep_of_hasType` with `wp_coind_indexed` over `TypedExpr prog`. -/
private theorem wp_of_hasType_pure (hprog : ProgWellTyped prog)
    {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) :
    ⊢@{IProp GF} wp E prog e (fun r => iprop(<affine> ⌜RtValHasType prog r τ⌝)) := by
  iapply (wp_coind_indexed (GF := GF) (E := E) (prog := prog) (ι := TypedExpr prog)
    (fun i => i.1.1) (fun _ => iprop(emp))
    (fun i r => iprop(<affine> ⌜RtValHasType prog r i.1.2⌝))) $$ [] %(⟨(e, τ), ht⟩ : TypedExpr prog)
  · iintro !> %rec_k %_ #_ #Hrec %i -
    iapply (wpStep_of_hasType_rec hprog rec_k i.2)
    iintro !>
    iexact Hrec
  · iempintro

end WpStepTyped

/-! ## 3. The Unary Logical Relation (`ValInterp`, `RtValInterp`, `ExprInterp`) -/

section LogicalRelation

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- **Semantic value interpretation** `⟦τ⟧ : Val → IProp GF`, by structural recursion on `τ`.
    Function values must be (syntactically typed) lambdas whose body, after substituting any
    semantically well-typed argument, satisfies `wp E` with the result interpretation. -/
def ValInterp (E : CoPset) (prog : Prog) : Ty → Val → IProp GF
  | .bool, v => iprop(<affine> ⌜∃ b : Bool, v = .lit (.bool b)⌝)
  | .int, v => iprop(<affine> ⌜∃ n : Int, v = .lit (.int n)⌝)
  | .unit, v => iprop(<affine> ⌜v = .lit .unit⌝)
  | .pair τ₀ τ₁, v =>
      iprop(∃ v₀ v₁, <affine> ⌜v = .pair v₀ v₁⌝ ∗ ValInterp E prog τ₀ v₀ ∗ ValInterp E prog τ₁ v₁)
  | .sum τ₀ τ₁, v =>
      iprop((∃ v₀, <affine> ⌜v = .inl v₀⌝ ∗ ValInterp E prog τ₀ v₀) ∨
            (∃ v₁, <affine> ⌜v = .inr v₁⌝ ∗ ValInterp E prog τ₁ v₁))
  | .fn τ_arg τ_ret, v =>
      iprop(∃ x body, <affine> ⌜v = .lam x body ∧ HasType prog [(x, τ_arg)] body τ_ret⌝ ∗
        □ ∀ va, ValInterp E prog τ_arg va -∗
          wp E prog (body.subst x va) (bindVal (fun _ => iprop(<affine> ⌜True⌝)) (ValInterp E prog τ_ret)))

/-- Semantic interpretation of runtime outcomes: `panic` is always allowed. -/
abbrev RtValInterp (E : CoPset) (prog : Prog) (τ : Ty) : Post GF :=
  bindVal (fun _ => iprop(<affine> ⌜True⌝)) (ValInterp E prog τ)

/-- Semantic interpretation of (closed) expressions. -/
abbrev ExprInterp (E : CoPset) (prog : Prog) (τ : Ty) (e : Expr) : IProp GF :=
  wp E prog e (RtValInterp E prog τ)

@[simp] theorem RtValInterp_val (τ : Ty) (v : Val) :
    RtValInterp (GF := GF) E prog τ (.val v) = ValInterp E prog τ v := rfl

@[simp] theorem RtValInterp_panic (τ : Ty) :
    RtValInterp (GF := GF) E prog τ .panic = iprop(<affine> ⌜True⌝) := rfl

theorem ValInterp_fn (τ_arg τ_ret : Ty) (v : Val) :
    ValInterp (GF := GF) E prog (.fn τ_arg τ_ret) v =
      iprop(∃ x body, <affine> ⌜v = .lam x body ∧ HasType prog [(x, τ_arg)] body τ_ret⌝ ∗
        □ ∀ va, ValInterp E prog τ_arg va -∗ ExprInterp E prog τ_ret (body.subst x va)) := by
  simp only [ValInterp]

instance ValInterp.instPersistent (τ : Ty) (v : Val) :
    Persistent (ValInterp (GF := GF) E prog τ v) := by
  induction τ generalizing v with
  | bool | int | unit => simp only [ValInterp]; infer_instance
  | pair τ₀ τ₁ ih₀ ih₁ => simp only [ValInterp]; infer_instance
  | sum τ₀ τ₁ ih₀ ih₁ => simp only [ValInterp]; infer_instance
  | fn τ_arg τ_ret _ _ => simp only [ValInterp]; infer_instance

instance ValInterp.instAffine (τ : Ty) (v : Val) :
    Affine (ValInterp (GF := GF) E prog τ v) := by
  induction τ generalizing v with
  | bool | int | unit => simp only [ValInterp]; infer_instance
  | pair τ₀ τ₁ ih₀ ih₁ => simp only [ValInterp]; infer_instance
  | sum τ₀ τ₁ ih₀ ih₁ => simp only [ValInterp]; infer_instance
  | fn τ_arg τ_ret _ _ => simp only [ValInterp]; infer_instance

instance RtValInterp.instPersistent (τ : Ty) (r : RtVal) :
    Persistent (RtValInterp (GF := GF) E prog τ r) := by
  cases r <;> simp only [RtValInterp_val, RtValInterp_panic] <;> infer_instance

instance RtValInterp.instAffine (τ : Ty) (r : RtVal) :
    Affine (RtValInterp (GF := GF) E prog τ r) := by
  cases r <;> simp only [RtValInterp_val, RtValInterp_panic] <;> infer_instance

/-- Semantically well-typed values are syntactically well-typed. -/
theorem valInterp_hasType (τ : Ty) (v : Val) :
    ValInterp (GF := GF) E prog τ v ⊢ <affine> ⌜ValHasType prog v τ⌝ := by
  induction τ generalizing v with
  | bool =>
    simp only [ValInterp]
    iintro %h; ipureintro; obtain ⟨b, rfl⟩ := h; exact .litBool b
  | int =>
    simp only [ValInterp]
    iintro %h; ipureintro; obtain ⟨n, rfl⟩ := h; exact .litInt n
  | unit =>
    simp only [ValInterp]
    iintro %h; ipureintro; subst h; exact .litUnit
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValInterp]
    iintro ⟨%v₀, %v₁, %h, H₀, H₁⟩
    ihave %h₀ := ih₀ v₀ $$ H₀
    ihave %h₁ := ih₁ v₁ $$ H₁
    ipureintro; subst h; exact .pair h₀ h₁
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValInterp]
    iintro (⟨%v₀, %h, H⟩ | ⟨%v₁, %h, H⟩)
    · ihave %h' := ih₀ v₀ $$ H
      ipureintro; subst h; exact .inl h'
    · ihave %h' := ih₁ v₁ $$ H
      ipureintro; subst h; exact .inr h'
  | fn τ_arg τ_ret _ _ =>
    simp only [ValInterp]
    iintro ⟨%x, %body, %h, -⟩
    ipureintro; obtain ⟨rfl, hb⟩ := h; exact .lam hb

/-- Pure outcome typing implies the semantic outcome interpretation, given that pure value typing
    implies the semantic value interpretation at `τ`. -/
private theorem rtValInterp_of_affine {τ : Ty}
    (ih : ∀ {w : Val}, ValHasType prog w τ → ⊢@{IProp GF} ValInterp E prog τ w) (r : RtVal) :
    iprop(<affine> ⌜RtValHasType prog r τ⌝) ⊢@{IProp GF} RtValInterp E prog τ r := by
  cases r with
  | panic => exact .rfl
  | val w => rw [RtValInterp_val]; iintro %hw; iapply (ih hw)

/-- Syntactically well-typed values are semantically well-typed (in a well-typed program). -/
theorem valInterp_of_hasType (hprog : ProgWellTyped prog) {τ : Ty} {v : Val}
    (h : ValHasType prog v τ) : ⊢@{IProp GF} ValInterp E prog τ v := by
  induction τ generalizing v with
  | bool =>
    obtain ⟨b, rfl⟩ := h.canonical_bool
    simp only [ValInterp]; ipureintro; exact ⟨b, rfl⟩
  | int =>
    obtain ⟨n, rfl⟩ := h.canonical_int
    simp only [ValInterp]; ipureintro; exact ⟨n, rfl⟩
  | unit =>
    cases h
    simp only [ValInterp]; ipureintro; trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
    obtain ⟨v₀, v₁, rfl, h₀, h₁⟩ := h.canonical_pair
    simp only [ValInterp]
    ihave H₀ := ih₀ h₀
    ihave H₁ := ih₁ h₁
    iexists v₀, v₁
    isplitr [H₀ H₁]
    · ipureintro; rfl
    isplitl [H₀]
    · iexact H₀
    · iexact H₁
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValInterp]
    rcases h.canonical_sum with ⟨v₀, rfl, h₀⟩ | ⟨v₁, rfl, h₀⟩
    · ihave H := ih₀ h₀
      ileft; iexists v₀
      isplitr [H]
      · ipureintro; rfl
      · iexact H
    · ihave H := ih₁ h₀
      iright; iexists v₁
      isplitr [H]
      · ipureintro; rfl
      · iexact H
  | fn τ_arg τ_ret _ ih_ret =>
    obtain ⟨x, body, rfl, hb⟩ := h.canonical_fn
    simp only [ValInterp]
    iexists x, body
    isplitr []
    · ipureintro; exact ⟨rfl, hb⟩
    iintro !> %va Hva
    ihave %hva := valInterp_hasType (E := E) τ_arg va $$ Hva
    iapply (wp_mono (rtValInterp_of_affine ih_ret))
    iapply (wp_of_hasType_pure hprog (HasType.subst hb hva))

/-- **Semantic and syntactic value typing agree** (in a well-typed program). -/
theorem valInterp_iff (hprog : ProgWellTyped prog) (τ : Ty) (v : Val) :
    ValInterp (GF := GF) E prog τ v ⊣⊢ <affine> ⌜ValHasType prog v τ⌝ :=
  ⟨valInterp_hasType τ v, by iintro %h; iapply (valInterp_of_hasType hprog h)⟩

/-- **Semantic and syntactic outcome typing agree** (in a well-typed program). -/
theorem rtValInterp_iff (hprog : ProgWellTyped prog) (τ : Ty) (r : RtVal) :
    RtValInterp (GF := GF) E prog τ r ⊣⊢ <affine> ⌜RtValHasType prog r τ⌝ := by
  cases r with
  | panic => exact ⟨.rfl, .rfl⟩
  | val v => exact valInterp_iff hprog τ v

/-- **Type safety in Iris (`wp_of_hasType`)**: every closed well-typed expression of a well-typed
    program is in the expression interpretation of its type, in `IProp GF`. Proved by a
    direct coinduction on `wp` (no fuel, no `StepEval`). -/
theorem wp_of_hasType (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (ht : HasType prog [] e τ) :
    ⊢@{IProp GF} wp E prog e (RtValInterp E prog τ) :=
  (wp_of_hasType_pure hprog ht).trans (wp_mono fun r => (rtValInterp_iff hprog τ r).mpr)

/-- `wp_of_hasType`, phrased with `ExprInterp`. -/
theorem exprInterp_of_hasType (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (ht : HasType prog [] e τ) :
    ⊢@{IProp GF} ExprInterp E prog τ e :=
  wp_of_hasType hprog ht

end LogicalRelation

end LeanDev.HLLC.Iris

/-! ## 4. Big-Step Corollaries via Adequacy -/

namespace LeanDev.HLLC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI LeanDev.HLLC.Iris

/-- `wp_of_hasType` with a pure postcondition, in `IProp GF`. -/
private theorem wp_of_hasType_iprop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} (hprog : ProgWellTyped prog)
    {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) :
    ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜RtValHasType prog r τ⌝)) :=
  (wp_of_hasType (E := E) hprog ht).trans
    (wp_mono fun r => (rtValInterp_iff hprog τ r).mp.trans affinely_elim)

/-- **Type safety w.r.t. `StepEval`** (corollary of `wp_of_hasType` + adequacy): at every fuel `n`,
    a closed well-typed expression evaluates to a well-typed result. -/
theorem type_safety {prog : Prog} (hprog : ProgWellTyped prog)
    (n : Nat) {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) :
    ∃ res : Result, StepEval prog n e res ∧ ResultHasType prog res τ := by
  have had := wp_adequacy fun [_] => wp_of_hasType_iprop (E := ⊤) hprog ht
  obtain ⟨res, hres⟩ := had.1 n
  refine ⟨res, hres, ?_⟩
  cases res with
  | div => exact .div τ
  | panic => exact .panic τ
  | val v => exact .val (had.2 hres (r := .val v) rfl)

/-- **Type preservation for `StepEval`** (corollary of `wp_of_hasType` + adequacy). -/
theorem stepEval_valHasType {prog : Prog} (hprog : ProgWellTyped prog)
    {n : Nat} {e : Expr} {v : Val} {τ : Ty}
    (ht : HasType prog [] e τ) (hev : StepEval prog n e (.val v)) :
    ValHasType prog v τ :=
  (wp_adequacy fun [_] => wp_of_hasType_iprop (E := ⊤) hprog ht).2 hev (r := .val v) rfl

end LeanDev.HLLC

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 5. Closing Substitutions -/

section ClosingSubst

/-- Remove all bindings of `y` from a closing substitution (what `subst` does under a binder `y`). -/
def envDrop (y : Var) (γ : List (Var × Val)) : List (Var × Val) :=
  γ.filter (fun p => !(y == p.1))

@[simp] theorem envDrop_nil (y : Var) : envDrop y [] = [] := rfl

theorem envDrop_cons (y z : Var) (w : Val) (γ : List (Var × Val)) :
    envDrop y ((z, w) :: γ) = if y == z then envDrop y γ else (z, w) :: envDrop y γ := by
  by_cases h : y = z <;> simp [envDrop, h]

@[simp] theorem substMany_nil (e : Expr) : e.substMany [] = e := rfl

@[simp] theorem substMany_cons (e : Expr) (x : Var) (v : Val) (γ : List (Var × Val)) :
    e.substMany ((x, v) :: γ) = (e.subst x v).substMany γ := rfl

theorem substList_eq_map (x : Var) (v : Val) (es : List Expr) :
    Expr.substList x v es = es.map (Expr.subst x v) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [Expr.substList, ih]

theorem substMany_val (w : Val) (γ : List (Var × Val)) : (Expr.val w).substMany γ = .val w := by
  induction γ with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simpa [Expr.subst] using ih

theorem substMany_panic (γ : List (Var × Val)) : Expr.panic.substMany γ = .panic := by
  induction γ with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simpa [Expr.subst] using ih

theorem substMany_var (x : Var) (γ : List (Var × Val)) :
    (Expr.var x).substMany γ = match γ.lookup x with
      | some v => .val v
      | none => .var x := by
  induction γ with
  | nil => rfl
  | cons p γ ih =>
    obtain ⟨z, u⟩ := p
    by_cases h : x = z
    · subst h; simp [Expr.subst, List.lookup, substMany_val]
    · have hb : (x == z) = false := beq_false_of_ne h
      simp [Expr.subst, List.lookup, hb, ih]

theorem substMany_unop (op : UnOp) (e : Expr) (γ : List (Var × Val)) :
    (Expr.unop op e).substMany γ = .unop op (e.substMany γ) := by
  induction γ generalizing e with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_binop (op : BinOp) (e₀ e₁ : Expr) (γ : List (Var × Val)) :
    (Expr.binop op e₀ e₁).substMany γ = .binop op (e₀.substMany γ) (e₁.substMany γ) := by
  induction γ generalizing e₀ e₁ with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_pair (e₀ e₁ : Expr) (γ : List (Var × Val)) :
    (Expr.pair e₀ e₁).substMany γ = .pair (e₀.substMany γ) (e₁.substMany γ) := by
  induction γ generalizing e₀ e₁ with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_fst (e : Expr) (γ : List (Var × Val)) :
    (Expr.fst e).substMany γ = .fst (e.substMany γ) := by
  induction γ generalizing e with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_snd (e : Expr) (γ : List (Var × Val)) :
    (Expr.snd e).substMany γ = .snd (e.substMany γ) := by
  induction γ generalizing e with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_inl (e : Expr) (γ : List (Var × Val)) :
    (Expr.inl e).substMany γ = .inl (e.substMany γ) := by
  induction γ generalizing e with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_inr (e : Expr) (γ : List (Var × Val)) :
    (Expr.inr e).substMany γ = .inr (e.substMany γ) := by
  induction γ generalizing e with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_ite (ec et ee : Expr) (γ : List (Var × Val)) :
    (Expr.ite ec et ee).substMany γ = .ite (ec.substMany γ) (et.substMany γ) (ee.substMany γ) := by
  induction γ generalizing ec et ee with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_app (ef ea : Expr) (γ : List (Var × Val)) :
    (Expr.app ef ea).substMany γ = .app (ef.substMany γ) (ea.substMany γ) := by
  induction γ generalizing ef ea with
  | nil => rfl
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, ih]

theorem substMany_call (fn : FunName) (args : List Expr) (γ : List (Var × Val)) :
    (Expr.call fn args).substMany γ = .call fn (args.map (·.substMany γ)) := by
  induction γ generalizing args with
  | nil => simp
  | cons p γ ih => obtain ⟨z, u⟩ := p; simp [Expr.subst, substList_eq_map, ih]

theorem substMany_lam (x : Var) (body : Expr) (γ : List (Var × Val)) :
    (Expr.lam x body).substMany γ = .lam x (body.substMany (envDrop x γ)) := by
  induction γ generalizing body with
  | nil => rfl
  | cons p γ ih =>
    obtain ⟨z, u⟩ := p
    rw [substMany_cons]; simp only [Expr.subst]; rw [ih, envDrop_cons]
    by_cases h : x = z <;> simp [h]

theorem substMany_letIn (x : Var) (e₁ e₂ : Expr) (γ : List (Var × Val)) :
    (Expr.letIn x e₁ e₂).substMany γ =
      .letIn x (e₁.substMany γ) (e₂.substMany (envDrop x γ)) := by
  induction γ generalizing e₁ e₂ with
  | nil => rfl
  | cons p γ ih =>
    obtain ⟨z, u⟩ := p
    rw [substMany_cons]; simp only [Expr.subst]; rw [ih, envDrop_cons]
    by_cases h : x = z <;> simp [h]

theorem substMany_loop (e_init : Expr) (x : Var) (e_body : Expr) (γ : List (Var × Val)) :
    (Expr.loop e_init x e_body).substMany γ =
      .loop (e_init.substMany γ) x (e_body.substMany (envDrop x γ)) := by
  induction γ generalizing e_init e_body with
  | nil => rfl
  | cons p γ ih =>
    obtain ⟨z, u⟩ := p
    rw [substMany_cons]; simp only [Expr.subst]; rw [ih, envDrop_cons]
    by_cases h : x = z <;> simp [h]

theorem substMany_matchSum (e : Expr) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (γ : List (Var × Val)) :
    (Expr.matchSum e x₀ e₀ x₁ e₁).substMany γ =
      .matchSum (e.substMany γ) x₀ (e₀.substMany (envDrop x₀ γ)) x₁ (e₁.substMany (envDrop x₁ γ)) := by
  induction γ generalizing e e₀ e₁ with
  | nil => rfl
  | cons p γ ih =>
    obtain ⟨z, u⟩ := p
    rw [substMany_cons]; simp only [Expr.subst]; rw [ih, envDrop_cons, envDrop_cons]
    by_cases h₀ : x₀ = z <;> by_cases h₁ : x₁ = z <;> simp [h₀, h₁]

/-- Substituting `x` twice: the second substitution is a no-op. -/
theorem subst_subst_same (x : Var) (v w : Val) (e : Expr) :
    (e.subst x v).subst x w = e.subst x v :=
  subst_of_hasVar_false x w _ (Expr.hasVar_subst_self x v e)

/-- **Key binder lemma**: substituting `x := v` after closing the body under a binder `x` is the
    same as closing the body with `(x, v) :: γ`. -/
theorem subst_substMany_envDrop (x : Var) (v : Val) (e : Expr) (γ : List (Var × Val)) :
    (e.substMany (envDrop x γ)).subst x v = e.substMany ((x, v) :: γ) := by
  induction γ generalizing e with
  | nil => rfl
  | cons p γ ih =>
    obtain ⟨z, u⟩ := p
    rw [envDrop_cons]
    by_cases h : x = z
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, substMany_cons, subst_subst_same]
      exact ih e
    · have hb : (x == z) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, substMany_cons]
      rw [ih (e.subst z u), substMany_cons, Expr.subst_comm (Ne.symm h)]

end ClosingSubst

/-! ## 6. Environment Interpretation and Semantic Typing -/

section SemanticTyping

/-- Syntactic counterpart of `EnvInterp`. -/
def EnvTyped (prog : Prog) : TyEnv → List (Var × Val) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | (x, τ) :: Γ, (y, v) :: γ => x = y ∧ ValHasType prog v τ ∧ EnvTyped prog Γ γ

/-- Closing a lambda body: syntactic typing of the body under the remaining binder. -/
theorem hasType_substMany_envDrop {prog : Prog} {Γ : TyEnv} {γ : List (Var × Val)} {x : Var}
    {τ_arg τ_ret : Ty} {body : Expr}
    (hb : HasType prog ((x, τ_arg) :: Γ) body τ_ret) (hγ : EnvTyped prog Γ γ) :
    HasType prog [(x, τ_arg)] (body.substMany (envDrop x γ)) τ_ret := by
  induction Γ generalizing γ body with
  | nil =>
    cases γ with
    | nil => exact hb
    | cons _ _ => exact hγ.elim
  | cons p Γ ih =>
    obtain ⟨y, τy⟩ := p
    cases γ with
    | nil => exact hγ.elim
    | cons q γ =>
      obtain ⟨y', v⟩ := q
      obtain ⟨rfl, hv, hγ⟩ := hγ
      rw [envDrop_cons]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ih (HasType.subst_shadow (Γ₁ := []) hb) hγ
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, substMany_cons]
        have hnone : TyEnv.lookup? [(x, τ_arg)] y = none := by
          simp [TyEnv.lookup?, hxy]
        exact ih (HasType.subst_aux (Γ₁ := [(x, τ_arg)]) hb hnone hv) hγ

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- Semantic interpretation of typing environments: `γ` closes `Γ` pointwise with semantically
    well-typed values (same variables, same order). -/
def EnvInterp (E : CoPset) (prog : Prog) : TyEnv → List (Var × Val) → IProp GF
  | [], [] => iprop(emp)
  | [], _ :: _ => iprop(<affine> ⌜False⌝)
  | _ :: _, [] => iprop(<affine> ⌜False⌝)
  | (x, τ) :: Γ, (y, v) :: γ =>
      iprop(<affine> ⌜x = y⌝ ∗ ValInterp E prog τ v ∗ EnvInterp E prog Γ γ)

instance EnvInterp.instPersistent (Γ : TyEnv) (γ : List (Var × Val)) :
    Persistent (EnvInterp (GF := GF) E prog Γ γ) := by
  induction Γ generalizing γ with
  | nil => cases γ <;> simp only [EnvInterp] <;> infer_instance
  | cons p Γ ih =>
    obtain ⟨x, τ⟩ := p
    cases γ with
    | nil => simp only [EnvInterp]; infer_instance
    | cons q γ => obtain ⟨y, v⟩ := q; simp only [EnvInterp]; infer_instance

instance EnvInterp.instAffine (Γ : TyEnv) (γ : List (Var × Val)) :
    Affine (EnvInterp (GF := GF) E prog Γ γ) := by
  induction Γ generalizing γ with
  | nil => cases γ <;> simp only [EnvInterp] <;> infer_instance
  | cons p Γ ih =>
    obtain ⟨x, τ⟩ := p
    cases γ with
    | nil => simp only [EnvInterp]; infer_instance
    | cons q γ => obtain ⟨y, v⟩ := q; simp only [EnvInterp]; infer_instance

/-- Extending a semantic closing substitution. -/
theorem envInterp_cons_intro {Γ : TyEnv} {γ : List (Var × Val)} {x : Var} {τ : Ty} {v : Val} :
    EnvInterp E prog Γ γ ∗ ValInterp E prog τ v ⊢
      EnvInterp (GF := GF) E prog ((x, τ) :: Γ) ((x, v) :: γ) := by
  simp only [EnvInterp]
  iintro ⟨#HΓ, #Hv⟩
  isplitr []
  · ipureintro; trivial
  isplitr []
  · iexact Hv
  · iexact HΓ

/-- Semantically closing substitutions are syntactically well-typed. -/
theorem envInterp_envTyped (Γ : TyEnv) (γ : List (Var × Val)) :
    EnvInterp (GF := GF) E prog Γ γ ⊢ <affine> ⌜EnvTyped prog Γ γ⌝ := by
  induction Γ generalizing γ with
  | nil =>
    cases γ with
    | nil => simp only [EnvInterp, EnvTyped]; iintro -; ipureintro; trivial
    | cons _ _ => simp only [EnvInterp, EnvTyped]; iintro %h; exact h.elim
  | cons p Γ ih =>
    obtain ⟨x, τ⟩ := p
    cases γ with
    | nil => simp only [EnvInterp, EnvTyped]; iintro %h; exact h.elim
    | cons q γ =>
      obtain ⟨y, v⟩ := q
      simp only [EnvInterp, EnvTyped]
      iintro ⟨%hxy, Hv, HΓ⟩
      ihave %hv := valInterp_hasType (E := E) τ v $$ Hv
      ihave %hΓ := ih γ $$ HΓ
      ipureintro
      exact ⟨hxy, hv, hΓ⟩

/-- Looking up a variable in a semantically closing substitution. -/
theorem envInterp_lookup {Γ : TyEnv} {x : Var} {τ : Ty} (hlook : TyEnv.lookup? Γ x = some τ)
    (γ : List (Var × Val)) :
    EnvInterp (GF := GF) E prog Γ γ ⊢
      ∃ v, <affine> ⌜γ.lookup x = some v⌝ ∗ ValInterp E prog τ v := by
  induction Γ generalizing γ with
  | nil => simp at hlook
  | cons p Γ ih =>
    obtain ⟨y, τ'⟩ := p
    cases γ with
    | nil => simp only [EnvInterp]; iintro %h; exact h.elim
    | cons q γ =>
      obtain ⟨y', v'⟩ := q
      simp only [EnvInterp]
      iintro ⟨%hy, #Hv, #HΓ⟩
      subst hy
      by_cases hyx : y = x
      · subst hyx
        rw [TyEnv.lookup?_cons_self] at hlook
        cases hlook
        iexists v'
        isplitr []
        · ipureintro; simp [List.lookup]
        · iexact Hv
      · rw [TyEnv.lookup?_cons_ne hyx] at hlook
        ihave H := ih hlook γ $$ HΓ
        icases H with ⟨%v, %hv, #Hv'⟩
        iexists v
        isplitr []
        · ipureintro
          have hb : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
          simp [List.lookup, hb, hv]
        · iexact Hv'

/-- **Semantic typing judgment** `Γ ⊨ e : τ`: every semantically closing substitution `γ` for `Γ`
    sends `e` into the expression interpretation of `τ`. -/
def SemTyped (E : CoPset) (prog : Prog) (Γ : TyEnv) (e : Expr) (τ : Ty) : Prop :=
  ∀ γ, EnvInterp (GF := GF) E prog Γ γ ⊢ wp E prog (e.substMany γ) (RtValInterp E prog τ)

/-- Pointwise semantic typing of argument lists. -/
inductive SemTypedArgs (GF : BundledGFunctors) [InvGS_gen hlc GF] (E : CoPset)
    (prog : Prog) (Γ : TyEnv) : List Expr → List Ty → Prop where
  | nil : SemTypedArgs GF E prog Γ [] []
  | cons {e : Expr} {es : List Expr} {τ : Ty} {τs : List Ty} :
      SemTyped (GF := GF) E prog Γ e τ → SemTypedArgs GF E prog Γ es τs →
      SemTypedArgs GF E prog Γ (e :: es) (τ :: τs)

/-- Any resource in `IProp GF` proves the trivial panic postcondition. -/
private theorem drop_true {P : IProp GF} : P ⊢ iprop(<affine> ⌜True⌝) := by
  iintro -; ipureintro; trivial

/-- **Semantic bind**: from a persistent context `P`, evaluate `e` in the interpretation of `τ`
    and continue with the (persistent) value interpretation in context. -/
theorem wp_sem_bind {P : IProp GF} [Persistent P] {e : Expr} {τ : Ty} {Φ : Post GF}
    (he : P ⊢ wp E prog e (RtValInterp E prog τ))
    (hpanic : P ⊢ Φ .panic)
    (hval : ∀ v, P ∗ ValInterp E prog τ v ⊢ Φ (.val v)) :
    P ⊢ wp E prog e Φ := by
  iintro #HP
  ihave H := he $$ HP
  iapply wp_wand $$ [] H
  iintro %r Hr
  cases r with
  | panic => iapply hpanic; iexact HP
  | val v =>
    iapply (show P ∗ RtValInterp E prog τ (.val v) ⊢ Φ (.val v) from hval v)
    isplitl []
    · iexact HP
    · iexact Hr

/-! ## 7. Semantic Compatibility Lemmas -/

theorem compat_val {Γ : TyEnv} {v : Val} {τ : Ty} (hv : ⊢@{IProp GF} ValInterp E prog τ v) :
    SemTyped (GF := GF) E prog Γ (.val v) τ := by
  intro γ
  rw [substMany_val, wp_val, RtValInterp_val]
  exact (affine.trans hv).trans fupd_intro

theorem compat_var {Γ : TyEnv} {x : Var} {τ : Ty} (hlook : TyEnv.lookup? Γ x = some τ) :
    SemTyped (GF := GF) E prog Γ (.var x) τ := by
  intro γ
  refine (envInterp_lookup hlook γ).trans ?_
  iintro ⟨%v, %hv, Hv⟩
  simp only [substMany_var, hv, wp_val, RtValInterp_val]
  imodintro
  iexact Hv

theorem compat_panic {Γ : TyEnv} {τ : Ty} : SemTyped (GF := GF) E prog Γ .panic τ := by
  intro γ
  rw [substMany_panic, wp_panic]
  exact drop_true.trans fupd_intro

theorem compat_unop (hprog : ProgWellTyped prog) {Γ : TyEnv} {op : UnOp} {e : Expr}
    {τ_in τ : Ty} (he : SemTyped (GF := GF) E prog Γ e τ_in) (hop : UnOpHasType op τ_in τ) :
    SemTyped (GF := GF) E prog Γ (.unop op e) τ := by
  intro γ
  rw [substMany_unop, wp_unop]
  refine wp_sem_bind (he γ) drop_true fun v => ?_
  iintro ⟨-, Hv⟩
  ihave %hv := valInterp_hasType (E := E) τ_in v $$ Hv
  obtain ⟨v', hev, hv'⟩ := UnOpHasType.eval_sound hop hv
  simp only [bindVal_val, hev]
  imodintro
  iapply (valInterp_of_hasType hprog hv')

theorem compat_binop (hprog : ProgWellTyped prog) {Γ : TyEnv} {op : BinOp} {e₀ e₁ : Expr}
    {τ₀ τ₁ τ : Ty} (he₀ : SemTyped (GF := GF) E prog Γ e₀ τ₀)
    (he₁ : SemTyped (GF := GF) E prog Γ e₁ τ₁) (hop : BinOpHasType op τ₀ τ₁ τ) :
    SemTyped (GF := GF) E prog Γ (.binop op e₀ e₁) τ := by
  intro γ
  rw [substMany_binop, wp_binop]
  refine wp_sem_bind (he₀ γ) drop_true fun v₀ => ?_
  simp only [bindVal_val]
  refine wp_sem_bind (sep_elim_left.trans (he₁ γ)) drop_true fun v₁ => ?_
  iintro ⟨⟨-, Hv₀⟩, Hv₁⟩
  ihave %hv₀ := valInterp_hasType (E := E) τ₀ v₀ $$ Hv₀
  ihave %hv₁ := valInterp_hasType (E := E) τ₁ v₁ $$ Hv₁
  obtain ⟨v', hev, hv'⟩ := BinOpHasType.eval_sound hop hv₀ hv₁
  simp only [bindVal_val, hev]
  imodintro
  iapply (valInterp_of_hasType hprog hv')

theorem compat_pair {Γ : TyEnv} {e₀ e₁ : Expr} {τ₀ τ₁ : Ty}
    (he₀ : SemTyped (GF := GF) E prog Γ e₀ τ₀) (he₁ : SemTyped (GF := GF) E prog Γ e₁ τ₁) :
    SemTyped (GF := GF) E prog Γ (.pair e₀ e₁) (.pair τ₀ τ₁) := by
  intro γ
  rw [substMany_pair, wp_pair]
  refine wp_sem_bind (he₀ γ) drop_true fun v₀ => ?_
  simp only [bindVal_val]
  refine wp_sem_bind (sep_elim_left.trans (he₁ γ)) drop_true fun v₁ => ?_
  simp only [bindVal_val, ValInterp]
  iintro ⟨⟨-, #Hv₀⟩, #Hv₁⟩
  imodintro
  iexists v₀, v₁
  isplitr []
  · ipureintro; trivial
  isplitr []
  · iexact Hv₀
  · iexact Hv₁

theorem compat_fst {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
    (he : SemTyped (GF := GF) E prog Γ e (.pair τ₀ τ₁)) :
    SemTyped (GF := GF) E prog Γ (.fst e) τ₀ := by
  intro γ
  rw [substMany_fst, wp_fst]
  refine wp_sem_bind (he γ) drop_true fun v => ?_
  simp only [bindVal_val, ValInterp]
  iintro ⟨-, ⟨%v₀, %v₁, %h, #H₀, -⟩⟩
  subst h
  simp only
  imodintro
  iexact H₀

theorem compat_snd {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
    (he : SemTyped (GF := GF) E prog Γ e (.pair τ₀ τ₁)) :
    SemTyped (GF := GF) E prog Γ (.snd e) τ₁ := by
  intro γ
  rw [substMany_snd, wp_snd]
  refine wp_sem_bind (he γ) drop_true fun v => ?_
  simp only [bindVal_val, ValInterp]
  iintro ⟨-, ⟨%v₀, %v₁, %h, -, #H₁⟩⟩
  subst h
  simp only
  imodintro
  iexact H₁

theorem compat_inl {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
    (he : SemTyped (GF := GF) E prog Γ e τ₀) :
    SemTyped (GF := GF) E prog Γ (.inl e) (.sum τ₀ τ₁) := by
  intro γ
  rw [substMany_inl, wp_inl]
  refine wp_sem_bind (he γ) drop_true fun v => ?_
  simp only [bindVal_val, ValInterp]
  iintro ⟨-, #Hv⟩
  imodintro
  ileft
  iexists v
  isplitr []
  · ipureintro; trivial
  · iexact Hv

theorem compat_inr {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
    (he : SemTyped (GF := GF) E prog Γ e τ₁) :
    SemTyped (GF := GF) E prog Γ (.inr e) (.sum τ₀ τ₁) := by
  intro γ
  rw [substMany_inr, wp_inr]
  refine wp_sem_bind (he γ) drop_true fun v => ?_
  simp only [bindVal_val, ValInterp]
  iintro ⟨-, #Hv⟩
  imodintro
  iright
  iexists v
  isplitr []
  · ipureintro; trivial
  · iexact Hv

theorem compat_matchSum {Γ : TyEnv} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {τ₀ τ₁ τ : Ty}
    (he : SemTyped (GF := GF) E prog Γ e (.sum τ₀ τ₁))
    (he₀ : SemTyped (GF := GF) E prog ((x₀, τ₀) :: Γ) e₀ τ)
    (he₁ : SemTyped (GF := GF) E prog ((x₁, τ₁) :: Γ) e₁ τ) :
    SemTyped (GF := GF) E prog Γ (.matchSum e x₀ e₀ x₁ e₁) τ := by
  intro γ
  rw [substMany_matchSum, wp_matchSum]
  refine wp_sem_bind (he γ) drop_true fun v => ?_
  simp only [bindVal_val, ValInterp]
  iintro ⟨#HΓ, (⟨%v₀, %h, #Hv⟩ | ⟨%v₁, %h, #Hv⟩)⟩
  · subst h
    simp only [subst_substMany_envDrop]
    iapply (envInterp_cons_intro.trans (he₀ ((x₀, v₀) :: γ)))
    isplitl []
    · iexact HΓ
    · iexact Hv
  · subst h
    simp only [subst_substMany_envDrop]
    iapply (envInterp_cons_intro.trans (he₁ ((x₁, v₁) :: γ)))
    isplitl []
    · iexact HΓ
    · iexact Hv

theorem compat_ite {Γ : TyEnv} {ec et ee : Expr} {τ : Ty}
    (hc : SemTyped (GF := GF) E prog Γ ec .bool)
    (ht : SemTyped (GF := GF) E prog Γ et τ) (he : SemTyped (GF := GF) E prog Γ ee τ) :
    SemTyped (GF := GF) E prog Γ (.ite ec et ee) τ := by
  intro γ
  rw [substMany_ite, wp_ite]
  refine wp_sem_bind (hc γ) drop_true fun v => ?_
  simp only [bindVal_val, ValInterp]
  iintro ⟨#HΓ, %hb⟩
  obtain ⟨b, rfl⟩ := hb
  cases b
  · iapply (he γ); iexact HΓ
  · iapply (ht γ); iexact HΓ

theorem compat_letIn {Γ : TyEnv} {x : Var} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
    (he₁ : SemTyped (GF := GF) E prog Γ e₁ τ₁)
    (he₂ : SemTyped (GF := GF) E prog ((x, τ₁) :: Γ) e₂ τ₂) :
    SemTyped (GF := GF) E prog Γ (.letIn x e₁ e₂) τ₂ := by
  intro γ
  rw [substMany_letIn, wp_letIn]
  refine wp_sem_bind (he₁ γ) drop_true fun v => ?_
  simp only [bindVal_val, subst_substMany_envDrop]
  exact envInterp_cons_intro.trans (he₂ ((x, v) :: γ))

theorem compat_lam {Γ : TyEnv} {x : Var} {body : Expr} {τ_arg τ_ret : Ty}
    (hbody_ty : HasType prog ((x, τ_arg) :: Γ) body τ_ret)
    (hbody : SemTyped (GF := GF) E prog ((x, τ_arg) :: Γ) body τ_ret) :
    SemTyped (GF := GF) E prog Γ (.lam x body) (.fn τ_arg τ_ret) := by
  intro γ
  rw [substMany_lam, wp_lam, RtValInterp_val, ValInterp_fn]
  iintro #HΓ
  ihave %hγ := envInterp_envTyped (E := E) Γ γ $$ HΓ
  imodintro
  iexists x, (body.substMany (envDrop x γ))
  isplitr []
  · ipureintro; exact ⟨rfl, hasType_substMany_envDrop hbody_ty hγ⟩
  · iintro !> %va #Hva
    rw [subst_substMany_envDrop]
    iapply (envInterp_cons_intro.trans (hbody ((x, va) :: γ)))
    isplitl []
    · iexact HΓ
    · iexact Hva

theorem compat_app {Γ : TyEnv} {ef ea : Expr} {τ_arg τ_ret : Ty}
    (hf : SemTyped (GF := GF) E prog Γ ef (.fn τ_arg τ_ret))
    (ha : SemTyped (GF := GF) E prog Γ ea τ_arg) :
    SemTyped (GF := GF) E prog Γ (.app ef ea) τ_ret := by
  intro γ
  rw [substMany_app, wp_app]
  refine wp_sem_bind (hf γ) drop_true fun vf => ?_
  simp only [bindVal_val]
  refine wp_sem_bind (sep_elim_left.trans (ha γ)) drop_true fun va => ?_
  simp only [bindVal_val, ValInterp_fn]
  iintro ⟨⟨-, ⟨%x, %body, %h, #Hf⟩⟩, #Ha⟩
  obtain ⟨rfl, -⟩ := h
  iapply Hf
  iexact Ha

theorem compat_loop {Γ : TyEnv} {e_init e_body : Expr} {x : Var} {τ_acc τ : Ty}
    (hinit : SemTyped (GF := GF) E prog Γ e_init τ_acc)
    (hbody : SemTyped (GF := GF) E prog ((x, τ_acc) :: Γ) e_body (.sum τ_acc τ)) :
    SemTyped (GF := GF) E prog Γ (.loop e_init x e_body) τ := by
  intro γ
  -- One loop iteration re-establishes the invariant `ValInterp E prog τ_acc` (or exits with `τ`).
  have hstep : ∀ v, EnvInterp (GF := GF) E prog Γ γ ∗ ValInterp E prog τ_acc v ⊢
      wp E prog ((e_body.substMany (envDrop x γ)).subst x v) (bindVal (RtValInterp E prog τ)
        fun v_step => match v_step with
          | .inr v_out => RtValInterp E prog τ (.val v_out)
          | .inl v_next => ValInterp E prog τ_acc v_next
          | _ => iprop(False)) := by
    intro v
    rw [subst_substMany_envDrop]
    refine (envInterp_cons_intro.trans (hbody ((x, v) :: γ))).trans (wp_mono fun r => ?_)
    cases r with
    | panic => exact .rfl
    | val w =>
      simp only [bindVal_val, ValInterp]
      iintro (⟨%w₀, %h, #H⟩ | ⟨%w₁, %h, #H⟩)
      · subst h; iexact H
      · subst h; iexact H
  have hbind := wp_bind_fillItem (E := E) (prog := prog)
    (EctxItem.loopInit x (e_body.substMany (envDrop x γ)))
    (e_init.substMany γ) (RtValInterp (GF := GF) E prog τ)
  simp only [EctxItem.fillItem] at hbind
  rw [substMany_loop, hbind]
  refine wp_sem_bind (hinit γ) drop_true fun v_init => ?_
  simp only [bindVal_val]
  iintro ⟨#HΓ, Hv⟩
  iapply (wp_loop_inv' (ValInterp E prog τ_acc) x (e_body.substMany (envDrop x γ))
    (RtValInterp E prog τ)) $$ [] %v_init Hv
  iintro !> %v Hv'
  iapply (hstep v)
  isplitl []
  · iexact HΓ
  · iexact Hv'

/-- Semantic evaluation of argument lists (left to right, panics bubble). -/
theorem wpArgs_of_semTyped {Γ : TyEnv} {γ : List (Var × Val)} :
    ∀ {args : List Expr} {τs : List Ty}, SemTypedArgs GF E prog Γ args τs →
    ∀ {Φ : Post GF} {K : List Val → IProp GF},
      (EnvInterp E prog Γ γ ⊢ Φ .panic) →
      (∀ vs, HLLC.List.Forall₂ (ValHasType prog) vs τs → EnvInterp E prog Γ γ ⊢ |={E}=> K vs) →
      EnvInterp E prog Γ γ ⊢ wpArgs E prog (args.map (·.substMany γ)) Φ K
  | [], [], .nil, _, _, _, hK => by
    rw [List.map_nil, wpArgs_nil]; exact hK [] .nil
  | _ :: _, _ :: _, .cons (τ := τ) he hes, _, K, hΦ, hK => by
    rw [List.map_cons, wpArgs_cons]
    refine wp_sem_bind (he γ) hΦ fun v => ?_
    simp only [bindVal_val]
    iintro ⟨#HΓ, Hv⟩
    ihave %hv := valInterp_hasType (E := E) τ v $$ Hv
    iapply (wpArgs_of_semTyped hes hΦ fun vs hvs => hK (v :: vs) (.cons hv hvs))
    iexact HΓ

/-- Calls: the arguments are evaluated semantically; the (possibly recursive) function body is
    handled by the coinductive type-safety theorem `wp_of_hasType`. -/
theorem compat_call (hprog : ProgWellTyped prog) {Γ : TyEnv} {fn : FunName} {args : List Expr}
    {fd : FunDecl} (hfind : prog.findFun? fn = some fd)
    (hargs : SemTypedArgs GF E prog Γ args (fd.params.map Prod.snd)) :
    SemTyped (GF := GF) E prog Γ (.call fn args) fd.retTy := by
  intro γ
  rw [substMany_call, wp_call]
  refine wpArgs_of_semTyped hargs drop_true fun vs hvs => ?_
  have hlen : fd.params.length = vs.length := by
    have := hvs.length_eq; simp only [List.length_map] at this; omega
  simp only [hfind, hlen, ↓reduceIte, fupd_wp]
  have hwt : HasType prog (fd.params ++ []) fd.body fd.retTy := by
    rw [List.append_nil]; exact hprog fd (Prog.findFun?_mem hfind)
  exact affine.trans (wp_of_hasType hprog (HasType.substMany hwt hvs))

/-! ## 8. The Fundamental Theorem of the Logical Relation -/

mutual
  /-- Syntactic typing implies semantic typing (`Γ ⊢ e : τ → Γ ⊨ e : τ`). -/
  theorem semTyped_of_hasType (hprog : ProgWellTyped prog) {Γ : TyEnv} {e : Expr} {τ : Ty}
      (ht : HasType prog Γ e τ) : SemTyped (GF := GF) E prog Γ e τ := by
    match ht with
    | .val hv => exact compat_val (valInterp_of_hasType hprog hv)
    | .var hlook => exact compat_var hlook
    | .unop he hop => exact compat_unop hprog (semTyped_of_hasType hprog he) hop
    | .binop he₀ he₁ hop =>
      exact compat_binop hprog (semTyped_of_hasType hprog he₀) (semTyped_of_hasType hprog he₁) hop
    | .pair he₀ he₁ => exact compat_pair (semTyped_of_hasType hprog he₀) (semTyped_of_hasType hprog he₁)
    | .fst he => exact compat_fst (semTyped_of_hasType hprog he)
    | .snd he => exact compat_snd (semTyped_of_hasType hprog he)
    | .inl he => exact compat_inl (semTyped_of_hasType hprog he)
    | .inr he => exact compat_inr (semTyped_of_hasType hprog he)
    | .matchSum he he₀ he₁ =>
      exact compat_matchSum (semTyped_of_hasType hprog he) (semTyped_of_hasType hprog he₀)
        (semTyped_of_hasType hprog he₁)
    | .ite hc ht' he' =>
      exact compat_ite (semTyped_of_hasType hprog hc) (semTyped_of_hasType hprog ht')
        (semTyped_of_hasType hprog he')
    | .letIn he₁ he₂ => exact compat_letIn (semTyped_of_hasType hprog he₁) (semTyped_of_hasType hprog he₂)
    | .lam hbody => exact compat_lam hbody (semTyped_of_hasType hprog hbody)
    | .app hef hea => exact compat_app (semTyped_of_hasType hprog hef) (semTyped_of_hasType hprog hea)
    | .call hfind hargs => exact compat_call hprog hfind (semTypedArgs_of_argsHaveType hprog hargs)
    | .loop hinit hbody =>
      exact compat_loop (semTyped_of_hasType hprog hinit) (semTyped_of_hasType hprog hbody)
    | .panic => exact compat_panic

  theorem semTypedArgs_of_argsHaveType (hprog : ProgWellTyped prog) {Γ : TyEnv} {es : List Expr}
      {τs : List Ty} (hes : ArgsHaveType prog Γ es τs) : SemTypedArgs GF E prog Γ es τs := by
    match hes with
    | .nil => exact .nil
    | .cons he hes => exact .cons (semTyped_of_hasType hprog he) (semTypedArgs_of_argsHaveType hprog hes)
end

/-- **Fundamental Theorem of the Logical Relation (open terms)**. -/
theorem hasType_fundamental (hprog : ProgWellTyped prog) {Γ : TyEnv} {e : Expr} {τ : Ty}
    (ht : HasType prog Γ e τ) (γ : List (Var × Val)) :
    EnvInterp E prog Γ γ ⊢@{IProp GF} wp E prog (e.substMany γ) (RtValInterp E prog τ) :=
  semTyped_of_hasType hprog ht γ

/-- **Fundamental Theorem of the Logical Relation (closed terms)**. -/
theorem hasType_fundamental_closed (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (ht : HasType prog [] e τ) :
    ⊢@{IProp GF} wp E prog e (RtValInterp E prog τ) :=
  hasType_fundamental hprog ht []

end SemanticTyping

end LeanDev.HLLC.Iris
