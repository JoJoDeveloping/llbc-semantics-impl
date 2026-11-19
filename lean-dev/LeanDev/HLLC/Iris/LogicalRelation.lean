/-
  Direct Coinductive Type Safety and a Unary Logical Relation for `HLLC`
  (`LeanDev/HLLC/Iris/LogicalRelation.lean`).

  1. **Syntactic type safety via `wp` (`wp_of_hasType`)**: every closed well-typed expression of a
     well-typed program satisfies `wp E prog e (fun r => <affine> ⌜RtValHasType prog r τ⌝)` in
     `IProp GF` (`[InvGS_gen hlc GF]`). A one-epoch structural lemma (`wpStep_of_hasType`, by
     recursion on `synSize`) handles all non-jumping constructs, and the recursive jumps (`app`,
     `call`, `loop` back-edges) are closed by `wp_coind_indexed` over the index type
     `TypedExpr prog` of closed well-typed expressions.
  2. **Unary semantic logical relation** (`ValInterp`, `RtValInterp`, `ExprInterp`, `EnvInterp`),
     its agreement with syntactic value typing, the semantic compatibility lemmas, and the
     fundamental theorem (`hasType_fundamental`, `hasType_fundamental_closed`).
-/
import LeanDev.HLLC.Typing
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

/-- Magic-free predicate for runtime outcomes. -/
def RtVal.hasNoMagic : RtVal → Bool
  | .val v => v.hasNoMagic
  | .panic => true

@[simp] theorem RtVal.hasNoMagic_val (v : Val) : (RtVal.val v).hasNoMagic = v.hasNoMagic := rfl
@[simp] theorem RtVal.hasNoMagic_panic : RtVal.panic.hasNoMagic = true := rfl

private theorem evalUnOp_hasNoMagic {op : UnOp} {v v' : Val} (h : evalUnOp op v = some v') :
    v'.hasNoMagic = true := by
  unfold evalUnOp at h
  split at h <;> cases h <;> rfl

private theorem evalBinOp_hasNoMagic {op : BinOp} {v₀ v₁ v' : Val}
    (h : evalBinOp op v₀ v₁ = some v') :
    v'.hasNoMagic = true := by
  unfold evalBinOp at h
  split at h <;> cases h <;> rfl

/-- Index type of the type-safety coinduction: closed well-typed expressions. -/
abbrev TypedExpr (prog : Prog) := { p : Expr × Ty // HasType prog [] p.1 p.2 }

/-- Index type for magic-free type-safety coinduction. -/
private abbrev TypedNoMagicExpr (prog : Prog) :=
  { p : Expr × Ty // HasType prog [] p.1 p.2 ∧ p.1.hasNoMagic = true }

/-! ## 2. One-Epoch Structural Type Safety (`wpStep_of_hasType`) -/

section WpStepTyped

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- Opaque Prop wrapper around `P ⊢ Q` so Lean's mutual well-founded equation compiler never
    runs `whnf` on `BIBase.Entails` over `IProp GF`. -/
private structure HoldTS (P Q : IProp GF) : Prop where
  out : P ⊢ Q

mutual
  private theorem wpStep_of_hasType_aux (hprog : ProgWellTyped prog) (hno_prog : prog.hasNoMagic = true)
      {k : Cont GF} {P : IProp GF}
      (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ → e.hasNoMagic = true →
        (∀ r, RtValHasType prog r τ → r.hasNoMagic = true → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
      {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) (hno_e : e.hasNoMagic = true) {Φ : Post GF}
      (hΦ : ∀ r, RtValHasType prog r τ → r.hasNoMagic = true → P ⊢ |={E}=> Φ r) :
      HoldTS P (wpStep MagicSpecs.empty E prog k e Φ) := by
    match e, ht with
    | .val v, .val hv =>
      refine ⟨?_⟩; rw [wpStep_val]
      simp only [Expr.hasNoMagic_val] at hno_e
      exact hΦ _ hv hno_e
    | .var _, .var hlook => simp at hlook
    | .panic, .panic => refine ⟨?_⟩; rw [wpStep_panic]; exact hΦ _ trivial rfl
    | .ub, .ub =>
      simp only [Expr.hasNoMagic_ub] at hno_e
      cases hno_e
    | .lam _ _, .lam hbody =>
      refine ⟨?_⟩; rw [wpStep_lam]
      simp only [Expr.hasNoMagic_lam] at hno_e
      exact hΦ _ (.lam hbody) hno_e
    | .unop op e₀, .unop he hop =>
      simp only [Expr.hasNoMagic_unop] at hno_e
      refine ⟨?_⟩; rw [wpStep_unop]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he hno_e fun r hr _ => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v =>
        obtain ⟨v', hev, hv'⟩ := UnOpHasType.eval_sound hop hr
        simp only [bindVal_val, hev, fupd_idem_eq]
        exact hΦ _ hv' (evalUnOp_hasNoMagic hev)
    | .binop op e₀ e₁, .binop he₀ he₁ hop =>
      simp only [Expr.hasNoMagic_binop, Bool.and_eq_true] at hno_e
      refine ⟨?_⟩; rw [wpStep_binop]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he₀ hno_e.1 fun r₀ hr₀ _ => ?_).out
      cases r₀ with
      | panic => exact hΦ .panic trivial rfl
      | val v₀ =>
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hno_prog hk he₁ hno_e.2 fun r₁ hr₁ _ => ?_).out
        cases r₁ with
        | panic => exact hΦ .panic trivial rfl
        | val v₁ =>
          obtain ⟨v', hev, hv'⟩ := BinOpHasType.eval_sound hop hr₀ hr₁
          simp only [bindVal_val, hev, fupd_idem_eq]
          exact hΦ _ hv' (evalBinOp_hasNoMagic hev)
    | .pair e₀ e₁, .pair he₀ he₁ =>
      simp only [Expr.hasNoMagic_pair, Bool.and_eq_true] at hno_e
      refine ⟨?_⟩; rw [wpStep_pair]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he₀ hno_e.1 fun r₀ hr₀ hno₀ => ?_).out
      cases r₀ with
      | panic => exact hΦ .panic trivial rfl
      | val v₀ =>
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hno_prog hk he₁ hno_e.2 fun r₁ hr₁ hno₁ => ?_).out
        cases r₁ with
        | panic => exact hΦ .panic trivial rfl
        | val v₁ =>
          simp only [RtVal.hasNoMagic_val] at hno₀ hno₁
          simp only [bindVal_val, fupd_idem_eq]
          exact hΦ _ (.pair hr₀ hr₁) (by simp [Val.hasNoMagic_pair, hno₀, hno₁])
    | .fst e₀, .fst he =>
      simp only [Expr.hasNoMagic_fst] at hno_e
      refine ⟨?_⟩; rw [wpStep_fst]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he hno_e fun r hr hno_r => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v =>
        obtain ⟨v₀, v₁, rfl, hv₀, _⟩ := ValHasType.canonical_pair hr
        simp only [RtVal.hasNoMagic_val, Val.hasNoMagic_pair, Bool.and_eq_true] at hno_r
        simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ hv₀ hno_r.1
    | .snd e₀, .snd he =>
      simp only [Expr.hasNoMagic_snd] at hno_e
      refine ⟨?_⟩; rw [wpStep_snd]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he hno_e fun r hr hno_r => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v =>
        obtain ⟨v₀, v₁, rfl, _, hv₁⟩ := ValHasType.canonical_pair hr
        simp only [RtVal.hasNoMagic_val, Val.hasNoMagic_pair, Bool.and_eq_true] at hno_r
        simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ hv₁ hno_r.2
    | .inl e₀, .inl he =>
      simp only [Expr.hasNoMagic_inl] at hno_e
      refine ⟨?_⟩; rw [wpStep_inl]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he hno_e fun r hr hno_r => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v => simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ (.inl hr) hno_r
    | .inr e₀, .inr he =>
      simp only [Expr.hasNoMagic_inr] at hno_e
      refine ⟨?_⟩; rw [wpStep_inr]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he hno_e fun r hr hno_r => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v => simp only [bindVal_val, fupd_idem_eq]; exact hΦ _ (.inr hr) hno_r
    | .matchSum e₀ x₀ e_inl x₁ e_inr, .matchSum he he₀ he₁ =>
      simp only [Expr.hasNoMagic_matchSum, Bool.and_eq_true] at hno_e
      refine ⟨?_⟩; rw [wpStep_matchSum]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he hno_e.1.1 fun r hr hno_r => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v =>
        rcases ValHasType.canonical_sum hr with ⟨v₀, rfl, hv₀⟩ | ⟨v₁, rfl, hv₁⟩
        · simp only [RtVal.hasNoMagic_val, Val.hasNoMagic_inl] at hno_r
          simp only [bindVal_val, fupd_wpStep]
          exact (wpStep_of_hasType_aux hprog hno_prog hk (HasType.subst he₀ hv₀)
            (by simp [Expr.hasNoMagic_subst hno_r, hno_e.1.2]) hΦ).out
        · simp only [RtVal.hasNoMagic_val, Val.hasNoMagic_inr] at hno_r
          simp only [bindVal_val, fupd_wpStep]
          exact (wpStep_of_hasType_aux hprog hno_prog hk (HasType.subst he₁ hv₁)
            (by simp [Expr.hasNoMagic_subst hno_r, hno_e.2]) hΦ).out
    | .ite ec et ee, .ite hc ht' he' =>
      simp only [Expr.hasNoMagic_ite, Bool.and_eq_true] at hno_e
      refine ⟨?_⟩; rw [wpStep_ite]
      refine (wpStep_of_hasType_aux hprog hno_prog hk hc hno_e.1.1 fun r hr _ => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v =>
        obtain ⟨b, rfl⟩ := ValHasType.canonical_bool hr
        cases b
        · simp only [bindVal_val, fupd_wpStep]
          exact (wpStep_of_hasType_aux hprog hno_prog hk he' hno_e.2 hΦ).out
        · simp only [bindVal_val, fupd_wpStep]
          exact (wpStep_of_hasType_aux hprog hno_prog hk ht' hno_e.1.2 hΦ).out
    | .letIn x e₁ e₂, .letIn he₁ he₂ =>
      simp only [Expr.hasNoMagic_letIn, Bool.and_eq_true] at hno_e
      refine ⟨?_⟩; rw [wpStep_letIn]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he₁ hno_e.1 fun r hr hno_r => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v =>
        simp only [RtVal.hasNoMagic_val] at hno_r
        simp only [bindVal_val, fupd_wpStep]
        exact (wpStep_of_hasType_aux hprog hno_prog hk (HasType.subst he₂ hr)
          (by simp [Expr.hasNoMagic_subst hno_r, hno_e.2]) hΦ).out
    | .app ef ea, .app hef hea =>
      simp only [Expr.hasNoMagic_app, Bool.and_eq_true] at hno_e
      refine ⟨?_⟩; rw [wpStep_app]
      refine (wpStep_of_hasType_aux hprog hno_prog hk hef hno_e.1 fun rf hrf hno_f => ?_).out
      cases rf with
      | panic => exact hΦ .panic trivial rfl
      | val vf =>
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hno_prog hk hea hno_e.2 fun ra hra hno_a => ?_).out
        cases ra with
        | panic => exact hΦ .panic trivial rfl
        | val va =>
          obtain ⟨x, body, rfl, hbody⟩ := ValHasType.canonical_fn hrf
          simp only [RtVal.hasNoMagic_val, Val.hasNoMagic_lam] at hno_f hno_a
          simp only [bindVal_val, fupd_idem_eq]
          exact (hk (HasType.subst hbody hra)
            (by simp [Expr.hasNoMagic_subst hno_a, hno_f]) hΦ).trans fupd_intro
    | .call fn args, .call (fd := fd) hfind hargs =>
      simp only [Expr.hasNoMagic_call] at hno_e
      refine ⟨?_⟩; rw [wpStep_call]
      refine (wpStepArgs_of_argsHaveType_aux hprog hno_prog hk hargs hno_e
        (hΦ .panic trivial rfl) fun vs hvs hvs_no => ?_).out
      have hlen : fd.params.length = vs.length := by
        have := hvs.length_eq; simp only [List.length_map] at this; omega
      simp only [hfind, hlen, ↓reduceIte, fupd_idem_eq]
      have hwt : HasType prog (fd.params ++ []) fd.body fd.retTy := by
        rw [List.append_nil]; exact hprog fd (Prog.findFun?_mem hfind)
      have hfd_no := Prog.hasNoMagic_findFun? hno_prog hfind
      exact (hk (HasType.substMany hwt hvs)
        (by rw [Expr.hasNoMagic_substMany_zip _ _ _ hvs_no]; exact hfd_no) hΦ).trans fupd_intro
    | .magic _ _ _, .magic _ =>
      simp only [Expr.hasNoMagic_magic] at hno_e
      cases hno_e
    | .loop e_init x_acc e_body, .loop hinit hbody =>
      simp only [Expr.hasNoMagic_loop, Bool.and_eq_true] at hno_e
      refine ⟨?_⟩; rw [wpStep_loop]
      refine (wpStep_of_hasType_aux hprog hno_prog hk hinit hno_e.1 fun r hr hno_i => ?_).out
      cases r with
      | panic => exact hΦ .panic trivial rfl
      | val v_init =>
        simp only [RtVal.hasNoMagic_val] at hno_i
        simp only [bindVal_val, fupd_wpStep]
        refine (wpStep_of_hasType_aux hprog hno_prog hk (HasType.subst hbody hr)
          (by simp [Expr.hasNoMagic_subst hno_i, hno_e.2]) fun r' hr' hno_s => ?_).out
        cases r' with
        | panic => exact hΦ .panic trivial rfl
        | val v_step =>
          rcases ValHasType.canonical_sum hr' with ⟨v_next, rfl, hv_next⟩ | ⟨v_out, rfl, hv_out⟩
          · simp only [RtVal.hasNoMagic_val, Val.hasNoMagic_inl] at hno_s
            simp only [bindVal_val, fupd_idem_eq]
            exact (hk (HasType.loop (HasType.val hv_next) hbody)
              (by simp [Expr.hasNoMagic_loop, hno_s, hno_e.2]) hΦ).trans fupd_intro
          · simp only [RtVal.hasNoMagic_val, Val.hasNoMagic_inr] at hno_s
            simp only [bindVal_val, fupd_idem_eq]
            exact hΦ _ hv_out hno_s
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem wpStepArgs_of_argsHaveType_aux (hprog : ProgWellTyped prog)
      (hno_prog : prog.hasNoMagic = true)
      {k : Cont GF} {P : IProp GF}
      (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ → e.hasNoMagic = true →
        (∀ r, RtValHasType prog r τ → r.hasNoMagic = true → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
      {es : List Expr} {τs : List Ty} (hes : ArgsHaveType prog [] es τs)
      (hno_es : Expr.hasNoMagicList es = true)
      {Φ : Post GF} {K : List Val → IProp GF}
      (hΦ : P ⊢ |={E}=> Φ .panic)
      (hK : ∀ vs, HLLC.List.Forall₂ (ValHasType prog) vs τs →
        (∀ v ∈ vs, v.hasNoMagic = true) → P ⊢ |={E}=> K vs) :
      HoldTS P (wpStepArgs MagicSpecs.empty E prog k es Φ K) := by
    match es, hes with
    | [], .nil =>
      refine ⟨?_⟩; rw [wpStepArgs_nil]
      exact hK [] .nil (fun _ hmem => by cases hmem)
    | _ :: _, .cons he hrest =>
      simp only [Expr.hasNoMagicList_cons, Bool.and_eq_true] at hno_es
      refine ⟨?_⟩; rw [wpStepArgs_cons]
      refine (wpStep_of_hasType_aux hprog hno_prog hk he hno_es.1 fun r hr hno_r => ?_).out
      cases r with
      | panic => exact hΦ
      | val v =>
        simp only [RtVal.hasNoMagic_val] at hno_r
        simp only [bindVal_val, fupd_wpStepArgs]
        exact (wpStepArgs_of_argsHaveType_aux hprog hno_prog hk hrest hno_es.2 hΦ
          fun vs hvs hvs_no => hK (v :: vs) (.cons hr hvs) fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hmem
            · exact hno_r
            · exact hvs_no w hmem).out
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- **One-epoch type safety**: for any continuation `k` that is type-safe from context `P`
    (`hk`), every magic-free closed well-typed `e : τ` in a magic-free well-typed program
    satisfies `wpStep MagicSpecs.empty E prog k e Φ` from `P`. -/
theorem wpStep_of_hasType (hprog : ProgWellTyped prog) {k : Cont GF} {P : IProp GF}
    (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ → e.hasNoMagic = true →
      (∀ r, RtValHasType prog r τ → r.hasNoMagic = true → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
    {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) {Φ : Post GF}
    (hΦ : ∀ r, RtValHasType prog r τ → r.hasNoMagic = true → P ⊢ |={E}=> Φ r)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_e : e.hasNoMagic = Bool.true := by first | rfl | decide) :
    P ⊢ wpStep MagicSpecs.empty E prog k e Φ :=
  (wpStep_of_hasType_aux hprog hno_prog hk ht hno_e hΦ).out

/-- Argument-list companion of `wpStep_of_hasType`. -/
theorem wpStepArgs_of_argsHaveType (hprog : ProgWellTyped prog) {k : Cont GF} {P : IProp GF}
    (hk : ∀ {e : Expr} {τ : Ty} {Φ : Post GF}, HasType prog [] e τ → e.hasNoMagic = true →
      (∀ r, RtValHasType prog r τ → r.hasNoMagic = true → P ⊢ |={E}=> Φ r) → P ⊢ k e Φ)
    {es : List Expr} {τs : List Ty} (hes : ArgsHaveType prog [] es τs)
    {Φ : Post GF} {K : List Val → IProp GF}
    (hΦ : P ⊢ |={E}=> Φ .panic)
    (hK : ∀ vs, HLLC.List.Forall₂ (ValHasType prog) vs τs →
      (∀ v ∈ vs, v.hasNoMagic = true) → P ⊢ |={E}=> K vs)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_es : Expr.hasNoMagicList es = Bool.true := by first | rfl | decide) :
    P ⊢ wpStepArgs MagicSpecs.empty E prog k es Φ K :=
  (wpStepArgs_of_argsHaveType_aux hprog hno_prog hk hes hno_es hΦ hK).out

/-- The coinductive hypothesis of the type-safety knot: `rec_k` is type-safe on every magic-free
    closed well-typed expression. -/
private abbrev RecSpec (E : CoPset) (prog : Prog) (rec_k : Cont GF) : IProp GF :=
  iprop(∀ (j : TypedNoMagicExpr prog) (Φ : Post GF),
    emp -∗ (∀ r, <affine> ⌜RtValHasType prog r j.1.2 ∧ r.hasNoMagic = true⌝ ={E}=∗ Φ r) -∗
      rec_k j.1.1 Φ)

/-- One coinduction epoch: under the (persistent) coinductive hypothesis, every magic-free closed
    well-typed expression satisfies `wpStep MagicSpecs.empty E prog rec_k`. -/
private theorem wpStep_of_hasType_rec (hprog : ProgWellTyped prog) (hno_prog : prog.hasNoMagic = true)
    (rec_k : Cont GF) {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) (hno_e : e.hasNoMagic = true) :
    iprop(□ RecSpec E prog rec_k) ⊢
      wpStep MagicSpecs.empty E prog rec_k e
        (fun r => iprop(<affine> ⌜RtValHasType prog r τ ∧ r.hasNoMagic = true⌝)) := by
  refine wpStep_of_hasType hprog (fun {e' τ' Φ} ht' hno' hΦ => ?_) ht (fun r hr hno_r => ?_)
    hno_prog hno_e
  · iintro #H
    iapply H $$ %(⟨(e', τ'), ht', hno'⟩ : TypedNoMagicExpr prog) %Φ
    · iempintro
    · iintro %r ⟨%hr, %hno_r⟩
      iapply (hΦ r hr hno_r)
      iintro !>
      iexact H
  · iintro #_
    imodintro
    ipureintro
    exact ⟨hr, hno_r⟩

/-- **Pure-postcondition type safety** (internal): closes the coinductive knot of
    `wpStep_of_hasType` with `wp_coind_indexed` over `TypedNoMagicExpr prog`. -/
private theorem wp_of_hasType_pure (hprog : ProgWellTyped prog) (hno_prog : prog.hasNoMagic = true)
    {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) (hno_e : e.hasNoMagic = true) :
    ⊢@{IProp GF} wp E prog e (fun r => iprop(<affine> ⌜RtValHasType prog r τ ∧ r.hasNoMagic = true⌝)) := by
  iapply (wp_coind_indexed (GF := GF) (E := E) (prog := prog) (ι := TypedNoMagicExpr prog)
    (fun i => i.1.1) (fun _ => iprop(emp))
    (fun i r => iprop(<affine> ⌜RtValHasType prog r i.1.2 ∧ r.hasNoMagic = true⌝)))
    $$ [] %(⟨(e, τ), ht, hno_e⟩ : TypedNoMagicExpr prog)
  · iintro !> %rec_k %_ #_ #Hrec %i -
    iapply (wpStep_of_hasType_rec hprog hno_prog rec_k i.2.1 i.2.2)
    iintro !>
    iexact Hrec
  · iempintro

end WpStepTyped

/-! ## 3. The Unary Logical Relation (`ValInterp`, `RtValInterp`, `ExprInterp`) -/

section LogicalRelation

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- **Semantic value interpretation** `⟦τ⟧ : Val → IProp GF`, by structural recursion on `τ`.
    Function values must be (syntactically typed, magic-free) lambdas whose body, after substituting
    any semantically well-typed argument, satisfies `wp E` with the result interpretation. -/
def ValInterp (E : CoPset) (prog : Prog) : Ty → Val → IProp GF
  | .bool, v => iprop(<affine> ⌜∃ b : Bool, v = .lit (.bool b)⌝)
  | .int, v => iprop(<affine> ⌜∃ n : Int, v = .lit (.int n)⌝)
  | .unit, v => iprop(<affine> ⌜v = .lit .unit⌝)
  | .rawPtr _, v => iprop(<affine> ⌜∃ bi off : Nat, v = .rawPtr bi off⌝)
  | .pair τ₀ τ₁, v =>
      iprop(∃ v₀ v₁, <affine> ⌜v = .pair v₀ v₁⌝ ∗ ValInterp E prog τ₀ v₀ ∗ ValInterp E prog τ₁ v₁)
  | .sum τ₀ τ₁, v =>
      iprop((∃ v₀, <affine> ⌜v = .inl v₀⌝ ∗ ValInterp E prog τ₀ v₀) ∨
            (∃ v₁, <affine> ⌜v = .inr v₁⌝ ∗ ValInterp E prog τ₁ v₁))
  | .fn τ_arg τ_ret, v =>
      iprop(∃ x body, <affine> ⌜v = .lam x body ∧ HasType prog [(x, τ_arg)] body τ_ret ∧ body.hasNoMagic = true⌝ ∗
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
      iprop(∃ x body, <affine> ⌜v = .lam x body ∧ HasType prog [(x, τ_arg)] body τ_ret ∧ body.hasNoMagic = true⌝ ∗
        □ ∀ va, ValInterp E prog τ_arg va -∗ ExprInterp E prog τ_ret (body.subst x va)) := by
  simp only [ValInterp]

instance ValInterp.instPersistent (τ : Ty) (v : Val) :
    Persistent (ValInterp (GF := GF) E prog τ v) := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ => simp only [ValInterp]; infer_instance
  | pair τ₀ τ₁ ih₀ ih₁ => simp only [ValInterp]; infer_instance
  | sum τ₀ τ₁ ih₀ ih₁ => simp only [ValInterp]; infer_instance
  | fn τ_arg τ_ret _ _ => simp only [ValInterp]; infer_instance

instance ValInterp.instAffine (τ : Ty) (v : Val) :
    Affine (ValInterp (GF := GF) E prog τ v) := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ => simp only [ValInterp]; infer_instance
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
  | rawPtr _ =>
    simp only [ValInterp]
    iintro %h; ipureintro; obtain ⟨bi, off, rfl⟩ := h; exact .rawPtr bi off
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
    ipureintro; obtain ⟨rfl, hb, _⟩ := h; exact .lam hb

/-- Semantically well-typed values are magic-free. -/
theorem valInterp_hasNoMagic (τ : Ty) (v : Val) :
    ValInterp (GF := GF) E prog τ v ⊢ <affine> ⌜v.hasNoMagic = true⌝ := by
  induction τ generalizing v with
  | bool =>
    simp only [ValInterp]
    iintro %h; ipureintro; obtain ⟨b, rfl⟩ := h; rfl
  | int =>
    simp only [ValInterp]
    iintro %h; ipureintro; obtain ⟨n, rfl⟩ := h; rfl
  | unit =>
    simp only [ValInterp]
    iintro %h; ipureintro; subst h; rfl
  | rawPtr _ =>
    simp only [ValInterp]
    iintro %h; ipureintro; obtain ⟨bi, off, rfl⟩ := h; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValInterp]
    iintro ⟨%v₀, %v₁, %h, H₀, H₁⟩
    ihave %h₀ := ih₀ v₀ $$ H₀
    ihave %h₁ := ih₁ v₁ $$ H₁
    ipureintro; subst h; simp [Val.hasNoMagic, h₀, h₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValInterp]
    iintro (⟨%v₀, %h, H⟩ | ⟨%v₁, %h, H⟩)
    · ihave %h' := ih₀ v₀ $$ H
      ipureintro; subst h; exact h'
    · ihave %h' := ih₁ v₁ $$ H
      ipureintro; subst h; exact h'
  | fn τ_arg τ_ret _ _ =>
    simp only [ValInterp]
    iintro ⟨%x, %body, %h, -⟩
    ipureintro; obtain ⟨rfl, _, hno⟩ := h; exact hno

/-- Pure outcome typing implies the semantic outcome interpretation, given that pure value typing
    implies the semantic value interpretation at `τ`. -/
private theorem rtValInterp_of_affine {τ : Ty}
    (ih : ∀ {w : Val}, ValHasType prog w τ → w.hasNoMagic = true → ⊢@{IProp GF} ValInterp E prog τ w)
    (r : RtVal) :
    iprop(<affine> ⌜RtValHasType prog r τ ∧ r.hasNoMagic = true⌝) ⊢@{IProp GF} RtValInterp E prog τ r := by
  cases r with
  | panic => simp only [RtValInterp, bindVal]; iintro -; ipureintro; trivial
  | val w => rw [RtValInterp_val]; iintro ⟨%hw, %hno⟩; iapply (ih hw hno)

/-- Syntactically well-typed magic-free values are semantically well-typed (in a magic-free well-typed program). -/
theorem valInterp_of_hasType (hprog : ProgWellTyped prog) {τ : Ty} {v : Val}
    (h : ValHasType prog v τ)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_v : v.hasNoMagic = Bool.true := by first | rfl | decide) :
    ⊢@{IProp GF} ValInterp E prog τ v := by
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
  | rawPtr _ =>
    cases h with
    | rawPtr bi off =>
      simp only [ValInterp]; ipureintro; exact ⟨bi, off, rfl⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
    obtain ⟨v₀, v₁, rfl, h₀, h₁⟩ := h.canonical_pair
    simp only [Val.hasNoMagic_pair, Bool.and_eq_true] at hno_v
    simp only [ValInterp]
    ihave H₀ := ih₀ h₀ hno_v.1
    ihave H₁ := ih₁ h₁ hno_v.2
    iexists v₀, v₁
    isplitr [H₀ H₁]
    · ipureintro; rfl
    isplitl [H₀]
    · iexact H₀
    · iexact H₁
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValInterp]
    rcases h.canonical_sum with ⟨v₀, rfl, h₀⟩ | ⟨v₁, rfl, h₀⟩
    · simp only [Val.hasNoMagic_inl] at hno_v
      ihave H := ih₀ h₀ hno_v
      ileft; iexists v₀
      isplitr [H]
      · ipureintro; rfl
      · iexact H
    · simp only [Val.hasNoMagic_inr] at hno_v
      ihave H := ih₁ h₀ hno_v
      iright; iexists v₁
      isplitr [H]
      · ipureintro; rfl
      · iexact H
  | fn τ_arg τ_ret _ ih_ret =>
    obtain ⟨x, body, rfl, hb⟩ := h.canonical_fn
    simp only [Val.hasNoMagic_lam] at hno_v
    simp only [ValInterp]
    iexists x, body
    isplitr []
    · ipureintro; exact ⟨rfl, hb, hno_v⟩
    iintro !> %va #Hva
    ihave %hva := valInterp_hasType (E := E) τ_arg va $$ Hva
    ihave %hva_no := valInterp_hasNoMagic (E := E) τ_arg va $$ Hva
    iapply (wp_mono (rtValInterp_of_affine fun hw hno_w => ih_ret hw hno_w))
    iapply (wp_of_hasType_pure hprog hno_prog (HasType.subst hb hva)
      (by simp [Expr.hasNoMagic_subst hva_no, hno_v]))

/-- **Semantic and syntactic value typing agree** (in a magic-free well-typed program, for magic-free values). -/
theorem valInterp_iff (hprog : ProgWellTyped prog) (τ : Ty) (v : Val)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_v : v.hasNoMagic = Bool.true := by first | rfl | decide) :
    ValInterp (GF := GF) E prog τ v ⊣⊢ <affine> ⌜ValHasType prog v τ⌝ :=
  ⟨valInterp_hasType τ v, by iintro %h; iapply (valInterp_of_hasType hprog h hno_prog hno_v)⟩

/-- **Semantic and syntactic outcome typing agree** (in a magic-free well-typed program, for magic-free outcomes). -/
theorem rtValInterp_iff (hprog : ProgWellTyped prog) (τ : Ty) (r : RtVal)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_r : r.hasNoMagic = Bool.true := by first | rfl | decide) :
    RtValInterp (GF := GF) E prog τ r ⊣⊢ <affine> ⌜RtValHasType prog r τ⌝ := by
  cases r with
  | panic => exact ⟨.rfl, .rfl⟩
  | val v => exact valInterp_iff hprog τ v hno_prog hno_r

/-- **Type safety in Iris (`wp_of_hasType`)**: every magic-free closed well-typed expression of a
    magic-free well-typed program is in the expression interpretation of its type, in `IProp GF`.
    Proved by a direct coinduction on `wp` (no fuel, no `StepEval`). -/
theorem wp_of_hasType (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (ht : HasType prog [] e τ)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_e : e.hasNoMagic = Bool.true := by first | rfl | decide) :
    ⊢@{IProp GF} wp E prog e (RtValInterp E prog τ) :=
  (wp_of_hasType_pure hprog hno_prog ht hno_e).trans
    (wp_mono fun _ => rtValInterp_of_affine (fun hw hno_w => valInterp_of_hasType hprog hw hno_prog hno_w) _)

/-- `wp_of_hasType`, phrased with `ExprInterp`. -/
theorem exprInterp_of_hasType (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (ht : HasType prog [] e τ)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_e : e.hasNoMagic = Bool.true := by first | rfl | decide) :
    ⊢@{IProp GF} ExprInterp E prog τ e :=
  wp_of_hasType hprog ht hno_prog hno_e

end LogicalRelation

/-! ## 4. Closing Substitutions -/

section ClosingSubst

/-- Remove all bindings of `y` from a closing substitution (what `subst` does under a binder `y`). -/
def envDrop (y : Var) (γ : List (Var × Val)) : List (Var × Val) :=
  γ.filter (fun p => !(y == p.1))

@[simp] theorem envDrop_nil (y : Var) : envDrop y [] = [] := rfl

theorem envDrop_cons (y z : Var) (w : Val) (γ : List (Var × Val)) :
    envDrop y ((z, w) :: γ) = if y == z then envDrop y γ else (z, w) :: envDrop y γ := by
  by_cases h : y = z <;> simp [envDrop, h]

theorem envDrop_mem {y : Var} {γ : List (Var × Val)} {p : Var × Val}
    (hp : p ∈ envDrop y γ) : p ∈ γ := by
  simp only [envDrop, List.mem_filter] at hp
  exact hp.1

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

theorem substMany_ub (γ : List (Var × Val)) : Expr.ub.substMany γ = .ub :=
  Expr.substMany_ub γ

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

theorem substMany_magic (op : MagicName) (τ : Ty) (args : List Expr) (γ : List (Var × Val)) :
    (Expr.magic op τ args).substMany γ = .magic op τ (args.map (·.substMany γ)) := by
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

/-- Semantically closing substitutions contain only magic-free values. -/
theorem envInterp_hasNoMagic (Γ : TyEnv) (γ : List (Var × Val)) :
    EnvInterp (GF := GF) E prog Γ γ ⊢ <affine> ⌜∀ p ∈ γ, p.2.hasNoMagic = true⌝ := by
  induction Γ generalizing γ with
  | nil =>
    cases γ with
    | nil => simp only [EnvInterp]; iintro -; ipureintro; intro p hp; cases hp
    | cons _ _ => simp only [EnvInterp]; iintro %h; exact h.elim
  | cons p Γ ih =>
    obtain ⟨x, τ⟩ := p
    cases γ with
    | nil => simp only [EnvInterp]; iintro %h; exact h.elim
    | cons q γ =>
      obtain ⟨y, v⟩ := q
      simp only [EnvInterp]
      iintro ⟨_, Hv, HΓ⟩
      ihave %hv := valInterp_hasNoMagic (E := E) τ v $$ Hv
      ihave %hΓ := ih γ $$ HΓ
      ipureintro
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hv
      · exact hΓ r hmem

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
    {τ_in τ : Ty} (he : SemTyped (GF := GF) E prog Γ e τ_in) (hop : UnOpHasType op τ_in τ)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide) :
    SemTyped (GF := GF) E prog Γ (.unop op e) τ := by
  intro γ
  rw [substMany_unop, wp_unop]
  refine wp_sem_bind (he γ) drop_true fun v => ?_
  iintro ⟨-, Hv⟩
  ihave %hv := valInterp_hasType (E := E) τ_in v $$ Hv
  obtain ⟨v', hev, hv'⟩ := UnOpHasType.eval_sound hop hv
  simp only [bindVal_val, hev]
  imodintro
  iapply (valInterp_of_hasType hprog hv' hno_prog (evalUnOp_hasNoMagic hev))

theorem compat_binop (hprog : ProgWellTyped prog) {Γ : TyEnv} {op : BinOp} {e₀ e₁ : Expr}
    {τ₀ τ₁ τ : Ty} (he₀ : SemTyped (GF := GF) E prog Γ e₀ τ₀)
    (he₁ : SemTyped (GF := GF) E prog Γ e₁ τ₁) (hop : BinOpHasType op τ₀ τ₁ τ)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide) :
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
  iapply (valInterp_of_hasType hprog hv' hno_prog (evalBinOp_hasNoMagic hev))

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
    (hbody : SemTyped (GF := GF) E prog ((x, τ_arg) :: Γ) body τ_ret)
    (hno_body : body.hasNoMagic = Bool.true := by first | rfl | decide) :
    SemTyped (GF := GF) E prog Γ (.lam x body) (.fn τ_arg τ_ret) := by
  intro γ
  rw [substMany_lam, wp_lam, RtValInterp_val, ValInterp_fn]
  iintro #HΓ
  ihave %hγ := envInterp_envTyped (E := E) Γ γ $$ HΓ
  ihave %hγ_no := envInterp_hasNoMagic (E := E) Γ γ $$ HΓ
  imodintro
  iexists x, (body.substMany (envDrop x γ))
  isplitr []
  · ipureintro
    refine ⟨rfl, hasType_substMany_envDrop hbody_ty hγ, ?_⟩
    rw [Expr.hasNoMagic_substMany _ _ fun p hp => hγ_no p (envDrop_mem hp)]
    exact hno_body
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
      (∀ vs, HLLC.List.Forall₂ (ValHasType prog) vs τs → (∀ v ∈ vs, v.hasNoMagic = true) →
        EnvInterp E prog Γ γ ⊢ |={E}=> K vs) →
      EnvInterp E prog Γ γ ⊢ wpArgs E prog (args.map (·.substMany γ)) Φ K
  | [], [], .nil, _, _, _, hK => by
    rw [List.map_nil, wpArgs_nil]; exact hK [] .nil (fun _ h => by cases h)
  | _ :: _, _ :: _, .cons (τ := τ) he hes, _, K, hΦ, hK => by
    rw [List.map_cons, wpArgs_cons]
    refine wp_sem_bind (he γ) hΦ fun v => ?_
    simp only [bindVal_val]
    iintro ⟨#HΓ, Hv⟩
    ihave %hv := valInterp_hasType (E := E) τ v $$ Hv
    ihave %hv_no := valInterp_hasNoMagic (E := E) τ v $$ Hv
    iapply (wpArgs_of_semTyped hes hΦ fun vs hvs hvs_no => hK (v :: vs) (.cons hv hvs) fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact hv_no
      · exact hvs_no w hmem)
    iexact HΓ

/-- Calls: the arguments are evaluated semantically; the (possibly recursive) function body is
    handled by the coinductive type-safety theorem `wp_of_hasType`. -/
theorem compat_call (hprog : ProgWellTyped prog) {Γ : TyEnv} {fn : FunName} {args : List Expr}
    {fd : FunDecl} (hfind : prog.findFun? fn = some fd)
    (hargs : SemTypedArgs GF E prog Γ args (fd.params.map Prod.snd))
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide) :
    SemTyped (GF := GF) E prog Γ (.call fn args) fd.retTy := by
  intro γ
  rw [substMany_call, wp_call]
  refine wpArgs_of_semTyped hargs drop_true fun vs hvs hvs_no => ?_
  have hlen : fd.params.length = vs.length := by
    have := hvs.length_eq; simp only [List.length_map] at this; omega
  simp only [hfind, hlen, ↓reduceIte, fupd_wp]
  have hwt : HasType prog (fd.params ++ []) fd.body fd.retTy := by
    rw [List.append_nil]; exact hprog fd (Prog.findFun?_mem hfind)
  have hfd_no := Prog.hasNoMagic_findFun? hno_prog hfind
  exact affine.trans (wp_of_hasType hprog (HasType.substMany hwt hvs) hno_prog
    (by rw [Expr.hasNoMagic_substMany_zip _ _ _ hvs_no]; exact hfd_no))

/-! ## 8. The Fundamental Theorem of the Logical Relation -/

mutual
  /-- Syntactic typing implies semantic typing (`Γ ⊢ e : τ → Γ ⊨ e : τ`) for magic-free
      programs and expressions. -/
  theorem semTyped_of_hasType (hprog : ProgWellTyped prog) {Γ : TyEnv} {e : Expr} {τ : Ty}
      (ht : HasType prog Γ e τ)
      (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
      (hno_e : e.hasNoMagic = Bool.true := by first | rfl | decide) :
      SemTyped (GF := GF) E prog Γ e τ := by
    match ht with
    | .val hv =>
      simp only [Expr.hasNoMagic_val] at hno_e
      exact compat_val (valInterp_of_hasType hprog hv hno_prog hno_e)
    | .var hlook => exact compat_var hlook
    | .unop he hop =>
      simp only [Expr.hasNoMagic_unop] at hno_e
      exact compat_unop hprog (semTyped_of_hasType hprog he hno_prog hno_e) hop hno_prog
    | .binop he₀ he₁ hop =>
      simp only [Expr.hasNoMagic_binop, Bool.and_eq_true] at hno_e
      exact compat_binop hprog (semTyped_of_hasType hprog he₀ hno_prog hno_e.1)
        (semTyped_of_hasType hprog he₁ hno_prog hno_e.2) hop hno_prog
    | .pair he₀ he₁ =>
      simp only [Expr.hasNoMagic_pair, Bool.and_eq_true] at hno_e
      exact compat_pair (semTyped_of_hasType hprog he₀ hno_prog hno_e.1)
        (semTyped_of_hasType hprog he₁ hno_prog hno_e.2)
    | .fst he =>
      simp only [Expr.hasNoMagic_fst] at hno_e
      exact compat_fst (semTyped_of_hasType hprog he hno_prog hno_e)
    | .snd he =>
      simp only [Expr.hasNoMagic_snd] at hno_e
      exact compat_snd (semTyped_of_hasType hprog he hno_prog hno_e)
    | .inl he =>
      simp only [Expr.hasNoMagic_inl] at hno_e
      exact compat_inl (semTyped_of_hasType hprog he hno_prog hno_e)
    | .inr he =>
      simp only [Expr.hasNoMagic_inr] at hno_e
      exact compat_inr (semTyped_of_hasType hprog he hno_prog hno_e)
    | .matchSum he he₀ he₁ =>
      simp only [Expr.hasNoMagic_matchSum, Bool.and_eq_true] at hno_e
      exact compat_matchSum (semTyped_of_hasType hprog he hno_prog hno_e.1.1)
        (semTyped_of_hasType hprog he₀ hno_prog hno_e.1.2)
        (semTyped_of_hasType hprog he₁ hno_prog hno_e.2)
    | .ite hc ht' he' =>
      simp only [Expr.hasNoMagic_ite, Bool.and_eq_true] at hno_e
      exact compat_ite (semTyped_of_hasType hprog hc hno_prog hno_e.1.1)
        (semTyped_of_hasType hprog ht' hno_prog hno_e.1.2)
        (semTyped_of_hasType hprog he' hno_prog hno_e.2)
    | .letIn he₁ he₂ =>
      simp only [Expr.hasNoMagic_letIn, Bool.and_eq_true] at hno_e
      exact compat_letIn (semTyped_of_hasType hprog he₁ hno_prog hno_e.1)
        (semTyped_of_hasType hprog he₂ hno_prog hno_e.2)
    | .lam hbody =>
      simp only [Expr.hasNoMagic_lam] at hno_e
      exact compat_lam hbody (semTyped_of_hasType hprog hbody hno_prog hno_e) hno_e
    | .app hef hea =>
      simp only [Expr.hasNoMagic_app, Bool.and_eq_true] at hno_e
      exact compat_app (semTyped_of_hasType hprog hef hno_prog hno_e.1)
        (semTyped_of_hasType hprog hea hno_prog hno_e.2)
    | .call hfind hargs =>
      simp only [Expr.hasNoMagic_call] at hno_e
      exact compat_call hprog hfind
        (semTypedArgs_of_argsHaveType hprog hargs hno_prog hno_e) hno_prog
    | .magic _ =>
      simp only [Expr.hasNoMagic_magic] at hno_e
      cases hno_e
    | .loop hinit hbody =>
      simp only [Expr.hasNoMagic_loop, Bool.and_eq_true] at hno_e
      exact compat_loop (semTyped_of_hasType hprog hinit hno_prog hno_e.1)
        (semTyped_of_hasType hprog hbody hno_prog hno_e.2)
    | .panic => exact compat_panic
    | .ub =>
      simp only [Expr.hasNoMagic_ub] at hno_e
      cases hno_e

  theorem semTypedArgs_of_argsHaveType (hprog : ProgWellTyped prog) {Γ : TyEnv} {es : List Expr}
      {τs : List Ty} (hes : ArgsHaveType prog Γ es τs)
      (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
      (hno_es : Expr.hasNoMagicList es = Bool.true := by first | rfl | decide) :
      SemTypedArgs GF E prog Γ es τs := by
    match hes with
    | .nil => exact .nil
    | .cons he hes =>
      simp only [Expr.hasNoMagicList_cons, Bool.and_eq_true] at hno_es
      exact .cons (semTyped_of_hasType hprog he hno_prog hno_es.1)
        (semTypedArgs_of_argsHaveType hprog hes hno_prog hno_es.2)
end

/-- **Fundamental Theorem of the Logical Relation (open terms)**. -/
theorem hasType_fundamental (hprog : ProgWellTyped prog) {Γ : TyEnv} {e : Expr} {τ : Ty}
    (ht : HasType prog Γ e τ) (γ : List (Var × Val))
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_e : e.hasNoMagic = Bool.true := by first | rfl | decide) :
    EnvInterp E prog Γ γ ⊢@{IProp GF} wp E prog (e.substMany γ) (RtValInterp E prog τ) :=
  semTyped_of_hasType hprog ht hno_prog hno_e γ

/-- **Fundamental Theorem of the Logical Relation (closed terms)**. -/
theorem hasType_fundamental_closed (hprog : ProgWellTyped prog) {e : Expr} {τ : Ty}
    (ht : HasType prog [] e τ)
    (hno_prog : prog.hasNoMagic = Bool.true := by first | rfl | decide)
    (hno_e : e.hasNoMagic = Bool.true := by first | rfl | decide) :
    ⊢@{IProp GF} wp E prog e (RtValInterp E prog τ) :=
  hasType_fundamental hprog ht [] hno_prog hno_e

end SemanticTyping

end LeanDev.HLLC.Iris
