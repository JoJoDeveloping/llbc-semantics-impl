import LeanDev.LLBCSharp.HLLC.BridgeRefinement

namespace LeanDev.LLBCSharp

/-! ## 1. Type-Indexed Logical Relation (`ValRel`, `PureBodyTypedSim`, `TypedSim`) -/

/-- Symmetric type-indexed logical relation on HLLC values, refining `HLLCValEquiv` / `ClosureEquiv`
    with pure non-divergent step behavior on related inputs. -/
def ValRel : HLLC.Ty → HLLC.Val → HLLC.Val → Prop
  | .bool, v₀, v₁ => ∃ b, v₀ = .lit (.bool b) ∧ v₁ = .lit (.bool b)
  | .int, v₀, v₁ => ∃ n, v₀ = .lit (.int n) ∧ v₁ = .lit (.int n)
  | .unit, v₀, v₁ => v₀ = .lit .unit ∧ v₁ = .lit .unit
  | .pair τ₀ τ₁, v₀, v₁ =>
      ∃ a₀ b₀ a₁ b₁, v₀ = .pair a₀ b₀ ∧ v₁ = .pair a₁ b₁ ∧
        ValRel τ₀ a₀ a₁ ∧ ValRel τ₁ b₀ b₁
  | .sum τ₀ τ₁, v₀, v₁ =>
      (∃ a₀ a₁, v₀ = .inl a₀ ∧ v₁ = .inl a₁ ∧ ValRel τ₀ a₀ a₁) ∨
      (∃ b₀ b₁, v₀ = .inr b₀ ∧ v₁ = .inr b₁ ∧ ValRel τ₁ b₀ b₁)
  | .fn τ_arg τ_ret, f₀, f₁ =>
      (∃ x₀ b₀, f₀ = .lam x₀ b₀) ∧ (∃ x₁ b₁, f₁ = .lam x₁ b₁) ∧
      ClosureEquiv f₀ f₁ ∧
      (∀ arg₀ arg₁, ValRel τ_arg arg₀ arg₁ →
        (∃ out₀ out₁ m₀ m₁,
          HLLC.StepEval [] m₀ (.app (.val f₀) (.val arg₀)) (.val out₀) ∧
          HLLC.StepEval [] m₁ (.app (.val f₁) (.val arg₁)) (.val out₁) ∧
          ValRel τ_ret out₀ out₁) ∨
        (∃ m₀ m₁,
          HLLC.StepEval [] m₀ (.app (.val f₀) (.val arg₀)) .panic ∧
          HLLC.StepEval [] m₁ (.app (.val f₁) (.val arg₁)) .panic))

theorem ValRel.symm {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val} (h : ValRel τ v₀ v₁) : ValRel τ v₁ v₀ := by
  induction τ generalizing v₀ v₁ with
  | bool => obtain ⟨b, rfl, rfl⟩ := h; exact ⟨b, rfl, rfl⟩
  | int => obtain ⟨n, rfl, rfl⟩ := h; exact ⟨n, rfl, rfl⟩
  | unit => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨a₀, b₀, a₁, b₁, rfl, rfl, h₀, h₁⟩ := h
    exact ⟨a₁, b₁, a₀, b₀, rfl, rfl, ih₀ h₀, ih₁ h₁⟩
  | sum _ _ ih₀ ih₁ =>
    rcases h with ⟨a₀, a₁, rfl, rfl, ha⟩ | ⟨b₀, b₁, rfl, rfl, hb⟩
    · exact .inl ⟨a₁, a₀, rfl, rfl, ih₀ ha⟩
    · exact .inr ⟨b₁, b₀, rfl, rfl, ih₁ hb⟩
  | fn _ _ ih_arg ih_ret =>
    obtain ⟨hl₀, hl₁, hcl, happ⟩ := h
    refine ⟨hl₁, hl₀, hcl.symm, fun arg₁ arg₀ harg => ?_⟩
    rcases happ arg₀ arg₁ (ih_arg harg) with ⟨o₀, o₁, m₀, m₁, hs₀, hs₁, ho⟩ | ⟨m₀, m₁, hp₀, hp₁⟩
    · exact .inl ⟨o₁, o₀, m₁, m₀, hs₁, hs₀, ih_ret ho⟩
    · exact .inr ⟨m₁, m₀, hp₁, hp₀⟩

theorem ValRel.to_valEquiv {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val} (h : ValRel τ v₀ v₁) :
    HLLCValEquiv v₀ v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool => obtain ⟨b, rfl, rfl⟩ := h; exact .lit _
  | int => obtain ⟨n, rfl, rfl⟩ := h; exact .lit _
  | unit => obtain ⟨rfl, rfl⟩ := h; exact .lit _
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := h; exact .pair (ih₀ h₀) (ih₁ h₁)
  | sum _ _ ih₀ ih₁ =>
    rcases h with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
    · exact .inl (ih₀ ha)
    · exact .inr (ih₁ hb)
  | fn _ _ _ _ =>
    obtain ⟨⟨x₀, b₀, rfl⟩, ⟨x₁, b₁, rfl⟩, hcl, _⟩ := h; exact .lam hcl

theorem ValRel.refl_of_hasNoLam {prog : HLLC.Prog} {τ : HLLC.Ty} {v : HLLC.Val}
    (ht : HLLC.ValHasType prog v τ) (hnolam : hllcValHasNoLam v = Bool.true) : ValRel τ v v := by
  induction τ generalizing v with
  | bool => cases ht with | litBool b => exact ⟨b, rfl, rfl⟩
  | int => cases ht with | litInt n => exact ⟨n, rfl, rfl⟩
  | unit => cases ht with | litUnit => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases ht with | pair h₀ h₁ =>
    simp only [hllcValHasNoLam, Bool.and_eq_true] at hnolam
    exact ⟨_, _, _, _, rfl, rfl, ih₀ h₀ hnolam.1, ih₁ h₁ hnolam.2⟩
  | sum _ _ ih₀ ih₁ =>
    cases ht with
    | inl h₀ => exact .inl ⟨_, _, rfl, rfl, ih₀ h₀ hnolam⟩
    | inr h₁ => exact .inr ⟨_, _, rfl, rfl, ih₁ h₁ hnolam⟩
  | fn _ _ _ _ => cases ht with | lam _ => simp [hllcValHasNoLam] at hnolam

theorem ValRel.refl_of_hasNoFn {prog : HLLC.Prog} {τ : HLLC.Ty} {v : HLLC.Val}
    (ht : HLLC.ValHasType prog v τ) (hnofn : hllcTyHasNoFn τ = Bool.true) : ValRel τ v v :=
  ValRel.refl_of_hasNoLam ht (valHasType_hasNoLam_of_hasNoFn ht hnofn)

theorem ValRel.eq_and_hasType_of_hasNoFn {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val}
    (h : ValRel τ v₀ v₁) (hnofn : hllcTyHasNoFn τ = Bool.true) :
    v₀ = v₁ ∧ HLLC.ValHasType [] v₀ τ := by
  induction τ generalizing v₀ v₁ with
  | bool => obtain ⟨b, rfl, rfl⟩ := h; exact ⟨rfl, .litBool b⟩
  | int => obtain ⟨n, rfl, rfl⟩ := h; exact ⟨rfl, .litInt n⟩
  | unit => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .litUnit⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnofn
    obtain ⟨a₀, b₀, a₁, b₁, rfl, rfl, h₀, h₁⟩ := h
    obtain ⟨rfl, ht₀⟩ := ih₀ h₀ hnofn.1
    obtain ⟨rfl, ht₁⟩ := ih₁ h₁ hnofn.2
    exact ⟨rfl, .pair ht₀ ht₁⟩
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnofn
    rcases h with ⟨a₀, a₁, rfl, rfl, ha⟩ | ⟨b₀, b₁, rfl, rfl, hb⟩
    · obtain ⟨rfl, hta⟩ := ih₀ ha hnofn.1; exact ⟨rfl, .inl hta⟩
    · obtain ⟨rfl, htb⟩ := ih₁ hb hnofn.2; exact ⟨rfl, .inr htb⟩
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at hnofn

theorem ValRel.of_closureSemWF {τ_arg τ_ret : HLLC.Ty} {f₀ f₁ : HLLC.Val}
    (harg_nf : hllcTyHasNoFn τ_arg = Bool.true)
    (hret_nf : hllcTyHasNoFn τ_ret = Bool.true)
    (hf₀ : ClosureSemWF τ_arg τ_ret f₀)
    (hlam₁ : ∃ x₁ b₁, f₁ = .lam x₁ b₁)
    (hcl : ClosureEquiv f₀ f₁) :
    ValRel (.fn τ_arg τ_ret) f₀ f₁ := by
  refine ⟨hf₀.1, hlam₁, hcl, fun arg₀ arg₁ harg => ?_⟩
  obtain ⟨rfl, harg_ty⟩ := harg.eq_and_hasType_of_hasNoFn harg_nf
  obtain ⟨out, hp₀, hout_ty⟩ := hf₀.2 arg₀ harg_ty
  have hp₁ := (hcl arg₀ (some out)).mp hp₀
  cases hp₀ with | val hs₀ =>
  cases hp₁ with | val hs₁ =>
  exact .inl ⟨out, out, _, _, hs₀, hs₁, ValRel.refl_of_hasNoFn hout_ty hret_nf⟩

/-- Synthesized literal `HLLC.Val` shape inside translated HLLC expressions (only unit/const/identity `.lam`s). -/
def ValSynthLams : HLLC.Val → Bool
  | .lit _ => Bool.true
  | .pair a b => ValSynthLams a && ValSynthLams b
  | .inl a | .inr a => ValSynthLams a
  | .lam _ (.val w) => hllcValHasNoLam w
  | .lam x (.var y) => x == y
  | .lam _ _ => Bool.false

theorem ValRel.refl_of_valSynthLams {prog : HLLC.Prog} {τ : HLLC.Ty} {v : HLLC.Val}
    (ht : HLLC.ValHasType prog v τ) (hs : ValSynthLams v = Bool.true) : ValRel τ v v := by
  induction τ generalizing v with
  | bool => cases ht with | litBool b => exact ⟨b, rfl, rfl⟩
  | int => cases ht with | litInt n => exact ⟨n, rfl, rfl⟩
  | unit => cases ht with | litUnit => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases ht with | pair h₀ h₁ =>
    simp only [ValSynthLams, Bool.and_eq_true] at hs
    exact ⟨_, _, _, _, rfl, rfl, ih₀ h₀ hs.1, ih₁ h₁ hs.2⟩
  | sum _ _ ih₀ ih₁ =>
    cases ht with
    | inl h₀ => exact .inl ⟨_, _, rfl, rfl, ih₀ h₀ hs⟩
    | inr h₁ => exact .inr ⟨_, _, rfl, rfl, ih₁ h₁ hs⟩
  | fn τ_arg τ_ret _ _ =>
    cases ht with | @lam x body _ _ hbody =>
    cases body with
    | val w =>
      cases hbody with | val hw =>
      exact ⟨⟨x, _, rfl⟩, ⟨x, _, rfl⟩, .refl _, fun a₀ a₁ _ => .inl
        ⟨w, w, 2, 2, .appVal (.val 1 _) (.val 1 _) (.val 0 w),
          .appVal (.val 1 _) (.val 1 _) (.val 0 w), ValRel.refl_of_hasNoLam hw hs⟩⟩
    | var y =>
      simp only [ValSynthLams, beq_iff_eq] at hs; subst hs
      cases hbody with | var hlk =>
      simp only [HLLC.TyEnv.lookup?_cons_self, Option.some.injEq] at hlk; subst hlk
      exact ⟨⟨x, _, rfl⟩, ⟨x, _, rfl⟩, .refl _, fun a₀ a₁ ha => .inl
        ⟨a₀, a₁, 2, 2, .appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 a₀),
          .appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 a₁), ha⟩⟩
    | _ => simp [ValSynthLams] at hs

/-- Typed relational simulation for synthesized first-order closure bodies. -/
inductive PureBodyTypedSim : HLLC.TyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop where
  | val {Γ v₀ v₁ τ} : ValRel τ v₀ v₁ → PureBodyTypedSim Γ (.val v₀) (.val v₁) τ
  | var {Γ x τ} : HLLC.TyEnv.lookup? Γ x = some τ → PureBodyTypedSim Γ (.var x) (.var x) τ
  | panic {Γ τ} : PureBodyTypedSim Γ .panic .panic τ
  | unop {Γ op e₀ e₁ τ_in τ_out} :
      PureBodyTypedSim Γ e₀ e₁ τ_in → HLLC.UnOpHasType op τ_in τ_out →
      PureBodyTypedSim Γ (.unop op e₀) (.unop op e₁) τ_out
  | binop {Γ op a₀ a₁ b₀ b₁ τ₀ τ₁ τ_out} :
      PureBodyTypedSim Γ a₀ a₁ τ₀ → PureBodyTypedSim Γ b₀ b₁ τ₁ → HLLC.BinOpHasType op τ₀ τ₁ τ_out →
      PureBodyTypedSim Γ (.binop op a₀ b₀) (.binop op a₁ b₁) τ_out
  | pair {Γ a₀ a₁ b₀ b₁ τ₀ τ₁} :
      PureBodyTypedSim Γ a₀ a₁ τ₀ → PureBodyTypedSim Γ b₀ b₁ τ₁ →
      PureBodyTypedSim Γ (.pair a₀ b₀) (.pair a₁ b₁) (.pair τ₀ τ₁)
  | fst {Γ e₀ e₁ τ₀ τ₁} :
      PureBodyTypedSim Γ e₀ e₁ (.pair τ₀ τ₁) → PureBodyTypedSim Γ (.fst e₀) (.fst e₁) τ₀
  | snd {Γ e₀ e₁ τ₀ τ₁} :
      PureBodyTypedSim Γ e₀ e₁ (.pair τ₀ τ₁) → PureBodyTypedSim Γ (.snd e₀) (.snd e₁) τ₁
  | inl {Γ e₀ e₁ τ₀ τ₁} :
      PureBodyTypedSim Γ e₀ e₁ τ₀ → PureBodyTypedSim Γ (.inl e₀) (.inl e₁) (.sum τ₀ τ₁)
  | inr {Γ e₀ e₁ τ₀ τ₁} :
      PureBodyTypedSim Γ e₀ e₁ τ₁ → PureBodyTypedSim Γ (.inr e₀) (.inr e₁) (.sum τ₀ τ₁)
  | ite {Γ c₀ c₁ t₀ t₁ e₀ e₁ τ} :
      PureBodyTypedSim Γ c₀ c₁ .bool → PureBodyTypedSim Γ t₀ t₁ τ → PureBodyTypedSim Γ e₀ e₁ τ →
      PureBodyTypedSim Γ (.ite c₀ t₀ e₀) (.ite c₁ t₁ e₁) τ
  | letIn (j : Nat) {Γ a₀ a₁ b₀ b₁ τ₁ τ₂} :
      PureBodyTypedSim Γ a₀ a₁ τ₁ → PureBodyTypedSim ((tmpVar j, τ₁) :: Γ) b₀ b₁ τ₂ →
      PureBodyTypedSim Γ (.letIn (tmpVar j) a₀ b₀) (.letIn (tmpVar j) a₁ b₁) τ₂
  | matchSum (j₀ j₁ : Nat) {Γ s₀ s₁ l₀ l₁ r₀ r₁ τ₀ τ₁ τ} :
      PureBodyTypedSim Γ s₀ s₁ (.sum τ₀ τ₁) →
      PureBodyTypedSim ((tmpVar j₀, τ₀) :: Γ) l₀ l₁ τ →
      PureBodyTypedSim ((tmpVar j₁, τ₁) :: Γ) r₀ r₁ τ →
      PureBodyTypedSim Γ (.matchSum s₀ (tmpVar j₀) l₀ (tmpVar j₁) r₀)
        (.matchSum s₁ (tmpVar j₀) l₁ (tmpVar j₁) r₁) τ
  | appVar {Γ z a₀ a₁ τ_arg τ_ret} :
      (∀ j, z ≠ tmpVar j) →
      HLLC.TyEnv.lookup? Γ z = some (.fn τ_arg τ_ret) →
      PureBodyTypedSim Γ a₀ a₁ τ_arg →
      PureBodyTypedSim Γ (.app (.var z) a₀) (.app (.var z) a₁) τ_ret
  | appVal {Γ f₀ f₁ a₀ a₁ τ_arg τ_ret} :
      ValRel (.fn τ_arg τ_ret) f₀ f₁ →
      PureBodyTypedSim Γ a₀ a₁ τ_arg →
      PureBodyTypedSim Γ (.app (.val f₀) a₀) (.app (.val f₁) a₁) τ_ret

theorem PureBodyTypedSim.symm {Γ : HLLC.TyEnv} {e₀ e₁ : HLLC.Expr} {τ : HLLC.Ty}
    (h : PureBodyTypedSim Γ e₀ e₁ τ) : PureBodyTypedSim Γ e₁ e₀ τ := by
  induction h with
  | val hr => exact .val hr.symm
  | var hlk => exact .var hlk
  | panic => exact .panic
  | unop _ hop ih => exact .unop ih hop
  | binop _ _ hop iha ihb => exact .binop iha ihb hop
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | letIn j _ _ iha ihb => exact .letIn j iha ihb
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr => exact .matchSum j₀ j₁ ihs ihl ihr
  | appVar hz hlk _ iha => exact .appVar hz hlk iha
  | appVal hr _ iha => exact .appVal hr.symm iha

/-- Typing-context-aware environment simulation from `Γ` to `Γ'` via `(ρ₀, ρ₁)`. -/
def EnvSimRel (Γ Γ' : HLLC.TyEnv) (ρ₀ ρ₁ : HLLCEnv) : Prop :=
  ∀ x τ, HLLC.TyEnv.lookup? Γ x = some τ →
    (ρ₀.lookup? x = none ∧ ρ₁.lookup? x = none ∧ HLLC.TyEnv.lookup? Γ' x = some τ) ∨
    (∃ w₀ w₁, ρ₀.lookup? x = some w₀ ∧ ρ₁.lookup? x = some w₁ ∧ ValRel τ w₀ w₁)

theorem EnvSimRel.erase_cons {Γ Γ' : HLLC.TyEnv} {ρ₀ ρ₁ : HLLCEnv} (x : Var) (τ₁ : HLLC.Ty)
    (h : EnvSimRel Γ Γ' ρ₀ ρ₁) :
    EnvSimRel ((x, τ₁) :: Γ) ((x, τ₁) :: Γ') (ρ₀.erase x) (ρ₁.erase x) := by
  intro y τ hlk
  by_cases hyx : x = y
  · subst hyx
    simp only [HLLC.TyEnv.lookup?_cons_self, Option.some.injEq] at hlk; subst hlk
    exact .inl ⟨by simp, by simp, HLLC.TyEnv.lookup?_cons_self _ _ _⟩
  · rw [HLLC.TyEnv.lookup?_cons_ne hyx] at hlk
    have hyx' : y ≠ x := Ne.symm hyx
    rcases h y τ hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨w₀, w₁, hs₀, hs₁, hr⟩
    · exact .inl ⟨by rw [HLLCEnv.lookup?_erase]; simp [hyx', hn₀],
        by rw [HLLCEnv.lookup?_erase]; simp [hyx', hn₁], (HLLC.TyEnv.lookup?_cons_ne hyx).trans hlk'⟩
    · exact .inr ⟨w₀, w₁, by rw [HLLCEnv.lookup?_erase]; simp [hyx', hs₀],
        by rw [HLLCEnv.lookup?_erase]; simp [hyx', hs₁], hr⟩

theorem EnvSimRel.single {Γ : HLLC.TyEnv} (x : Var) {τ₁ : HLLC.Ty} {w₀ w₁ : HLLC.Val}
    (hr : ValRel τ₁ w₀ w₁) :
    EnvSimRel ((x, τ₁) :: Γ) Γ [(x, w₀)] [(x, w₁)] := by
  intro y τ hlk
  by_cases hyx : x = y
  · subst hyx
    simp only [HLLC.TyEnv.lookup?_cons_self, Option.some.injEq] at hlk; subst hlk
    exact .inr ⟨w₀, w₁, by simp [HLLCEnv.lookup?], by simp [HLLCEnv.lookup?], hr⟩
  · rw [HLLC.TyEnv.lookup?_cons_ne hyx] at hlk
    exact .inl ⟨by simp [HLLCEnv.lookup?, hyx], by simp [HLLCEnv.lookup?, hyx], hlk⟩

theorem PureBodyTypedSim.substMany {Γ Γ' : HLLC.TyEnv} {e₀ e₁ : HLLC.Expr} {τ : HLLC.Ty}
    {ρ₀ ρ₁ : HLLCEnv} (h : PureBodyTypedSim Γ e₀ e₁ τ) (hρ : EnvSimRel Γ Γ' ρ₀ ρ₁) :
    PureBodyTypedSim Γ' (e₀.substMany ρ₀) (e₁.substMany ρ₁) τ := by
  induction h generalizing Γ' ρ₀ ρ₁ with
  | val hr => simp only [Expr.substMany_val]; exact .val hr
  | var hlk =>
    rcases hρ _ _ hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨w₀, w₁, hs₀, hs₁, hr⟩
    · rw [Expr.substMany_var_of_lookup?_none hn₀, Expr.substMany_var_of_lookup?_none hn₁]
      exact .var hlk'
    · rw [Expr.substMany_var_of_lookup?_some hs₀, Expr.substMany_var_of_lookup?_some hs₁]
      exact .val hr
  | panic => simp only [Expr.substMany_panic]; exact .panic
  | unop _ hop ih => simp only [Expr.substMany_unop]; exact .unop (ih hρ) hop
  | binop _ _ hop iha ihb => simp only [Expr.substMany_binop]; exact .binop (iha hρ) (ihb hρ) hop
  | pair _ _ iha ihb => simp only [Expr.substMany_pair]; exact .pair (iha hρ) (ihb hρ)
  | fst _ ih => simp only [Expr.substMany_fst]; exact .fst (ih hρ)
  | snd _ ih => simp only [Expr.substMany_snd]; exact .snd (ih hρ)
  | inl _ ih => simp only [Expr.substMany_inl]; exact .inl (ih hρ)
  | inr _ ih => simp only [Expr.substMany_inr]; exact .inr (ih hρ)
  | ite _ _ _ ihc iht ihe => simp only [Expr.substMany_ite]; exact .ite (ihc hρ) (iht hρ) (ihe hρ)
  | letIn j _ _ iha ihb =>
    simp only [Expr.substMany_letIn]
    exact .letIn j (iha hρ) (ihb (hρ.erase_cons (tmpVar j) _))
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    simp only [Expr.substMany_matchSum]
    exact .matchSum j₀ j₁ (ihs hρ) (ihl (hρ.erase_cons (tmpVar j₀) _)) (ihr (hρ.erase_cons (tmpVar j₁) _))
  | appVar hz hlk _ iha =>
    simp only [Expr.substMany_app]
    rcases hρ _ _ hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨f₀, f₁, hs₀, hs₁, hr⟩
    · rw [Expr.substMany_var_of_lookup?_none hn₀, Expr.substMany_var_of_lookup?_none hn₁]
      exact .appVar hz hlk' (iha hρ)
    · rw [Expr.substMany_var_of_lookup?_some hs₀, Expr.substMany_var_of_lookup?_some hs₁]
      exact .appVal hr (iha hρ)
  | appVal hr _ iha =>
    simp only [Expr.substMany_app, Expr.substMany_val]
    exact .appVal hr (iha hρ)

private theorem stepEval_app_of_pure_val {prog : HLLC.Prog} {ef ea : HLLC.Expr}
    {f va : HLLC.Val} {res : HLLC.Result} {mf ma mp : Nat}
    (hef : HLLC.StepEval prog mf ef (.val f))
    (hea : HLLC.StepEval prog ma ea (.val va))
    (hpure : HLLC.StepEval [] mp (.app (.val f) (.val va)) res)
    (hne : res ≠ .div) :
    ∃ m, HLLC.StepEval prog m (.app ef ea) res := by
  have hp := HLLC.StepEval.prog_weaken_empty (prog := prog) hpure
  cases hp with
  | zero => exact False.elim (hne rfl)
  | @appVal np _ _ body x _ _ hf₀ ha₀ hb =>
    cases hf₀ with | val _ _ =>
    cases ha₀ with | val _ _ =>
    let M := mf + ma + np + 1
    exact ⟨M + 1, .appVal
      (HLLC.StepEval.mono_fuel (by omega) hef nofun)
      (HLLC.StepEval.mono_fuel (by omega) hea nofun)
      (HLLC.StepEval.mono_fuel (by omega) hb hne)⟩
  | appAbortFn hf₀ hab => cases hf₀; cases hab
  | appAbortArg _ ha₀ hab => cases ha₀; cases hab

private theorem PureBodyTypedSim.eval_closed {e₀ e₁ : HLLC.Expr} {τ : HLLC.Ty}
    (h : PureBodyTypedSim [] e₀ e₁ τ) :
    (∃ out₀ out₁ m₀ m₁,
      HLLC.StepEval [] m₀ e₀ (.val out₀) ∧ HLLC.StepEval [] m₁ e₁ (.val out₁) ∧ ValRel τ out₀ out₁) ∨
    (∃ m₀ m₁, HLLC.StepEval [] m₀ e₀ .panic ∧ HLLC.StepEval [] m₁ e₁ .panic) := by
  match e₀, e₁, τ, h with
  | _, _, _, .val hr => exact .inl ⟨_, _, 1, 1, .val 0 _, .val 0 _, hr⟩
  | _, _, _, .var hlk => cases hlk
  | _, _, _, .panic => exact .inr ⟨1, 1, .panic 0, .panic 0⟩
  | _, _, _, .unop he hop =>
    rcases he.eval_closed with ⟨v₀, v₁, m₀, m₁, hs₀, hs₁, hr⟩ | ⟨m₀, m₁, hp₀, hp₁⟩
    · cases hop with
      | neg =>
        obtain ⟨n, rfl, rfl⟩ := hr
        exact .inl ⟨_, _, m₀ + 1, m₁ + 1, .unopVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun) rfl,
          .unopVal (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun) rfl, ⟨_, rfl, rfl⟩⟩
      | not =>
        obtain ⟨b, rfl, rfl⟩ := hr
        exact .inl ⟨_, _, m₀ + 1, m₁ + 1, .unopVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun) rfl,
          .unopVal (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun) rfl, ⟨_, rfl, rfl⟩⟩
    · exact .inr ⟨m₀ + 1, m₁ + 1, .unopAbort (HLLC.StepEval.mono_fuel (by omega) hp₀ nofun) trivial,
        .unopAbort (HLLC.StepEval.mono_fuel (by omega) hp₁ nofun) trivial⟩
  | _, _, _, .binop ha hb hop =>
    rcases ha.eval_closed with ⟨v₀, v₁, ma₀, ma₁, ha₀, ha₁, hra⟩ | ⟨ma₀, ma₁, hpa₀, hpa₁⟩
    · rcases hb.eval_closed with ⟨w₀, w₁, mb₀, mb₁, hb₀, hb₁, hrb⟩ | ⟨mb₀, mb₁, hpb₀, hpb₁⟩
      · let M₀ := ma₀ + mb₀ + 1; let M₁ := ma₁ + mb₁ + 1
        have ha₀' := HLLC.StepEval.mono_fuel (n' := M₀) (by omega) ha₀ nofun
        have hb₀' := HLLC.StepEval.mono_fuel (n' := M₀) (by omega) hb₀ nofun
        have ha₁' := HLLC.StepEval.mono_fuel (n' := M₁) (by omega) ha₁ nofun
        have hb₁' := HLLC.StepEval.mono_fuel (n' := M₁) (by omega) hb₁ nofun
        cases hop <;> (obtain ⟨n₀, rfl, rfl⟩ := hra; obtain ⟨n₁, rfl, rfl⟩ := hrb) <;>
          exact .inl ⟨_, _, M₀, M₁, .binopVal ha₀' hb₀' rfl, .binopVal ha₁' hb₁' rfl, ⟨_, rfl, rfl⟩⟩
      · exact .inr ⟨ma₀ + mb₀ + 1, ma₁ + mb₁ + 1,
          .binopAbortRight (HLLC.StepEval.mono_fuel (by omega) ha₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hpb₀ nofun) trivial,
          .binopAbortRight (HLLC.StepEval.mono_fuel (by omega) ha₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hpb₁ nofun) trivial⟩
    · exact .inr ⟨ma₀ + 1, ma₁ + 1, .binopAbortLeft (HLLC.StepEval.mono_fuel (by omega) hpa₀ nofun) trivial,
        .binopAbortLeft (HLLC.StepEval.mono_fuel (by omega) hpa₁ nofun) trivial⟩
  | _, _, _, .pair ha hb =>
    rcases ha.eval_closed with ⟨v₀, v₁, ma₀, ma₁, ha₀, ha₁, hra⟩ | ⟨ma₀, ma₁, hpa₀, hpa₁⟩
    · rcases hb.eval_closed with ⟨w₀, w₁, mb₀, mb₁, hb₀, hb₁, hrb⟩ | ⟨mb₀, mb₁, hpb₀, hpb₁⟩
      · exact .inl ⟨_, _, ma₀ + mb₀ + 1, ma₁ + mb₁ + 1,
          .pairVal (HLLC.StepEval.mono_fuel (by omega) ha₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hb₀ nofun),
          .pairVal (HLLC.StepEval.mono_fuel (by omega) ha₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hb₁ nofun),
          ⟨_, _, _, _, rfl, rfl, hra, hrb⟩⟩
      · exact .inr ⟨ma₀ + mb₀ + 1, ma₁ + mb₁ + 1,
          .pairAbortRight (HLLC.StepEval.mono_fuel (by omega) ha₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hpb₀ nofun) trivial,
          .pairAbortRight (HLLC.StepEval.mono_fuel (by omega) ha₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hpb₁ nofun) trivial⟩
    · exact .inr ⟨ma₀ + 1, ma₁ + 1, .pairAbortLeft (HLLC.StepEval.mono_fuel (by omega) hpa₀ nofun) trivial,
        .pairAbortLeft (HLLC.StepEval.mono_fuel (by omega) hpa₁ nofun) trivial⟩
  | _, _, _, .fst he =>
    rcases he.eval_closed with ⟨_, _, m₀, m₁, hs₀, hs₁, ⟨a₀, b₀, a₁, b₁, rfl, rfl, hra, _⟩⟩ | ⟨m₀, m₁, hp₀, hp₁⟩
    · exact .inl ⟨a₀, a₁, m₀ + 1, m₁ + 1, .fstVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun),
        .fstVal (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun), hra⟩
    · exact .inr ⟨m₀ + 1, m₁ + 1, .fstAbort (HLLC.StepEval.mono_fuel (by omega) hp₀ nofun) trivial,
        .fstAbort (HLLC.StepEval.mono_fuel (by omega) hp₁ nofun) trivial⟩
  | _, _, _, .snd he =>
    rcases he.eval_closed with ⟨_, _, m₀, m₁, hs₀, hs₁, ⟨a₀, b₀, a₁, b₁, rfl, rfl, _, hrb⟩⟩ | ⟨m₀, m₁, hp₀, hp₁⟩
    · exact .inl ⟨b₀, b₁, m₀ + 1, m₁ + 1, .sndVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun),
        .sndVal (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun), hrb⟩
    · exact .inr ⟨m₀ + 1, m₁ + 1, .sndAbort (HLLC.StepEval.mono_fuel (by omega) hp₀ nofun) trivial,
        .sndAbort (HLLC.StepEval.mono_fuel (by omega) hp₁ nofun) trivial⟩
  | _, _, _, .inl he =>
    rcases he.eval_closed with ⟨a₀, a₁, m₀, m₁, hs₀, hs₁, hra⟩ | ⟨m₀, m₁, hp₀, hp₁⟩
    · exact .inl ⟨.inl a₀, .inl a₁, m₀ + 1, m₁ + 1, .inlVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun),
        .inlVal (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun), .inl ⟨a₀, a₁, rfl, rfl, hra⟩⟩
    · exact .inr ⟨m₀ + 1, m₁ + 1, .inlAbort (HLLC.StepEval.mono_fuel (by omega) hp₀ nofun) trivial,
        .inlAbort (HLLC.StepEval.mono_fuel (by omega) hp₁ nofun) trivial⟩
  | _, _, _, .inr he =>
    rcases he.eval_closed with ⟨b₀, b₁, m₀, m₁, hs₀, hs₁, hrb⟩ | ⟨m₀, m₁, hp₀, hp₁⟩
    · exact .inl ⟨.inr b₀, .inr b₁, m₀ + 1, m₁ + 1, .inrVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun),
        .inrVal (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun), .inr ⟨b₀, b₁, rfl, rfl, hrb⟩⟩
    · exact .inr ⟨m₀ + 1, m₁ + 1, .inrAbort (HLLC.StepEval.mono_fuel (by omega) hp₀ nofun) trivial,
        .inrAbort (HLLC.StepEval.mono_fuel (by omega) hp₁ nofun) trivial⟩
  | _, _, _, .ite hc ht he =>
    rcases hc.eval_closed with ⟨_, _, mc₀, mc₁, hc₀, hc₁, ⟨b, rfl, rfl⟩⟩ | ⟨mc₀, mc₁, hpc₀, hpc₁⟩
    · cases b with
      | true =>
        rcases ht.eval_closed with ⟨v₀, v₁, mt₀, mt₁, ht₀, ht₁, hr⟩ | ⟨mt₀, mt₁, hpt₀, hpt₁⟩
        · exact .inl ⟨v₀, v₁, mc₀ + mt₀ + 1, mc₁ + mt₁ + 1,
            .iteTrue (HLLC.StepEval.mono_fuel (by omega) hc₀ nofun) (HLLC.StepEval.mono_fuel (by omega) ht₀ nofun),
            .iteTrue (HLLC.StepEval.mono_fuel (by omega) hc₁ nofun) (HLLC.StepEval.mono_fuel (by omega) ht₁ nofun), hr⟩
        · exact .inr ⟨mc₀ + mt₀ + 1, mc₁ + mt₁ + 1,
            .iteTrue (HLLC.StepEval.mono_fuel (by omega) hc₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hpt₀ nofun),
            .iteTrue (HLLC.StepEval.mono_fuel (by omega) hc₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hpt₁ nofun)⟩
      | false =>
        rcases he.eval_closed with ⟨v₀, v₁, me₀, me₁, he₀, he₁, hr⟩ | ⟨me₀, me₁, hpe₀, hpe₁⟩
        · exact .inl ⟨v₀, v₁, mc₀ + me₀ + 1, mc₁ + me₁ + 1,
            .iteFalse (HLLC.StepEval.mono_fuel (by omega) hc₀ nofun) (HLLC.StepEval.mono_fuel (by omega) he₀ nofun),
            .iteFalse (HLLC.StepEval.mono_fuel (by omega) hc₁ nofun) (HLLC.StepEval.mono_fuel (by omega) he₁ nofun), hr⟩
        · exact .inr ⟨mc₀ + me₀ + 1, mc₁ + me₁ + 1,
            .iteFalse (HLLC.StepEval.mono_fuel (by omega) hc₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hpe₀ nofun),
            .iteFalse (HLLC.StepEval.mono_fuel (by omega) hc₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hpe₁ nofun)⟩
    · exact .inr ⟨mc₀ + 1, mc₁ + 1, .iteAbort (HLLC.StepEval.mono_fuel (by omega) hpc₀ nofun) trivial,
        .iteAbort (HLLC.StepEval.mono_fuel (by omega) hpc₁ nofun) trivial⟩
  | _, _, _, .letIn j ha hb =>
    rcases ha.eval_closed with ⟨va₀, va₁, ma₀, ma₁, ha₀, ha₁, hra⟩ | ⟨ma₀, ma₁, hpa₀, hpa₁⟩
    · rcases (hb.substMany (EnvSimRel.single (tmpVar j) hra)).eval_closed with
        ⟨vb₀, vb₁, mb₀, mb₁, hb₀, hb₁, hrb⟩ | ⟨mb₀, mb₁, hpb₀, hpb₁⟩
      · exact .inl ⟨vb₀, vb₁, ma₀ + mb₀ + 1, ma₁ + mb₁ + 1,
          .letVal (HLLC.StepEval.mono_fuel (by omega) ha₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hb₀ nofun),
          .letVal (HLLC.StepEval.mono_fuel (by omega) ha₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hb₁ nofun), hrb⟩
      · exact .inr ⟨ma₀ + mb₀ + 1, ma₁ + mb₁ + 1,
          .letVal (HLLC.StepEval.mono_fuel (by omega) ha₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hpb₀ nofun),
          .letVal (HLLC.StepEval.mono_fuel (by omega) ha₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hpb₁ nofun)⟩
    · exact .inr ⟨ma₀ + 1, ma₁ + 1, .letAbort (HLLC.StepEval.mono_fuel (by omega) hpa₀ nofun) trivial,
        .letAbort (HLLC.StepEval.mono_fuel (by omega) hpa₁ nofun) trivial⟩
  | _, _, _, .matchSum j₀ j₁ hs hl hr =>
    rcases hs.eval_closed with ⟨_, _, ms₀, ms₁, hs₀, hs₁, hsum⟩ | ⟨ms₀, ms₁, hps₀, hps₁⟩
    · rcases hsum with ⟨a₀, a₁, rfl, rfl, hra⟩ | ⟨b₀, b₁, rfl, rfl, hrb⟩
      · rcases (hl.substMany (EnvSimRel.single (tmpVar j₀) hra)).eval_closed with
          ⟨vl₀, vl₁, ml₀, ml₁, hl₀, hl₁, hrl⟩ | ⟨ml₀, ml₁, hpl₀, hpl₁⟩
        · exact .inl ⟨vl₀, vl₁, ms₀ + ml₀ + 1, ms₁ + ml₁ + 1,
            .matchInl (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hl₀ nofun),
            .matchInl (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hl₁ nofun), hrl⟩
        · exact .inr ⟨ms₀ + ml₀ + 1, ms₁ + ml₁ + 1,
            .matchInl (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hpl₀ nofun),
            .matchInl (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hpl₁ nofun)⟩
      · rcases (hr.substMany (EnvSimRel.single (tmpVar j₁) hrb)).eval_closed with
          ⟨vr₀, vr₁, mr₀, mr₁, hr₀, hr₁, hrr⟩ | ⟨mr₀, mr₁, hpr₀, hpr₁⟩
        · exact .inl ⟨vr₀, vr₁, ms₀ + mr₀ + 1, ms₁ + mr₁ + 1,
            .matchInr (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hr₀ nofun),
            .matchInr (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hr₁ nofun), hrr⟩
        · exact .inr ⟨ms₀ + mr₀ + 1, ms₁ + mr₁ + 1,
            .matchInr (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun) (HLLC.StepEval.mono_fuel (by omega) hpr₀ nofun),
            .matchInr (HLLC.StepEval.mono_fuel (by omega) hs₁ nofun) (HLLC.StepEval.mono_fuel (by omega) hpr₁ nofun)⟩
    · exact .inr ⟨ms₀ + 1, ms₁ + 1, .matchAbort (HLLC.StepEval.mono_fuel (by omega) hps₀ nofun) trivial,
        .matchAbort (HLLC.StepEval.mono_fuel (by omega) hps₁ nofun) trivial⟩
  | _, _, _, .appVar _ hlk _ => cases hlk
  | _, _, _, .appVal hr ha =>
    rcases ha.eval_closed with ⟨va₀, va₁, ma₀, ma₁, ha₀, ha₁, hra⟩ | ⟨ma₀, ma₁, hpa₀, hpa₁⟩
    · rcases hr.2.2.2 va₀ va₁ hra with ⟨o₀, o₁, mf₀, mf₁, hf₀, hf₁, hro⟩ | ⟨mf₀, mf₁, hpf₀, hpf₁⟩
      · obtain ⟨m₀, hm₀⟩ := stepEval_app_of_pure_val (.val 0 _) ha₀ hf₀ nofun
        obtain ⟨m₁, hm₁⟩ := stepEval_app_of_pure_val (.val 0 _) ha₁ hf₁ nofun
        exact .inl ⟨o₀, o₁, m₀, m₁, hm₀, hm₁, hro⟩
      · obtain ⟨m₀, hm₀⟩ := stepEval_app_of_pure_val (.val 0 _) ha₀ hpf₀ nofun
        obtain ⟨m₁, hm₁⟩ := stepEval_app_of_pure_val (.val 0 _) ha₁ hpf₁ nofun
        exact .inr ⟨m₀, m₁, hm₀, hm₁⟩
    · exact .inr ⟨ma₀ + 1, ma₁ + 1,
        .appAbortArg (.val ma₀ _) (HLLC.StepEval.mono_fuel (by omega) hpa₀ nofun) trivial,
        .appAbortArg (.val ma₁ _) (HLLC.StepEval.mono_fuel (by omega) hpa₁ nofun) trivial⟩
termination_by e₀.numNodes
decreasing_by
  all_goals
    simp only [HLLC.Expr.numNodes, Expr.substMany_cons, Expr.substMany_nil, HLLC.Expr.numNodes_subst]
    omega

theorem PureBodyTypedSim.valRel_lam (idx : Nat) {b₀ b₁ : HLLC.Expr} {τ_arg τ_ret : HLLC.Ty}
    (hao : AppOnlySim b₀ b₁) (hb : PureBodyTypedSim [(tmpVar idx, τ_arg)] b₀ b₁ τ_ret) :
    ValRel (.fn τ_arg τ_ret) (.lam (tmpVar idx) b₀) (.lam (tmpVar idx) b₁) := by
  refine ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hao.closureEquiv_lam _, fun arg₀ arg₁ harg => ?_⟩
  rcases (hb.substMany (EnvSimRel.single (tmpVar idx) harg)).eval_closed with
    ⟨o₀, o₁, m₀, m₁, hs₀, hs₁, hro⟩ | ⟨m₀, m₁, hp₀, hp₁⟩
  · exact .inl ⟨o₀, o₁, m₀ + 1, m₁ + 1, .appVal (.val m₀ _) (.val m₀ _) hs₀, .appVal (.val m₁ _) (.val m₁ _) hs₁, hro⟩
  · exact .inr ⟨m₀ + 1, m₁ + 1, .appVal (.val m₀ _) (.val m₀ _) hp₀, .appVal (.val m₁ _) (.val m₁ _) hp₁⟩

/-- Parameterized outer value simulation relation refining `HLLCValEquiv` while allowing reflexive dead leaves. -/
def GenValRel (R : HLLC.Ty → HLLC.Ty → HLLC.Val → HLLC.Val → Prop) :
    HLLC.Ty → HLLC.Val → HLLC.Val → Prop
  | .bool, v₀, v₁ | .int, v₀, v₁ | .unit, v₀, v₁ => v₀ = v₁
  | .pair τ₀ τ₁, v₀, v₁ =>
      v₀ = v₁ ∨ ∃ a₀ b₀ a₁ b₁, v₀ = .pair a₀ b₀ ∧ v₁ = .pair a₁ b₁ ∧
        GenValRel R τ₀ a₀ a₁ ∧ GenValRel R τ₁ b₀ b₁
  | .sum τ₀ τ₁, v₀, v₁ =>
      v₀ = v₁ ∨ (∃ a₀ a₁, v₀ = .inl a₀ ∧ v₁ = .inl a₁ ∧ GenValRel R τ₀ a₀ a₁) ∨
      (∃ b₀ b₁, v₀ = .inr b₀ ∧ v₁ = .inr b₁ ∧ GenValRel R τ₁ b₀ b₁)
  | .fn τ_arg τ_ret, f₀, f₁ =>
      f₀ = f₁ ∨ R τ_arg τ_ret f₀ f₁

abbrev OuterValRel : HLLC.Ty → HLLC.Val → HLLC.Val → Prop :=
  GenValRel (fun τ_arg τ_ret => ValRel (.fn τ_arg τ_ret))

theorem GenValRel.refl {R} (τ : HLLC.Ty) (v : HLLC.Val) : GenValRel R τ v v := by
  cases τ <;> simp [GenValRel]

theorem GenValRel.symm {R} (hsym : ∀ {τ_a τ_r f₀ f₁}, R τ_a τ_r f₀ f₁ → R τ_a τ_r f₁ f₀)
    {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val} (h : GenValRel R τ v₀ v₁) : GenValRel R τ v₁ v₀ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => exact Eq.symm h
  | pair _ _ ih₀ ih₁ =>
    rcases h with rfl | ⟨a₀, b₀, a₁, b₁, rfl, rfl, h₀, h₁⟩
    · exact .inl rfl
    · exact .inr ⟨a₁, b₁, a₀, b₀, rfl, rfl, ih₀ h₀, ih₁ h₁⟩
  | sum _ _ ih₀ ih₁ =>
    rcases h with rfl | ⟨a₀, a₁, rfl, rfl, ha⟩ | ⟨b₀, b₁, rfl, rfl, hb⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨a₁, a₀, rfl, rfl, ih₀ ha⟩)
    · exact .inr (.inr ⟨b₁, b₀, rfl, rfl, ih₁ hb⟩)
  | fn _ _ _ _ =>
    rcases h with rfl | hr
    · exact .inl rfl
    · exact .inr (hsym hr)

theorem GenValRel.to_valEquiv {R}
    (heqv : ∀ {τ_a τ_r f₀ f₁}, R τ_a τ_r f₀ f₁ → HLLCValEquiv f₀ f₁)
    {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val} (h : GenValRel R τ v₀ v₁) : HLLCValEquiv v₀ v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => subst h; exact .refl _
  | pair _ _ ih₀ ih₁ =>
    rcases h with rfl | ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩
    · exact .refl _
    · exact .pair (ih₀ h₀) (ih₁ h₁)
  | sum _ _ ih₀ ih₁ =>
    rcases h with rfl | ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
    · exact .refl _
    · exact .inl (ih₀ ha)
    · exact .inr (ih₁ hb)
  | fn _ _ _ _ =>
    rcases h with rfl | hr
    · exact .refl _
    · exact heqv hr

theorem GenValRel.eq_of_hasNoFn {R} {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val}
    (h : GenValRel R τ v₀ v₁) (hnf : hllcTyHasNoFn τ = Bool.true) : v₀ = v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => exact h
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    rcases h with rfl | ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩
    · rfl
    · rw [ih₀ h₀ hnf.1, ih₁ h₁ hnf.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    rcases h with rfl | ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
    · rfl
    · rw [ih₀ ha hnf.1]
    · rw [ih₁ hb hnf.2]
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at hnf

theorem OuterValRel.of_valRel {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val} (h : ValRel τ v₀ v₁) :
    OuterValRel τ v₀ v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool => obtain ⟨_, rfl, rfl⟩ := h; rfl
  | int => obtain ⟨_, rfl, rfl⟩ := h; rfl
  | unit => obtain ⟨rfl, rfl⟩ := h; rfl
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨a₀, b₀, a₁, b₁, rfl, rfl, h₀, h₁⟩ := h
    exact .inr ⟨a₀, b₀, a₁, b₁, rfl, rfl, ih₀ h₀, ih₁ h₁⟩
  | sum _ _ ih₀ ih₁ =>
    rcases h with ⟨a₀, a₁, rfl, rfl, ha⟩ | ⟨b₀, b₁, rfl, rfl, hb⟩
    · exact .inr (.inl ⟨a₀, a₁, rfl, rfl, ih₀ ha⟩)
    · exact .inr (.inr ⟨b₀, b₁, rfl, rfl, ih₁ hb⟩)
  | fn _ _ _ _ => exact .inr h

mutual
  private theorem hasVar_subst_imp (e : HLLC.Expr) (x : Var) (v : HLLC.Val) (z : Var)
      (h : (e.subst x v).hasVar z = Bool.true) : e.hasVar z = Bool.true ∧ x ≠ z := by
    cases e with
    | val _ | panic => simp [HLLC.Expr.subst, HLLC.Expr.hasVar] at h
    | var y =>
      dsimp [HLLC.Expr.subst] at h; split at h
      · simp [HLLC.Expr.hasVar] at h
      · rename_i hne; simp only [HLLC.Expr.hasVar, beq_iff_eq] at h ⊢
        subst h; exact ⟨rfl, fun hc => hne (beq_iff_eq.mpr hc.symm)⟩
    | unop _ a | fst a | snd a | inl a | inr a =>
      exact hasVar_subst_imp a x v z h
    | binop _ a b | pair a b | app a b =>
      simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_true] at h ⊢
      rcases h with ha | hb
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp a x v z ha; exact ⟨.inl h₁, h₂⟩
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp b x v z hb; exact ⟨.inr h₁, h₂⟩
    | ite c t f =>
      simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_true] at h ⊢
      rcases h with (hc | ht) | hf
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp c x v z hc; exact ⟨.inl (.inl h₁), h₂⟩
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp t x v z ht; exact ⟨.inl (.inr h₁), h₂⟩
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp f x v z hf; exact ⟨.inr h₁, h₂⟩
    | letIn y a b | loop a y b =>
      simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h ⊢
      rcases h with ha | ⟨hyz, hb⟩
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp a x v z ha; exact ⟨.inl h₁, h₂⟩
      · split at hb
        · rename_i hyx; rw [beq_iff_eq] at hyx; subst hyx; exact ⟨.inr ⟨hyz, hb⟩, hyz⟩
        · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp b x v z hb; exact ⟨.inr ⟨hyz, h₁⟩, h₂⟩
    | lam y b =>
      simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.and_eq_true, bne_iff_ne] at h ⊢
      obtain ⟨hyz, hb⟩ := h
      split at hb
      · rename_i hyx; rw [beq_iff_eq] at hyx; subst hyx; exact ⟨⟨hyz, hb⟩, hyz⟩
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp b x v z hb; exact ⟨⟨hyz, h₁⟩, h₂⟩
    | matchSum s x₀ l x₁ r =>
      simp only [HLLC.Expr.subst, HLLC.Expr.hasVar, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h ⊢
      rcases h with (hs | ⟨hx₀, hl⟩) | ⟨hx₁, hr⟩
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp s x v z hs; exact ⟨.inl (.inl h₁), h₂⟩
      · split at hl
        · rename_i he; rw [beq_iff_eq] at he; subst he; exact ⟨.inl (.inr ⟨hx₀, hl⟩), hx₀⟩
        · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp l x v z hl; exact ⟨.inl (.inr ⟨hx₀, h₁⟩), h₂⟩
      · split at hr
        · rename_i he; rw [beq_iff_eq] at he; subst he; exact ⟨.inr ⟨hx₁, hr⟩, hx₁⟩
        · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp r x v z hr; exact ⟨.inr ⟨hx₁, h₁⟩, h₂⟩
    | call _ args => exact hasVarList_subst_imp args x v z h

  private theorem hasVarList_subst_imp (es : List HLLC.Expr) (x : Var) (v : HLLC.Val) (z : Var)
      (h : HLLC.Expr.hasVarList z (HLLC.Expr.substList x v es) = Bool.true) :
      HLLC.Expr.hasVarList z es = Bool.true ∧ x ≠ z := by
    cases es with
    | nil => simp [HLLC.Expr.substList, HLLC.Expr.hasVarList] at h
    | cons e rest =>
      simp only [HLLC.Expr.substList, HLLC.Expr.hasVarList, Bool.or_eq_true] at h ⊢
      rcases h with he | hr
      · obtain ⟨h₁, h₂⟩ := hasVar_subst_imp e x v z he; exact ⟨.inl h₁, h₂⟩
      · obtain ⟨h₁, h₂⟩ := hasVarList_subst_imp rest x v z hr; exact ⟨.inr h₁, h₂⟩
end

theorem Expr.hasVar_substMany_imp {e : HLLC.Expr} {ρ : HLLCEnv} {z : Var}
    (h : (e.substMany ρ).hasVar z = Bool.true) : e.hasVar z = Bool.true ∧ ρ.lookup? z = none := by
  induction ρ generalizing e with
  | nil => exact ⟨h, rfl⟩
  | cons p tl ih =>
    rcases p with ⟨x, v⟩
    obtain ⟨h₁, hnone⟩ := ih h
    obtain ⟨h₀, hxz⟩ := hasVar_subst_imp e x v z h₁
    exact ⟨h₀, by simp [HLLCEnv.lookup?, hxz, hnone]⟩

/-! ## 2. Reorganization `EnvState.SemWF` Preservation (`ReorgEnv.preserves_semWF`) -/

private theorem abs_eq_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {v_old w_new : Val}
    (hna : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v_old) (hupd : Ω.update h w_new = some Ω') :
    Ω'.abs = Ω.abs := by
  rcases State.update_decomp hlook hupd with ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨hia, _⟩
  · rfl
  · rw [hna] at hia; cases hia

private theorem hasNoDeadLeaves_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.hasNoDeadLeaves = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Val.hasNoDeadLeaves, Bool.and_eq_true] at hp ⊢
    exact ⟨iha hp.1, ihb hp.2⟩
  | left a _ iha => exact iha hp
  | right a _ iha => exact iha hp
  | bot _ | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem containsBorrowShrResWithTy_false_of_isPlain {v : Val} (hp : v.isPlainVal = Bool.true)
    (ℓ : Loan) (τ : Ty) : v.containsBorrowShrResWithTy ℓ τ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.containsBorrowShrResWithTy, iha hp.1, ihb hp.2]
  | left a _ iha => exact iha hp
  | right a _ iha => exact iha hp
  | bot _ | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem ReleaseAbsValsHLLC.borrowMut_tys_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd) =
      pairs.map (fun p => eraseTySharp p.2.2) := by
  induction hrel with
  | nil _ => rfl
  | plain hplain _ ih =>
    simpa [Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hplain)] using ih
  | sharedBorrow _ _ ih => simpa [Val.activeBorrowsMutTyped] using ih
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ hty _ ih =>
    simp [Val.activeBorrowsMutTyped, hty, ih]

private theorem ReleaseAbsValsHLLC.containsSymWithTy_inv {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {σ : SymId} {τ : Ty}
    (hc : Ω'.containsSymWithTy σ τ) :
    Ω.containsSymWithTy σ τ ∨ ∃ u, (u, σ, τ) ∈ pairs := by
  induction hrel with
  | nil _ => exact .inl hc
  | plain _ _ ih => exact ih hc
  | @sharedBorrow Ω₀ _ ℓ₀ τ₀ _ u₀ _ _ hfresh _ ih =>
    rcases ih hc with (⟨id, w, hg, hs⟩ | ⟨B, hB, w, hw, hs⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw; simp [Val.containsSymWithTy] at hs
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, w, hg, hs⟩)
    · exact .inl (.inr ⟨B, hB, w, hw, hs⟩)
    · exact .inr ⟨u, hm⟩
  | @mutBorrow Ω₀ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ hfreshAnon _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, w, hg, hs⟩ | ⟨B, hB, w, hw, hs⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
        simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact .inr ⟨u₀, .head _⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, w, hg, hs⟩)
    · exact .inl (.inr ⟨B, hB, w, hw, hs⟩)
    · exact .inr ⟨u, .tail _ hm⟩

private theorem lookup?_bindReleaseTupleEnv_symVar_of_ne (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) {σ : SymId}
    (hne : ∀ p ∈ pairs, p.2.1 ≠ σ) :
    (bindReleaseTupleEnv ρ pairs hv?).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction pairs generalizing ρ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    have hstep (w : HLLC.Val) :
        (((ρ.set (symVar σ₀) w).set (anonVar u₀) w).lookup? (symVar σ)) = ρ.lookup? (symVar σ) := by
      have hs : symVar σ ≠ symVar σ₀ := mt symVar_inj.mp (hne (u₀, σ₀, τ₀) (.head _)).symm
      simp [(anonVar_ne_symVar u₀ σ).symm, hs]
    cases rest with
    | nil => exact hstep _
    | cons p₁ rs =>
      have hne' : ∀ p ∈ p₁ :: rs, p.2.1 ≠ σ := fun p hp => hne p (.tail _ hp)
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact (ih _ (some v_rest) hne').trans (hstep v₀)
        | _ => exact (ih _ none hne').trans (hstep _)
      | none => exact (ih _ none hne').trans (hstep _)

private theorem bindReleaseTupleEnv_sym_hasType (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) {hv : HLLC.Val}
    (hnd : (pairs.map (fun p => p.2.1)).Nodup)
    (ht : HLLC.ValHasType [] hv (mkTupleTy (pairs.map (fun p => eraseTySharp p.2.2))))
    {u : Unnamed} {σ : SymId} {τ : Ty} (hm : (u, σ, τ) ∈ pairs) :
    ∃ w, (bindReleaseTupleEnv ρ pairs (some hv)).lookup? (symVar σ) = some w ∧
      HLLC.ValHasType [] w (eraseTySharp τ) := by
  induction pairs generalizing ρ hv with
  | nil => cases hm
  | cons p₀ rest ih =>
    rcases p₀ with ⟨u₀, σ₀, τ₀⟩
    obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
    cases rest with
    | nil =>
      rcases List.mem_singleton.mp hm with ⟨⟩
      exact ⟨hv, by simp [bindReleaseTupleEnv, (anonVar_ne_symVar u σ).symm], ht⟩
    | cons p₁ rs =>
      cases ht with | @pair v₀ v_rest _ _ ht₀ ht_rest =>
      dsimp only [bindReleaseTupleEnv]
      rcases List.mem_cons.mp hm with hEq | htl
      · cases hEq
        refine ⟨v₀, ?_, ht₀⟩
        rw [lookup?_bindReleaseTupleEnv_symVar_of_ne _ _ _
          (fun p hp he => hnot_in (List.mem_map.mpr ⟨p, hp, he⟩))]
        simp [(anonVar_ne_symVar u σ).symm]
      · exact ih _ hnd_rest ht_rest htl

private theorem hole_insideAbs_of_root_abs {h : Hole} {a : AbsId} {i : Nat}
    (hr : h.root = .abs a i) : h.insideAbs = Bool.true := by
  induction h with
  | id _ => simp [Hole.root] at hr
  | abs _ _ => rfl
  | step _ _ ih => exact ih hr

private theorem hole_insideAbs_false_of_root_ne_abs {h : Hole}
    (hne : ∀ a i, h.root ≠ .abs a i) : h.insideAbs = Bool.false := by
  induction h with
  | id _ => rfl
  | abs a i => exact False.elim (hne a i rfl)
  | step _ _ ih => exact ih hne

private theorem abs_eq_of_nodup_absId' {As : List RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
    {A₁ A₂ : RegionAbs} (h₁ : A₁ ∈ As) (h₂ : A₂ ∈ As) (heid : A₁.absId = A₂.absId) : A₁ = A₂ := by
  induction As with
  | nil => cases h₁
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnodup.1 ⟨A₂, h₂', heid.symm⟩)
    · exact False.elim (hnodup.1 ⟨A₁, h₁', heid⟩)
    · exact ih hnodup.2 h₁' h₂'

private theorem endMutBorrow_preserves_abs_wt {prog_hllc : HLLC.Prog} {S : EnvState} {Ω₁ Ω' : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {ρ' : HLLCEnv}
    (hS : S.SemWF prog_hllc)
    (hbor : S.Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : S.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (happly : ApplyReorgEndMutEnv S.Ω Ω' h_loan h_borrow ℓ τ v S.ρ ρ')
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) :
    ∀ B' ∈ Ω'.abs, ∃ f, ρ'.lookup? (backVar B'.absId) = some f ∧
      ClosureSemWF (mkTupleTy B'.loanMutTys) (mkTupleTy B'.borrowMutTys) f := by
  have habs₁ := abs_eq_of_update_not_insideAbs hnotInAbs hbor hupd₁
  cases happly with
  | envRoot hnotAbs _ =>
    intro B' hB'
    rw [abs_eq_of_update_not_insideAbs (hole_insideAbs_false_of_root_ne_abs hnotAbs) hlook₁ hupd₂, habs₁] at hB'
    rw [applyHoleUpdateEnv_lookup?_backVar]
    exact hS.abs_wt B' hB'
  | @absNone absId _ hroot hnone =>
    have habsId : h_loan.absId? = some absId := by rw [Hole.absId?_eq_root_absId?, hroot]; rfl
    rcases State.update_decomp hlook₁ hupd₂ with ⟨hna, _⟩ | ⟨_, absId', A, idx, _, rn, habsId', hfind₁, _, _, rfl, _⟩
    · rw [hole_insideAbs_of_root_abs hroot] at hna; cases hna
    · cases habsId'.symm.trans habsId
      have hfind : S.Ω.findAbs? absId = some A := by simpa [State.findAbs?, habs₁] using hfind₁
      have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)
      have hfind' : (Ω₁.updateAbsVals absId (A.vals.set idx rn)).findAbs? absId = some { A with vals := A.vals.set idx rn } := by
        have hf : Ω₁.findAbs? A.absId = some A := hA_id ▸ hfind₁
        simpa [hA_id] using State.findAbs?_updateAbsVals_self hf (A.vals.set idx rn)
      exfalso; rcases hnone with hn | hn <;> simp [hfind, hfind'] at hn
  | @absSome absId _ A A' hv? e_tr hroot hA hA' heval htr =>
    have habsId : h_loan.absId? = some absId := by rw [Hole.absId?_eq_root_absId?, hroot]; rfl
    rcases State.update_decomp hlook₁ hupd₂ with ⟨hna, _⟩ | ⟨_, absId', A_u, idx, _, rn, habsId', hfind₁, _, hidx, rfl, hr⟩
    · rw [hole_insideAbs_of_root_abs hroot] at hna; cases hna
    · cases habsId'.symm.trans habsId
      have hfind : S.Ω.findAbs? absId = some A_u := by simpa [State.findAbs?, habs₁] using hfind₁
      cases hA.symm.trans hfind
      have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hA)
      have hfind' : (Ω₁.updateAbsVals absId (A.vals.set idx rn)).findAbs? absId = some { A with vals := A.vals.set idx rn } := by
        have hf : Ω₁.findAbs? A.absId = some A := hA_id ▸ hfind₁
        simpa [hA_id] using State.findAbs?_updateAbsVals_self hf (A.vals.set idx rn)
      cases hA'.symm.trans hfind'
      obtain ⟨hv, rfl, _, _, hevp_hv⟩ := HoleOrValToExprHLLC.stepEval_of_lookup_borrowMut [] hS.wf hnotInAbs hbor htr heval
      obtain ⟨hv_pl, hty_v⟩ := Val.hasPlainTy_iff.mp (hplain_abs (hole_insideAbs_of_root_abs hroot))
      subst hty_v
      have hhv_wt := hS.valHasType_of_evalValWithPrev_noDeadLeaves hevp_hv rfl (hasNoDeadLeaves_of_isPlainVal hv_pl)
        (fun σ' τ' hs => State.containsSymWithTy_of_lookup hbor (by simpa [Val.containsSymWithTy] using hs))
        (fun ℓ' τ' hb => by rw [containsBorrowShrResWithTy_false_of_isPlain hv_pl] at hb; cases hb)
      have hbm_eq : ({ A with vals := A.vals.set idx rn } : RegionAbs).borrowMutTys = A.borrowMutTys :=
        List.map_flatMap_set_eq_of_eq Val.activeBorrowsMutTyped Prod.snd hidx
          (hr.activeBorrowsMutTyped_snd_eq rfl (by simp [(activeLoansBorrows_eq_nil_of_isPlainVal hv_pl).2, Val.activeBorrowsMutTyped]))
      intro B' hB'
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB₁, hB'_eq⟩ := hB'; rw [habs₁] at hB₁
      by_cases he : B.absId == absId
      · simp only [he, ↓reduceIte] at hB'_eq; subst hB'_eq
        have hBA : B = A := abs_eq_of_nodup_absId' hS.wf.wf_Ω.allUniqueAbs hB₁ (List.mem_of_find?_eq_some hA) ((eq_of_beq he).trans hA_id.symm)
        subst hBA; subst hA_id
        obtain ⟨f_A, hlk_A, hf_A⟩ := hS.abs_wt B hB₁
        refine ⟨_, by rw [HLLCEnv.lookup?_set]; simp; rfl, ?_⟩
        rw [hbm_eq]
        exact mkReorgEndMutClosureBody_closureSemWF (borrowMutTys_hasNoFn B) hS.wf.no_tmp hlk_A hf_A hhv_wt
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hB'_eq; subst hB'_eq
        have hne_bv : backVar B.absId ≠ backVar absId := fun hc => by rw [backVar_inj.mp hc, beq_self_eq_true] at he; exact he rfl
        rw [HLLCEnv.lookup?_set]; simp only [hne_bv, ↓reduceIte]
        exact hS.abs_wt B hB₁

theorem ReorgEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : SymMode} {S S' : EnvState}
    (hreorg : ReorgEnv m S S') (hS : S.SemWF prog_hllc) : S'.SemWF prog_hllc := by
  induction hreorg with
  | none => exact hS
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hS)
  | @endMutBorrow S₀ Ω₁ Ω' h_loan h_borrow ℓ τ v ρ' hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    obtain ⟨hlook₁, _⟩ := reorg_endMutBorrow_loanShr hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hS.wf.loanShrClean
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
    refine ⟨(ReorgEnv.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, endMutBorrow_preserves_abs_wt hS hbor hnotInAbs hupd₁ hlook₁ hupd₂ happly hplain_abs⟩
    rw [EnvState.ρ_stepTo, happly.lookup?_symVar]
    rcases State.containsSymWithTy_of_update hlook₁ hupd₂ hc with hc₁ | hv
    · rcases State.containsSymWithTy_of_update hbor hupd₁ hc₁ with h₀ | hbot
      · exact hS.sym_wt σ' τ_s h₀
      · simp [Val.containsSymWithTy] at hbot
    · exact hS.sym_wt σ' τ_s (State.containsSymWithTy_of_lookup hbor (by simpa [Val.containsSymWithTy] using hv))
  | @endSharedReservedBorrow S₀ Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    refine ⟨(ReorgEnv.endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h₀ | hbot
      · exact hS.sym_wt σ' τ_s h₀
      · simp [Val.containsSymWithTy] at hbot
    · rw [EnvState.Ω_stepTo, abs_eq_of_update_not_insideAbs hnotInAbs hlook hupd] at hB'; exact hS.abs_wt B' hB'
  | @endSharedLoan S₀ Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    refine ⟨(ReorgEnv.endSharedLoan hlook hnoBor hupd hfres_abs huniq (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h₀ | hv
      · exact hS.sym_wt σ' τ_s h₀
      · exact hS.sym_wt σ' τ_s (State.containsSymWithTy_of_lookup hlook (by simpa [Val.containsSymWithTy] using hv))
    · obtain ⟨B, hB, hid, hbt⟩ := State.abs_backFnTy_of_update hS.wf.wf_Ω.allUniqueAbs hlook hupd rfl rfl rfl hB'
      obtain ⟨f, hlk, hf⟩ := hS.abs_wt B hB
      exact ⟨f, hid ▸ hlk, ClosureSemWF.of_backFnTy_eq hbt hf⟩
  | @activateReserved S₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v ρ' hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    obtain ⟨_, hlook₃, _⟩ := reorg_activateReserved_loanShr hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hS.wf.loanShrClean
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
    refine ⟨(ReorgEnv.activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, href.lookup?_sym_back_eq.1]
      rcases State.containsSymWithTy_of_update hlook₃ hupd₂ hc with hc₃ | hlm
      · rcases State.containsSymWithTy_of_update hbor hupd₁ hc₃ with h₀ | hbm
        · exact hS.sym_wt σ' τ_s h₀
        · exact hS.sym_wt σ' τ_s (State.containsSymWithTy_of_lookup hloan (by simpa [Val.containsSymWithTy] using hbm))
      · simp [Val.containsSymWithTy] at hlm
    · rw [EnvState.ρ_stepTo, href.lookup?_sym_back_eq.2]
      rw [EnvState.Ω_stepTo, abs_eq_of_update_not_insideAbs hloanNotAbs hlook₃ hupd₂, abs_eq_of_update_not_insideAbs hborNotAbs hbor hupd₁] at hB'
      exact hS.abs_wt B' hB'
  | @expandPair S₀ Ω' h σ σ₀ σ₁ τ₀ τ₁ hv₀ hv₁ hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    obtain ⟨hv_p, hlk_p, hwt_p⟩ := hS.sym_wt σ (.pair τ₀ τ₁) (State.containsSymWithTy_of_lookup hlook (by simp [Val.containsSymWithTy]))
    rw [hlook_ρ] at hlk_p; injection hlk_p with he; subst he
    cases hwt_p with | pair hwt₀ hwt₁ =>
    refine ⟨(ReorgEnv.expandPair hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with hold | hnew
      · have hne₁ : symVar σ' ≠ symVar σ₁ := mt symVar_inj.mp fun he => hfresh₁ (he ▸ State.containsSym_of_containsSymWithTy hold)
        have hne₀ : symVar σ' ≠ symVar σ₀ := mt symVar_inj.mp fun he => hfresh₀ (he ▸ State.containsSym_of_containsSymWithTy hold)
        rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; simp only [hne₁, hne₀, ↓reduceIte]
        exact hS.sym_wt σ' τ_s hold
      · simp only [Val.containsSymWithTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnew
        rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hv₀, by simp [mt symVar_inj.mp hne], hwt₀⟩
        · exact ⟨hv₁, by simp, hwt₁⟩
    · obtain ⟨B, hB, hid, hbt⟩ := State.abs_backFnTy_of_update hS.wf.wf_Ω.allUniqueAbs hlook hupd rfl rfl rfl hB'
      obtain ⟨f, hlk, hf⟩ := hS.abs_wt B hB
      exact ⟨f, by simp [(symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm, hid, hlk],
        ClosureSemWF.of_backFnTy_eq hbt hf⟩
  | @endAbstraction S₀ Ω' A pairs shrPairs ρ' hm hA hrel happly huniq =>
    obtain ⟨hlm, _, _, hnd_s, hfr_s, _, _⟩ := hrel.struct_props
    have hbm := hrel.borrowMut_tys_eq
    cases happly with | @mk hv_out? ρ' heval hshr =>
    obtain ⟨f_A, hlk_A, hf_A⟩ := hS.abs_wt A (List.mem_of_find?_eq_some hA)
    have hlm_ty : mkTupleTy A.loanMutTys = .unit := by simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, hlm, mkTupleTy]
    have hbm_ty : mkTupleTy A.borrowMutTys = mkTupleTy (pairs.map (fun p => eraseTySharp p.2.2)) := by
      simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hbm]
    obtain ⟨hv_out, hpure_A, hwt_out⟩ := hf_A.2 (.lit .unit) (hlm_ty.symm ▸ .litUnit)
    rw [Expr.substMany_app, Expr.substMany_var, hlk_A, Expr.substMany_val] at heval
    cases heval.det hpure_A
    refine ⟨(ReorgEnv.endAbstraction hm hA hrel (.mk (by rw [Expr.substMany_app, Expr.substMany_var, hlk_A, Expr.substMany_val]; exact hpure_A) hshr) huniq (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, hshr.lookup?_symVar]
      rcases hrel.containsSymWithTy_inv hc with hrem | ⟨u, hm_p⟩
      · have hrem_s : (S₀.Ω.removeAbs A.absId).containsSym σ' := State.containsSym_of_containsSymWithTy hrem
        rw [lookup?_bindReleaseTupleEnv_symVar_of_ne _ _ _ (fun p hp he => hfr_s p hp (he ▸ hrem_s)), HLLCEnv.lookup?_erase]
        simp only [symVar_ne_backVar σ' A.absId, ↓reduceIte]
        rcases hrem with ⟨id, w, hg, hs⟩ | ⟨B, hB, w, hw, hs⟩
        · exact hS.sym_wt σ' τ_s (.inl ⟨id, w, hg, hs⟩)
        · exact hS.sym_wt σ' τ_s (.inr ⟨B, (List.mem_filter.mp hB).1, w, hw, hs⟩)
      · exact bindReleaseTupleEnv_sym_hasType _ _ hnd_s (hbm_ty ▸ hwt_out) hm_p
    · rw [EnvState.Ω_stepTo, hrel.abs_eq] at hB'
      simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB'
      rw [EnvState.ρ_stepTo, hshr.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv, HLLCEnv.lookup?_erase]
      simp only [mt backVar_inj.mp hB'.2, ↓reduceIte]
      exact hS.abs_wt B' hB'.1

theorem ReorgStarEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : SymMode} {S S' : EnvState}
    (h : ReorgStarEnv m S S') (hS : S.SemWF prog_hllc) : S'.SemWF prog_hllc := by
  induction h with
  | refl _ => exact hS
  | step hhead _ ih => exact ih (hhead.preserves_semWF hS)

/-! ## 3. Pure Closure Step Simulation (`PureFnSim`, `PureStepSim`) -/

/-- Strong first-order closure simulation preserving both `ClosureEquiv` and non-`.div`
    application steps under any program `prog`. -/
def PureFnSim (f₀ f₁ : HLLC.Val) : Prop :=
  (∃ x₀ b₀, f₀ = .lam x₀ b₀) ∧ (∃ x₁ b₁, f₁ = .lam x₁ b₁) ∧ ClosureEquiv f₀ f₁ ∧
  (∀ prog arg m₀ res₀, res₀ ≠ .div →
    HLLC.StepEval prog m₀ (.app (.val f₀) (.val arg)) res₀ →
    ∃ m₁, HLLC.StepEval prog m₁ (.app (.val f₁) (.val arg)) res₀) ∧
  (∀ prog arg m₁ res₁, res₁ ≠ .div →
    HLLC.StepEval prog m₁ (.app (.val f₁) (.val arg)) res₁ →
    ∃ m₀, HLLC.StepEval prog m₀ (.app (.val f₀) (.val arg)) res₁)

theorem PureFnSim.refl_lam (x : Var) (b : HLLC.Expr) : PureFnSim (.lam x b) (.lam x b) :=
  ⟨⟨x, b, rfl⟩, ⟨x, b, rfl⟩, .refl _, fun _ _ m _ _ h => ⟨m, h⟩, fun _ _ m _ _ h => ⟨m, h⟩⟩

theorem PureFnSim.symm {f₀ f₁ : HLLC.Val} (h : PureFnSim f₀ f₁) : PureFnSim f₁ f₀ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

theorem PureFnSim.to_valEquiv {f₀ f₁ : HLLC.Val} (h : PureFnSim f₀ f₁) : HLLCValEquiv f₀ f₁ := by
  rcases h with ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hcl, _⟩
  exact .lam hcl

/-- Syntactic/pure step simulation for closure bodies under `PureFnSim`. -/
inductive PureStepSim : HLLC.Expr → HLLC.Expr → Prop where
  | refl (e : HLLC.Expr) : PureStepSim e e
  | pureClosed {e₀ e₁ : HLLC.Expr} {v : HLLC.Val}
      (hc₀ : ∀ x, e₀.hasVar x = Bool.false) (hc₁ : ∀ x, e₁.hasVar x = Bool.false)
      (h₀ : EvalPureHLLC e₀ (some v)) (h₁ : EvalPureHLLC e₁ (some v)) :
      PureStepSim e₀ e₁
  | unop {op : LeanDev.LLBC.UnOp} {e₀ e₁ : HLLC.Expr} :
      PureStepSim e₀ e₁ → PureStepSim (.unop op e₀) (.unop op e₁)
  | binop {op : LeanDev.LLBC.BinOp} {a₀ a₁ b₀ b₁ : HLLC.Expr} :
      PureStepSim a₀ a₁ → PureStepSim b₀ b₁ → PureStepSim (.binop op a₀ b₀) (.binop op a₁ b₁)
  | pair {a₀ a₁ b₀ b₁ : HLLC.Expr} :
      PureStepSim a₀ a₁ → PureStepSim b₀ b₁ → PureStepSim (.pair a₀ b₀) (.pair a₁ b₁)
  | fst {e₀ e₁ : HLLC.Expr} : PureStepSim e₀ e₁ → PureStepSim (.fst e₀) (.fst e₁)
  | snd {e₀ e₁ : HLLC.Expr} : PureStepSim e₀ e₁ → PureStepSim (.snd e₀) (.snd e₁)
  | inl {e₀ e₁ : HLLC.Expr} : PureStepSim e₀ e₁ → PureStepSim (.inl e₀) (.inl e₁)
  | inr {e₀ e₁ : HLLC.Expr} : PureStepSim e₀ e₁ → PureStepSim (.inr e₀) (.inr e₁)
  | ite {c₀ c₁ t₀ t₁ e₀ e₁ : HLLC.Expr} :
      PureStepSim c₀ c₁ → PureStepSim t₀ t₁ → PureStepSim e₀ e₁ →
      PureStepSim (.ite c₀ t₀ e₀) (.ite c₁ t₁ e₁)
  | letIn (x : Var) {a₀ a₁ b₀ b₁ : HLLC.Expr} :
      PureStepSim a₀ a₁ → PureStepSim b₀ b₁ → PureStepSim (.letIn x a₀ b₀) (.letIn x a₁ b₁)
  | matchSum {s₀ s₁ : HLLC.Expr} (x₀ : Var) {l₀ l₁ : HLLC.Expr} (x₁ : Var) {r₀ r₁ : HLLC.Expr} :
      PureStepSim s₀ s₁ → PureStepSim l₀ l₁ → PureStepSim r₀ r₁ →
      PureStepSim (.matchSum s₀ x₀ l₀ x₁ r₀) (.matchSum s₁ x₀ l₁ x₁ r₁)
  | appFn {f₀ f₁ : HLLC.Val} {a₀ a₁ : HLLC.Expr} :
      (f₀ = f₁ ∨ PureFnSim f₀ f₁) → PureStepSim a₀ a₁ → PureStepSim (.app (.val f₀) a₀) (.app (.val f₁) a₁)

theorem PureStepSim.symm {e₀ e₁ : HLLC.Expr} (h : PureStepSim e₀ e₁) : PureStepSim e₁ e₀ := by
  induction h with
  | refl e => exact .refl e
  | pureClosed hc₀ hc₁ h₀ h₁ => exact .pureClosed hc₁ hc₀ h₁ h₀
  | unop _ ih => exact .unop ih
  | binop _ _ iha ihb => exact .binop iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | letIn x _ _ iha ihb => exact .letIn x iha ihb
  | matchSum x₀ x₁ _ _ _ ihs ihl ihr => exact .matchSum x₀ x₁ ihs ihl ihr
  | appFn hf _ iha => exact .appFn (hf.elim (fun h => .inl h.symm) (fun h => .inr h.symm)) iha

theorem PureStepSim.subst {e₀ e₁ : HLLC.Expr} (h : PureStepSim e₀ e₁) (x : Var) (v : HLLC.Val) :
    PureStepSim (e₀.subst x v) (e₁.subst x v) := by
  induction h with
  | refl e => exact .refl (e.subst x v)
  | pureClosed hc₀ hc₁ h₀ h₁ =>
    rw [Expr.subst_of_hasVar_false (hc₀ x), Expr.subst_of_hasVar_false (hc₁ x)]
    exact .pureClosed hc₀ hc₁ h₀ h₁
  | unop _ ih => exact .unop ih
  | binop _ _ iha ihb => exact .binop iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | letIn y _ hb iha ihb =>
    dsimp [HLLC.Expr.subst]; split
    · exact .letIn y iha hb
    · exact .letIn y iha ihb
  | matchSum x₀ x₁ _ hl hr ihs ihl ihr =>
    dsimp [HLLC.Expr.subst]
    exact .matchSum x₀ x₁ ihs (by split; exact hl; exact ihl) (by split; exact hr; exact ihr)
  | appFn hf _ iha => exact .appFn hf iha

theorem PureStepSim.to_appOnlySim {e₀ e₁ : HLLC.Expr} (h : PureStepSim e₀ e₁) : AppOnlySim e₀ e₁ := by
  induction h with
  | refl e => exact .refl e
  | pureClosed hc₀ hc₁ h₀ h₁ => exact .pureClosed hc₀ hc₁ h₀ h₁
  | unop _ ih => exact .unop ih
  | binop _ _ iha ihb => exact .binop iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | letIn x _ _ iha ihb => exact .letIn x iha ihb
  | matchSum x₀ x₁ _ _ _ ihs ihl ihr => exact .matchSum x₀ x₁ ihs ihl ihr
  | appFn hf _ iha => exact .appClosure (hf.elim (fun h => h ▸ .refl _) (fun h => h.2.2.1)) iha

private theorem PureStepSim.stepEval_aux :
    ∀ (N : Nat) {prog : HLLC.Prog} {e₀ e₁ : HLLC.Expr} {m : Nat} {res : HLLC.Result},
      e₀.numNodes ≤ N → PureStepSim e₀ e₁ → HLLC.StepEval prog m e₀ res → res ≠ .div →
      ∃ m', HLLC.StepEval prog (m' + 1) e₁ res
  | 0, _, e₀, _, _, _, hN, _, _, _ => by cases e₀ <;> simp [HLLC.Expr.numNodes] at hN
  | N + 1, prog, _, _, m, res, hN, hsim, hev, hne => by
    have mono {k : Nat} (K : Nat) {e : HLLC.Expr} {r : HLLC.Result} (hle : k ≤ K) (hr : r ≠ .div)
        (h : HLLC.StepEval prog k e r) : HLLC.StepEval prog K e r :=
      HLLC.StepEval.mono_fuel hle h hr
    cases m with
    | zero => cases hev; exact False.elim (hne rfl)
    | succ m_prev =>
    cases hsim with
    | refl _ => exact ⟨m_prev, hev⟩
    | pureClosed _ _ h₀ h₁ =>
      cases h₀ with | val he₀ =>
      cases h₁ with | @val m₁ _ he₁ =>
      have heq := stepEval_det_nondiv hev (HLLC.StepEval.prog_weaken_empty (prog := prog) he₀) hne nofun
      subst heq
      cases m₁ with
      | zero => cases he₁
      | succ m₁' => exact ⟨m₁', HLLC.StepEval.prog_weaken_empty (prog := prog) he₁⟩
    | unop he =>
      cases hev with
      | unopVal ha hop => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha nofun; exact ⟨ma, .unopVal ha' hop⟩
      | unopAbort ha hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha hne; exact ⟨ma, .unopAbort ha' hab⟩
    | binop ha hb =>
      cases hev with
      | binopVal ha₀ hb₀ hop =>
        obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ nofun
        obtain ⟨mb, hb'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hb hb₀ nofun
        exact ⟨ma + mb, .binopVal (mono _ (by omega) nofun ha') (mono _ (by omega) nofun hb') hop⟩
      | binopAbortLeft ha₀ hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ hne; exact ⟨ma, .binopAbortLeft ha' hab⟩
      | binopAbortRight ha₀ hb₀ hab =>
        obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ nofun
        obtain ⟨mb, hb'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hb hb₀ hne
        exact ⟨ma + mb, .binopAbortRight (mono _ (by omega) nofun ha') (mono _ (by omega) hne hb') hab⟩
    | pair ha hb =>
      cases hev with
      | pairVal ha₀ hb₀ =>
        obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ nofun
        obtain ⟨mb, hb'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hb hb₀ nofun
        exact ⟨ma + mb, .pairVal (mono _ (by omega) nofun ha') (mono _ (by omega) nofun hb')⟩
      | pairAbortLeft ha₀ hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ hne; exact ⟨ma, .pairAbortLeft ha' hab⟩
      | pairAbortRight ha₀ hb₀ hab =>
        obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ nofun
        obtain ⟨mb, hb'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hb hb₀ hne
        exact ⟨ma + mb, .pairAbortRight (mono _ (by omega) nofun ha') (mono _ (by omega) hne hb') hab⟩
    | fst he =>
      cases hev with
      | fstVal ha => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha nofun; exact ⟨ma, .fstVal ha'⟩
      | fstAbort ha hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha hne; exact ⟨ma, .fstAbort ha' hab⟩
    | snd he =>
      cases hev with
      | sndVal ha => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha nofun; exact ⟨ma, .sndVal ha'⟩
      | sndAbort ha hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha hne; exact ⟨ma, .sndAbort ha' hab⟩
    | inl he =>
      cases hev with
      | inlVal ha => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha nofun; exact ⟨ma, .inlVal ha'⟩
      | inlAbort ha hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha hne; exact ⟨ma, .inlAbort ha' hab⟩
    | inr he =>
      cases hev with
      | inrVal ha => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha nofun; exact ⟨ma, .inrVal ha'⟩
      | inrAbort ha hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha hne; exact ⟨ma, .inrAbort ha' hab⟩
    | ite hc ht he =>
      cases hev with
      | iteTrue hc₀ ht₀ =>
        obtain ⟨mc, hc'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hc hc₀ nofun
        obtain ⟨mt, ht'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ht ht₀ hne
        exact ⟨mc + mt, .iteTrue (mono _ (by omega) nofun hc') (mono _ (by omega) hne ht')⟩
      | iteFalse hc₀ he₀ =>
        obtain ⟨mc, hc'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hc hc₀ nofun
        obtain ⟨me, he'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he he₀ hne
        exact ⟨mc + me, .iteFalse (mono _ (by omega) nofun hc') (mono _ (by omega) hne he')⟩
      | iteAbort hc₀ hab => obtain ⟨mc, hc'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hc hc₀ hne; exact ⟨mc, .iteAbort hc' hab⟩
    | letIn x ha hb =>
      cases hev with
      | letVal ha₀ hb₀ =>
        obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ nofun
        obtain ⟨mb, hb'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes, HLLC.Expr.numNodes_subst] at hN ⊢; omega) (hb.subst x _) hb₀ hne
        exact ⟨ma + mb, .letVal (mono _ (by omega) nofun ha') (mono _ (by omega) hne hb')⟩
      | letAbort ha₀ hab => obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ hne; exact ⟨ma, .letAbort ha' hab⟩
    | matchSum x₀ x₁ hs hl hr =>
      cases hev with
      | matchInl hs₀ hl₀ =>
        obtain ⟨ms, hs'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hs hs₀ nofun
        obtain ⟨ml, hl'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes, HLLC.Expr.numNodes_subst] at hN ⊢; omega) (hl.subst x₀ _) hl₀ hne
        exact ⟨ms + ml, .matchInl (mono _ (by omega) nofun hs') (mono _ (by omega) hne hl')⟩
      | matchInr hs₀ hr₀ =>
        obtain ⟨ms, hs'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hs hs₀ nofun
        obtain ⟨mr, hr'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes, HLLC.Expr.numNodes_subst] at hN ⊢; omega) (hr.subst x₁ _) hr₀ hne
        exact ⟨ms + mr, .matchInr (mono _ (by omega) nofun hs') (mono _ (by omega) hne hr')⟩
      | matchAbort hs₀ hab => obtain ⟨ms, hs'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hs hs₀ hne; exact ⟨ms, .matchAbort hs' hab⟩
    | appFn hf ha =>
      cases hev with
      | @appVal _ _ _ b₀ x₀ va _ hf₀ ha₀ hb₀ =>
        cases hf₀ with | val _ _ =>
        have hfn : PureFnSim (.lam x₀ b₀) _ := hf.elim (fun h => h ▸ .refl_lam x₀ b₀) id
        obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ nofun
        obtain ⟨x₁, b₁, rfl⟩ := hfn.2.1
        obtain ⟨mf, hf'⟩ := hfn.2.2.2.1 prog va (m_prev + 1) res hne (.appVal (.val m_prev _) (.val m_prev _) hb₀)
        cases hf' with
        | zero => exact False.elim (hne rfl)
        | @appVal nf _ _ _ _ _ _ hf₁ ha₁ hb₁ =>
          cases hf₁ with | val _ _ =>
          cases ha₁ with | val _ _ =>
          let M := ma + nf + 1
          exact ⟨M, .appVal (.val M _) (mono _ (by omega) nofun ha') (mono _ (by omega) hne hb₁)⟩
        | appAbortFn hf₁ hab => cases hf₁; cases hab
        | appAbortArg _ ha₁ hab => cases ha₁; cases hab
      | appAbortFn hf₀ hab => cases hf₀; cases hab
      | appAbortArg _ ha₀ hab =>
        obtain ⟨ma, ha'⟩ := stepEval_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀ hne
        exact ⟨ma, .appAbortArg (.val ma _) ha' hab⟩

theorem PureStepSim.pureFnSim_lam (x : Var) {b₀ b₁ : HLLC.Expr} (h : PureStepSim b₀ b₁) :
    PureFnSim (.lam x b₀) (.lam x b₁) := by
  have hstep {prog : HLLC.Prog} {arg : HLLC.Val} {x' : Var} {e₀ e₁ : HLLC.Expr} {m : Nat} {res : HLLC.Result}
      (hne : res ≠ .div) (hs : PureStepSim e₀ e₁)
      (hev : HLLC.StepEval prog m (.app (.val (.lam x' e₀)) (.val arg)) res) :
      ∃ m', HLLC.StepEval prog m' (.app (.val (.lam x' e₁)) (.val arg)) res := by
    cases hev with
    | zero => exact False.elim (hne rfl)
    | appVal hf ha hb =>
      cases hf; cases ha
      obtain ⟨mb, hb'⟩ := stepEval_aux _ (Nat.le_refl _) (hs.subst x' arg) hb hne
      exact ⟨mb + 2, .appVal (.val (mb + 1) _) (.val (mb + 1) _) hb'⟩
    | appAbortFn hf hab => cases hf; cases hab
    | appAbortArg _ ha hab => cases ha; cases hab
  exact ⟨⟨x, b₀, rfl⟩, ⟨x, b₁, rfl⟩, h.to_appOnlySim.closureEquiv_lam x,
    fun _ _ _ _ hne hev => hstep hne h hev,
    fun _ _ _ _ hne hev => hstep hne h.symm hev⟩

theorem PureStepSim.mkTupleExpr {es₀ es₁ : List HLLC.Expr}
    (h : List.Forall₂ PureStepSim es₀ es₁) :
    PureStepSim (LeanDev.LLBCSharp.mkTupleExpr es₀) (LeanDev.LLBCSharp.mkTupleExpr es₁) := by
  induction h with
  | nil => exact .refl _
  | cons he hrest ih => cases hrest with | nil => exact he | cons _ _ => exact .pair he ih

theorem PureStepSim.letTuple :
    ∀ (xs : List Var) {t₀ t₁ b₀ b₁ : HLLC.Expr} (tmpBase : Nat),
      PureStepSim t₀ t₁ → PureStepSim b₀ b₁ →
      PureStepSim (LeanDev.LLBCSharp.letTuple xs t₀ b₀ tmpBase) (LeanDev.LLBCSharp.letTuple xs t₁ b₁ tmpBase)
  | [], _, _, _, _, tmpBase, ht, hb => .letIn (tmpVar tmpBase) ht hb
  | [x], _, _, _, _, _, ht, hb => .letIn x ht hb
  | x :: x₁ :: rx, _, _, _, _, tmpBase, ht, hb =>
    .letIn (tmpVar tmpBase) ht
      (.letIn x (.refl _) (PureStepSim.letTuple (x₁ :: rx) (tmpBase + 1) (.refl _) hb))

/-! ## 4. Unified Continuation Simulation (`ValSimSpec`, `ClosedSim`, `SynthCont`) -/

abbrev PureValRel : HLLC.Ty → HLLC.Val → HLLC.Val → Prop :=
  GenValRel (fun _ _ => PureFnSim)

structure ValSimSpec (prog : HLLC.Prog) (V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop) : Prop where
  symm : ∀ {τ v₀ v₁}, V τ v₀ v₁ → V τ v₁ v₀
  to_valEquiv : ∀ {τ v₀ v₁}, V τ v₀ v₁ → HLLCValEquiv v₀ v₁
  eq_of_hasNoFn : ∀ {τ v₀ v₁}, V τ v₀ v₁ → hllcTyHasNoFn τ = Bool.true → v₀ = v₁
  lit_bool : ∀ b, V .bool (.lit (.bool b)) (.lit (.bool b))
  lit_int : ∀ n, V .int (.lit (.int n)) (.lit (.int n))
  lit_unit : V .unit (.lit .unit) (.lit .unit)
  pair_mk : ∀ {τ₀ τ₁ a₀ a₁ b₀ b₁}, V τ₀ a₀ a₁ → V τ₁ b₀ b₁ → V (.pair τ₀ τ₁) (.pair a₀ b₀) (.pair a₁ b₁)
  pair_inv : ∀ {τ₀ τ₁ a₀ b₀ v₁}, V (.pair τ₀ τ₁) (.pair a₀ b₀) v₁ →
    ∃ a₁ b₁, v₁ = .pair a₁ b₁ ∧ V τ₀ a₀ a₁ ∧ V τ₁ b₀ b₁
  inl_mk : ∀ {τ₀ τ₁ a₀ a₁}, V τ₀ a₀ a₁ → V (.sum τ₀ τ₁) (.inl a₀) (.inl a₁)
  inr_mk : ∀ {τ₀ τ₁ b₀ b₁}, V τ₁ b₀ b₁ → V (.sum τ₀ τ₁) (.inr b₀) (.inr b₁)
  inl_inv : ∀ {τ₀ τ₁ a₀ v₁}, V (.sum τ₀ τ₁) (.inl a₀) v₁ → ∃ a₁, v₁ = .inl a₁ ∧ V τ₀ a₀ a₁
  inr_inv : ∀ {τ₀ τ₁ b₀ v₁}, V (.sum τ₀ τ₁) (.inr b₀) v₁ → ∃ b₁, v₁ = .inr b₁ ∧ V τ₁ b₀ b₁
  app_val : ∀ {τ_arg τ_ret f₀ f₁ va m₀ res₀},
    V (.fn τ_arg τ_ret) f₀ f₁ → V τ_arg va va → res₀ ≠ .div →
    HLLC.StepEval prog m₀ (.app (.val f₀) (.val va)) res₀ →
    ∃ m₁ res₁, HLLC.StepEval prog m₁ (.app (.val f₁) (.val va)) res₁ ∧
      match res₀, res₁ with
      | .val o₀, .val o₁ => o₀ = o₁ ∧ V τ_ret o₀ o₁
      | .panic, .panic => True
      | _, _ => False

theorem valSimSpec_pure {prog : HLLC.Prog} : ValSimSpec prog PureValRel where
  symm h := GenValRel.symm (fun hr => hr.symm) h
  to_valEquiv h := GenValRel.to_valEquiv (fun hr => hr.to_valEquiv) h
  eq_of_hasNoFn h hnf := GenValRel.eq_of_hasNoFn h hnf
  lit_bool _ := rfl
  lit_int _ := rfl
  lit_unit := rfl
  pair_mk h₀ h₁ := .inr ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩
  pair_inv h := by
    rcases h with rfl | ⟨_, _, a₁, b₁, h₀, rfl, ha, hb⟩
    · exact ⟨_, _, rfl, GenValRel.refl _ _, GenValRel.refl _ _⟩
    · cases h₀; exact ⟨a₁, b₁, rfl, ha, hb⟩
  inl_mk ha := .inr (.inl ⟨_, _, rfl, rfl, ha⟩)
  inr_mk hb := .inr (.inr ⟨_, _, rfl, rfl, hb⟩)
  inl_inv h := by
    rcases h with rfl | ⟨_, a₁, h₀, rfl, ha⟩ | ⟨_, _, h₀, _⟩
    · exact ⟨_, rfl, GenValRel.refl _ _⟩
    · cases h₀; exact ⟨a₁, rfl, ha⟩
    · cases h₀
  inr_inv h := by
    rcases h with rfl | ⟨_, _, h₀, _⟩ | ⟨_, b₁, h₀, rfl, hb⟩
    · exact ⟨_, rfl, GenValRel.refl _ _⟩
    · cases h₀
    · cases h₀; exact ⟨b₁, rfl, hb⟩
  app_val {_ _ _ _ va _ res₀} hf _ hne hev := by
    rcases hf with rfl | hfn
    · refine ⟨_, res₀, hev, ?_⟩
      cases res₀ with | val o => exact ⟨rfl, GenValRel.refl _ o⟩ | panic => trivial | div => exact hne rfl
    · obtain ⟨m₁, hev₁⟩ := hfn.2.2.2.1 _ va _ res₀ hne hev
      refine ⟨m₁, res₀, hev₁, ?_⟩
      cases res₀ with | val o => exact ⟨rfl, GenValRel.refl _ o⟩ | panic => trivial | div => exact hne rfl

theorem valSimSpec_typed {prog : HLLC.Prog} : ValSimSpec prog ValRel where
  symm h := h.symm
  to_valEquiv h := h.to_valEquiv
  eq_of_hasNoFn h hnf := (h.eq_and_hasType_of_hasNoFn hnf).1
  lit_bool b := ⟨b, rfl, rfl⟩
  lit_int n := ⟨n, rfl, rfl⟩
  lit_unit := ⟨rfl, rfl⟩
  pair_mk h₀ h₁ := ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩
  pair_inv h := by obtain ⟨_, _, a₁, b₁, h₀, rfl, ha, hb⟩ := h; cases h₀; exact ⟨a₁, b₁, rfl, ha, hb⟩
  inl_mk ha := .inl ⟨_, _, rfl, rfl, ha⟩
  inr_mk hb := .inr ⟨_, _, rfl, rfl, hb⟩
  inl_inv h := by rcases h with ⟨_, a₁, h₀, rfl, ha⟩ | ⟨_, _, h₀, _⟩; (cases h₀; exact ⟨a₁, rfl, ha⟩); cases h₀
  inr_inv h := by rcases h with ⟨_, _, h₀, _⟩ | ⟨_, b₁, h₀, rfl, hb⟩; cases h₀; (cases h₀; exact ⟨b₁, rfl, hb⟩)
  app_val hf hva hne hev := by
    rcases hf.2.2.2 _ _ hva with ⟨o₀, o₁, k₀, k₁, hs₀, hs₁, hro⟩ | ⟨k₀, k₁, hp₀, hp₁⟩
    · have heq := stepEval_det_nondiv hev (HLLC.StepEval.prog_weaken_empty (prog := _) hs₀) hne nofun
      subst heq
      have ho : o₀ = o₁ := by
        cases (hf.2.2.1 _ (some o₀)).mp (.val hs₀) with
        | val hs₁' => injection stepEval_det_nondiv hs₁' hs₁ nofun nofun
      exact ⟨k₁, .val o₁, HLLC.StepEval.prog_weaken_empty (prog := _) hs₁, ho, hro⟩
    · have heq := stepEval_det_nondiv hev (HLLC.StepEval.prog_weaken_empty (prog := _) hp₀) hne nofun
      subst heq; exact ⟨k₁, .panic, HLLC.StepEval.prog_weaken_empty (prog := _) hp₁, trivial⟩

inductive ValMask where
  | eq
  | any
  | bound
  | pair (m₀ m₁ : ValMask)
  | sum (m₀ m₁ : ValMask)
  deriving DecidableEq

def ValMask.Holds : ValMask → HLLC.Val → HLLC.Val → Prop
  | .eq, v₀, v₁ => v₀ = v₁
  | .any, _, _ => True
  | .bound, _, _ => False
  | .pair m₀ m₁, .pair a₀ b₀, .pair a₁ b₁ => m₀.Holds a₀ a₁ ∧ m₁.Holds b₀ b₁
  | .pair _ _, _, _ => True
  | .sum m₀ _, .inl a₀, .inl a₁ => m₀.Holds a₀ a₁
  | .sum _ m₁, .inr b₀, .inr b₁ => m₁.Holds b₀ b₁
  | .sum _ _, _, _ => True

theorem ValMask.Holds.symm {m : ValMask} {v₀ v₁ : HLLC.Val} (h : m.Holds v₀ v₁) : m.Holds v₁ v₀ := by
  induction m generalizing v₀ v₁ with
  | eq => exact Eq.symm h
  | any => trivial
  | bound => cases h
  | pair m₀ m₁ ih₀ ih₁ =>
    cases v₀ <;> cases v₁ <;> try trivial
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | sum m₀ m₁ ih₀ ih₁ =>
    cases v₀ <;> cases v₁ <;> try trivial
    · exact ih₀ h
    · exact ih₁ h

theorem ValMask.Holds.of_eq : ∀ (m : ValMask), m ≠ .bound →
    (∀ m₀ m₁, m = .pair m₀ m₁ → False) → (∀ m₀ m₁, m = .sum m₀ m₁ → False) →
    ∀ {v₀ v₁ : HLLC.Val}, v₀ = v₁ → m.Holds v₀ v₁
  | .eq, _, _, _, _, _, rfl => rfl
  | .any, _, _, _, _, _, _ => trivial
  | .bound, h, _, _, _, _, _ => False.elim (h rfl)
  | .pair _ _, _, h, _, _, _, _ => False.elim (h _ _ rfl)
  | .sum _ _, _, _, h, _, _, _ => False.elim (h _ _ rfl)

abbrev MaskTyEnv := List (Var × HLLC.Ty × ValMask)

def MaskTyEnv.lookup? : MaskTyEnv → Var → Option (HLLC.Ty × ValMask)
  | [], _ => none
  | (y, tm) :: rest, x => if y == x then some tm else MaskTyEnv.lookup? rest x

def MaskTyEnv.toTyEnv (Δ : MaskTyEnv) : HLLC.TyEnv :=
  Δ.map fun (x, τ, _) => (x, τ)

@[simp] theorem MaskTyEnv.lookup?_nil (x : Var) : MaskTyEnv.lookup? [] x = none := rfl

@[simp] theorem MaskTyEnv.lookup?_cons_self (x : Var) (tm : HLLC.Ty × ValMask) (Δ : MaskTyEnv) :
    MaskTyEnv.lookup? ((x, tm) :: Δ) x = some tm := by simp [lookup?]

theorem MaskTyEnv.lookup?_cons_ne {x y : Var} {tm : HLLC.Ty × ValMask} {Δ : MaskTyEnv} (hne : y ≠ x) :
    MaskTyEnv.lookup? ((y, tm) :: Δ) x = MaskTyEnv.lookup? Δ x := by simp [lookup?, beq_false_of_ne hne]

theorem MaskTyEnv.toTyEnv_lookup? (Δ : MaskTyEnv) (x : Var) :
    HLLC.TyEnv.lookup? Δ.toTyEnv x = (MaskTyEnv.lookup? Δ x).map Prod.fst := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, τ, m⟩
    simp only [toTyEnv, List.map_cons, HLLC.TyEnv.lookup?, lookup?]
    split
    · rfl
    · exact ih

def GenEnvSim (V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop) (Δ Δ' : MaskTyEnv) (ρ₀ ρ₁ : HLLCEnv) : Prop :=
  ∀ x τ m, MaskTyEnv.lookup? Δ x = some (τ, m) →
    (ρ₀.lookup? x = none ∧ ρ₁.lookup? x = none ∧ MaskTyEnv.lookup? Δ' x = some (τ, m)) ∨
    (∃ w₀ w₁, ρ₀.lookup? x = some w₀ ∧ ρ₁.lookup? x = some w₁ ∧ V τ w₀ w₁ ∧ m.Holds w₀ w₁)

theorem GenEnvSim.erase_cons {V} {Δ Δ' : MaskTyEnv} {ρ₀ ρ₁ : HLLCEnv} (x : Var) (τ₁ : HLLC.Ty) (m₁ : ValMask)
    (h : GenEnvSim V Δ Δ' ρ₀ ρ₁) :
    GenEnvSim V ((x, τ₁, m₁) :: Δ) ((x, τ₁, m₁) :: Δ') (ρ₀.erase x) (ρ₁.erase x) := by
  intro y τ m hlk
  by_cases hyx : x = y
  · subst hyx; simp only [MaskTyEnv.lookup?_cons_self, Option.some.injEq, Prod.mk.injEq] at hlk
    rcases hlk with ⟨rfl, rfl⟩
    exact .inl ⟨by simp, by simp, MaskTyEnv.lookup?_cons_self _ _ _⟩
  · rw [MaskTyEnv.lookup?_cons_ne hyx] at hlk; have hyx' : y ≠ x := Ne.symm hyx
    rcases h y τ m hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨w₀, w₁, hs₀, hs₁, hr, hm⟩
    · exact .inl ⟨by rw [HLLCEnv.lookup?_erase]; simp [hyx', hn₀],
        by rw [HLLCEnv.lookup?_erase]; simp [hyx', hn₁], (MaskTyEnv.lookup?_cons_ne hyx).trans hlk'⟩
    · exact .inr ⟨w₀, w₁, by rw [HLLCEnv.lookup?_erase]; simp [hyx', hs₀],
        by rw [HLLCEnv.lookup?_erase]; simp [hyx', hs₁], hr, hm⟩

theorem GenEnvSim.single {V} {Δ : MaskTyEnv} (x : Var) {τ₁ : HLLC.Ty} {m₁ : ValMask} {w₀ w₁ : HLLC.Val}
    (hr : V τ₁ w₀ w₁) (hm : m₁.Holds w₀ w₁) : GenEnvSim V ((x, τ₁, m₁) :: Δ) Δ [(x, w₀)] [(x, w₁)] := by
  intro y τ m hlk
  by_cases hyx : x = y
  · subst hyx; simp only [MaskTyEnv.lookup?_cons_self, Option.some.injEq, Prod.mk.injEq] at hlk
    rcases hlk with ⟨rfl, rfl⟩
    exact .inr ⟨w₀, w₁, by simp [HLLCEnv.lookup?], by simp [HLLCEnv.lookup?], hr, hm⟩
  · rw [MaskTyEnv.lookup?_cons_ne hyx] at hlk
    exact .inl ⟨by simp [HLLCEnv.lookup?, hyx], by simp [HLLCEnv.lookup?, hyx], hlk⟩

theorem GenEnvSim.to_envSimRel {Δ Δ' : MaskTyEnv} {ρ₀ ρ₁ : HLLCEnv}
    (h : GenEnvSim ValRel Δ Δ' ρ₀ ρ₁) : EnvSimRel Δ.toTyEnv Δ'.toTyEnv ρ₀ ρ₁ := by
  intro x τ hlk
  rw [MaskTyEnv.toTyEnv_lookup?] at hlk
  cases hdm : MaskTyEnv.lookup? Δ x with
  | none => rw [hdm] at hlk; cases hlk
  | some tm =>
    rcases tm with ⟨τ', m⟩; rw [hdm] at hlk; simp only [Option.map_some, Option.some.injEq] at hlk; subst hlk
    rcases h x τ' m hdm with ⟨hn₀, hn₁, hlk'⟩ | ⟨w₀, w₁, hs₀, hs₁, hr, _⟩
    · exact .inl ⟨hn₀, hn₁, by rw [MaskTyEnv.toTyEnv_lookup?, hlk']; rfl⟩
    · exact .inr ⟨w₀, w₁, hs₀, hs₁, hr⟩

inductive OpenAppSim (CF : HLLC.Val → HLLC.Val → Prop) : MaskTyEnv → HLLC.Expr → HLLC.Expr → Prop where
  | val (Δ : MaskTyEnv) (v : HLLC.Val) : OpenAppSim CF Δ (.val v) (.val v)
  | var {Δ x τ m} : (m = .eq ∨ m = .bound) → MaskTyEnv.lookup? Δ x = some (τ, m) → OpenAppSim CF Δ (.var x) (.var x)
  | panic (Δ : MaskTyEnv) : OpenAppSim CF Δ .panic .panic
  | unop {Δ op e₀ e₁} : OpenAppSim CF Δ e₀ e₁ → OpenAppSim CF Δ (.unop op e₀) (.unop op e₁)
  | binop {Δ op a₀ a₁ b₀ b₁} : OpenAppSim CF Δ a₀ a₁ → OpenAppSim CF Δ b₀ b₁ → OpenAppSim CF Δ (.binop op a₀ b₀) (.binop op a₁ b₁)
  | pair {Δ a₀ a₁ b₀ b₁} : OpenAppSim CF Δ a₀ a₁ → OpenAppSim CF Δ b₀ b₁ → OpenAppSim CF Δ (.pair a₀ b₀) (.pair a₁ b₁)
  | fst {Δ e₀ e₁} : OpenAppSim CF Δ e₀ e₁ → OpenAppSim CF Δ (.fst e₀) (.fst e₁)
  | snd {Δ e₀ e₁} : OpenAppSim CF Δ e₀ e₁ → OpenAppSim CF Δ (.snd e₀) (.snd e₁)
  | inl {Δ e₀ e₁} : OpenAppSim CF Δ e₀ e₁ → OpenAppSim CF Δ (.inl e₀) (.inl e₁)
  | inr {Δ e₀ e₁} : OpenAppSim CF Δ e₀ e₁ → OpenAppSim CF Δ (.inr e₀) (.inr e₁)
  | ite {Δ c₀ c₁ t₀ t₁ e₀ e₁} :
      OpenAppSim CF Δ c₀ c₁ → OpenAppSim CF Δ t₀ t₁ → OpenAppSim CF Δ e₀ e₁ → OpenAppSim CF Δ (.ite c₀ t₀ e₀) (.ite c₁ t₁ e₁)
  | letIn (j : Nat) (τ₁ : HLLC.Ty) {Δ a₀ a₁ b₀ b₁} :
      OpenAppSim CF Δ a₀ a₁ → OpenAppSim CF ((tmpVar j, τ₁, .eq) :: Δ) b₀ b₁ →
      OpenAppSim CF Δ (.letIn (tmpVar j) a₀ b₀) (.letIn (tmpVar j) a₁ b₁)
  | matchSum (j₀ j₁ : Nat) (τ₀ τ₁ : HLLC.Ty) {Δ s₀ s₁ l₀ l₁ r₀ r₁} :
      OpenAppSim CF Δ s₀ s₁ → OpenAppSim CF ((tmpVar j₀, τ₀, .eq) :: Δ) l₀ l₁ → OpenAppSim CF ((tmpVar j₁, τ₁, .eq) :: Δ) r₀ r₁ →
      OpenAppSim CF Δ (.matchSum s₀ (tmpVar j₀) l₀ (tmpVar j₁) r₀) (.matchSum s₁ (tmpVar j₀) l₁ (tmpVar j₁) r₁)
  | appVar {Δ z a₀ a₁ τ_arg τ_ret m} :
      (∀ j, z ≠ tmpVar j) → MaskTyEnv.lookup? Δ z = some (.fn τ_arg τ_ret, m) →
      OpenAppSim CF Δ a₀ a₁ → OpenAppSim CF Δ (.app (.var z) a₀) (.app (.var z) a₁)
  | appVal {Δ f₀ f₁ a₀ a₁} :
      (f₀ = f₁ ∨ CF f₀ f₁) → OpenAppSim CF Δ a₀ a₁ → OpenAppSim CF Δ (.app (.val f₀) a₀) (.app (.val f₁) a₁)

theorem OpenAppSim.symm {CF} (hCF : ∀ {f₀ f₁}, CF f₀ f₁ → CF f₁ f₀) {Δ : MaskTyEnv} {e₀ e₁ : HLLC.Expr}
    (h : OpenAppSim CF Δ e₀ e₁) : OpenAppSim CF Δ e₁ e₀ := by
  induction h with
  | val Δ v => exact .val Δ v
  | var hm hlk => exact .var hm hlk
  | panic Δ => exact .panic Δ
  | unop _ ih => exact .unop ih
  | binop _ _ iha ihb => exact .binop iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | letIn j τ₁ _ _ iha ihb => exact .letIn j τ₁ iha ihb
  | matchSum j₀ j₁ τ₀ τ₁ _ _ _ ihs ihl ihr => exact .matchSum j₀ j₁ τ₀ τ₁ ihs ihl ihr
  | appVar hz hlk _ iha => exact .appVar hz hlk iha
  | appVal hf _ iha => exact .appVal (hf.elim (fun e => .inl e.symm) (fun f => .inr (hCF f))) iha

theorem OpenAppSim.substMany {CF V}
    (hVF : ∀ {τ_arg τ_ret f₀ f₁}, V (.fn τ_arg τ_ret) f₀ f₁ → f₀ = f₁ ∨ CF f₀ f₁)
    {Δ Δ' : MaskTyEnv} {e₀ e₁ : HLLC.Expr} {ρ₀ ρ₁ : HLLCEnv}
    (h : OpenAppSim CF Δ e₀ e₁) (hρ : GenEnvSim V Δ Δ' ρ₀ ρ₁) :
    OpenAppSim CF Δ' (e₀.substMany ρ₀) (e₁.substMany ρ₁) := by
  induction h generalizing Δ' ρ₀ ρ₁ with
  | val _ v => simp only [Expr.substMany_val]; exact .val Δ' v
  | var hm hlk =>
    rcases hρ _ _ _ hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨w₀, w₁, hs₀, hs₁, _, hmh⟩
    · rw [Expr.substMany_var_of_lookup?_none hn₀, Expr.substMany_var_of_lookup?_none hn₁]
      exact .var hm hlk'
    · rcases hm with rfl | rfl
      · cases hmh
        rw [Expr.substMany_var_of_lookup?_some hs₀, Expr.substMany_var_of_lookup?_some hs₁]
        exact .val Δ' w₀
      · cases hmh
  | panic _ => simp only [Expr.substMany_panic]; exact .panic Δ'
  | unop _ ih => simp only [Expr.substMany_unop]; exact .unop (ih hρ)
  | binop _ _ iha ihb => simp only [Expr.substMany_binop]; exact .binop (iha hρ) (ihb hρ)
  | pair _ _ iha ihb => simp only [Expr.substMany_pair]; exact .pair (iha hρ) (ihb hρ)
  | fst _ ih => simp only [Expr.substMany_fst]; exact .fst (ih hρ)
  | snd _ ih => simp only [Expr.substMany_snd]; exact .snd (ih hρ)
  | inl _ ih => simp only [Expr.substMany_inl]; exact .inl (ih hρ)
  | inr _ ih => simp only [Expr.substMany_inr]; exact .inr (ih hρ)
  | ite _ _ _ ihc iht ihe => simp only [Expr.substMany_ite]; exact .ite (ihc hρ) (iht hρ) (ihe hρ)
  | letIn j τ₁ _ _ iha ihb =>
    simp only [Expr.substMany_letIn]
    exact .letIn j τ₁ (iha hρ) (ihb (hρ.erase_cons (tmpVar j) τ₁ .eq))
  | matchSum j₀ j₁ τ₀ τ₁ _ _ _ ihs ihl ihr =>
    simp only [Expr.substMany_matchSum]
    exact .matchSum j₀ j₁ τ₀ τ₁ (ihs hρ)
      (ihl (hρ.erase_cons (tmpVar j₀) τ₀ .eq)) (ihr (hρ.erase_cons (tmpVar j₁) τ₁ .eq))
  | appVar hz hlk _ iha =>
    simp only [Expr.substMany_app]
    rcases hρ _ _ _ hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨f₀, f₁, hs₀, hs₁, hr, _⟩
    · rw [Expr.substMany_var_of_lookup?_none hn₀, Expr.substMany_var_of_lookup?_none hn₁]
      exact .appVar hz hlk' (iha hρ)
    · rw [Expr.substMany_var_of_lookup?_some hs₀, Expr.substMany_var_of_lookup?_some hs₁]
      exact .appVal (hVF hr) (iha hρ)
  | appVal hf _ iha =>
    simp only [Expr.substMany_app, Expr.substMany_val]
    exact .appVal hf (iha hρ)

theorem OpenAppSim.to_pureStepSim {Δ : MaskTyEnv} {e₀ e₁ : HLLC.Expr} (h : OpenAppSim PureFnSim Δ e₀ e₁)
    (hΔ : ∀ z, (∀ j, z ≠ tmpVar j) → MaskTyEnv.lookup? Δ z = none) :
    PureStepSim e₀ e₁ := by
  induction h with
  | val _ v => exact .refl (.val v)
  | var _ _ => exact .refl _
  | panic _ => exact .refl .panic
  | unop _ ih => exact .unop (ih hΔ)
  | binop _ _ iha ihb => exact .binop (iha hΔ) (ihb hΔ)
  | pair _ _ iha ihb => exact .pair (iha hΔ) (ihb hΔ)
  | fst _ ih => exact .fst (ih hΔ)
  | snd _ ih => exact .snd (ih hΔ)
  | inl _ ih => exact .inl (ih hΔ)
  | inr _ ih => exact .inr (ih hΔ)
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hΔ) (iht hΔ) (ihe hΔ)
  | letIn j _ _ _ iha ihb =>
    exact .letIn (tmpVar j) (iha hΔ) (ihb fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz j).symm]; exact hΔ z hz)
  | matchSum j₀ j₁ _ _ _ _ _ ihs ihl ihr =>
    exact .matchSum (tmpVar j₀) (tmpVar j₁) (ihs hΔ)
      (ihl fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz j₀).symm]; exact hΔ z hz)
      (ihr fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz j₁).symm]; exact hΔ z hz)
  | appVar hz hlk _ _ => rw [hΔ _ hz] at hlk; cases hlk
  | appVal hf _ iha => exact .appFn hf (iha hΔ)

theorem OpenAppSim.to_appOnlySim {Δ : MaskTyEnv} {e₀ e₁ : HLLC.Expr} (h : OpenAppSim ClosureEquiv Δ e₀ e₁)
    (hΔ : ∀ z, (∀ j, z ≠ tmpVar j) → MaskTyEnv.lookup? Δ z = none) :
    AppOnlySim e₀ e₁ := by
  induction h with
  | val _ v => exact .refl (.val v)
  | var _ _ => exact .refl _
  | panic _ => exact .refl .panic
  | unop _ ih => exact .unop (ih hΔ)
  | binop _ _ iha ihb => exact .binop (iha hΔ) (ihb hΔ)
  | pair _ _ iha ihb => exact .pair (iha hΔ) (ihb hΔ)
  | fst _ ih => exact .fst (ih hΔ)
  | snd _ ih => exact .snd (ih hΔ)
  | inl _ ih => exact .inl (ih hΔ)
  | inr _ ih => exact .inr (ih hΔ)
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hΔ) (iht hΔ) (ihe hΔ)
  | letIn j _ _ _ iha ihb =>
    exact .letIn (tmpVar j) (iha hΔ) (ihb fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz j).symm]; exact hΔ z hz)
  | matchSum j₀ j₁ _ _ _ _ _ ihs ihl ihr =>
    exact .matchSum (tmpVar j₀) (tmpVar j₁) (ihs hΔ)
      (ihl fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz j₀).symm]; exact hΔ z hz)
      (ihr fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz j₁).symm]; exact hΔ z hz)
  | appVar hz hlk _ _ => rw [hΔ _ hz] at hlk; cases hlk
  | appVal hf _ iha => exact .appClosure (hf.elim (fun e => e ▸ ClosureEquiv.refl _) id) (iha hΔ)

structure LamSimSpec (V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop)
    (LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop) : Prop where
  symm : ∀ {Δ b₀ b₁ τ}, LB Δ b₀ b₁ τ → LB Δ b₁ b₀ τ
  substMany : ∀ {Δ Δ' b₀ b₁ τ ρ₀ ρ₁}, LB Δ b₀ b₁ τ → GenEnvSim V Δ Δ' ρ₀ ρ₁ →
    LB Δ' (b₀.substMany ρ₀) (b₁.substMany ρ₁) τ
  eval_lam : ∀ {idx b₀ b₁ τ_arg τ_ret}, LB [(tmpVar idx, τ_arg, .eq)] b₀ b₁ τ_ret →
    V (.fn τ_arg τ_ret) (.lam (tmpVar idx) b₀) (.lam (tmpVar idx) b₁)

theorem lamSimSpec_pure : LamSimSpec PureValRel (fun Δ b₀ b₁ _ => OpenAppSim PureFnSim Δ b₀ b₁) where
  symm h := h.symm (fun hf => hf.symm)
  substMany h hρ := h.substMany (fun hr => hr) hρ
  eval_lam h := .inr ((h.to_pureStepSim fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz _).symm]; rfl).pureFnSim_lam _)

theorem lamSimSpec_typed : LamSimSpec ValRel
    (fun Δ b₀ b₁ τ => OpenAppSim ClosureEquiv Δ b₀ b₁ ∧ PureBodyTypedSim Δ.toTyEnv b₀ b₁ τ) where
  symm h := ⟨h.1.symm (fun hf => hf.symm), h.2.symm⟩
  substMany h hρ := ⟨h.1.substMany (fun hr => .inr hr.2.2.1) hρ, h.2.substMany hρ.to_envSimRel⟩
  eval_lam h := h.2.valRel_lam _ (h.1.to_appOnlySim fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz _).symm]; rfl)

def ValMask.Sub (m m' : ValMask) : Prop :=
  ∀ v₀ v₁, m.Holds v₀ v₁ → m'.Holds v₀ v₁

theorem ValMask.Sub.refl (m : ValMask) : m.Sub m := fun _ _ h => h
theorem ValMask.Sub.trans {m₀ m₁ m₂ : ValMask} (h₀ : m₀.Sub m₁) (h₁ : m₁.Sub m₂) : m₀.Sub m₂ :=
  fun v₀ v₁ h => h₁ v₀ v₁ (h₀ v₀ v₁ h)
theorem ValMask.Sub.any (m : ValMask) : m.Sub .any := fun _ _ _ => trivial
theorem ValMask.Sub.eq_pair : ValMask.Sub .eq (.pair .eq .eq) := by
  intro v₀ v₁ h; subst h; cases v₀ <;> trivial
theorem ValMask.Sub.any_pair : ValMask.Sub .any (.pair .any .any) := by
  intro v₀ v₁ _; cases v₀ <;> cases v₁ <;> trivial
theorem ValMask.Sub.eq_sum : ValMask.Sub .eq (.sum .eq .eq) := by
  intro v₀ v₁ h; subst h; cases v₀ <;> trivial
theorem ValMask.Sub.any_sum : ValMask.Sub .any (.sum .any .any) := by
  intro v₀ v₁ _; cases v₀ <;> cases v₁ <;> trivial
theorem ValMask.Sub.sum_right {m_acc m m' : ValMask} (h : m.Sub m') :
    (ValMask.sum m_acc m).Sub (.sum m_acc m') := by
  intro v₀ v₁ hs
  cases v₀ with
  | inl a₀ => cases v₁ with | inl a₁ => exact hs | lit _ | pair _ _ | inr _ | lam _ _ => trivial
  | inr b₀ => cases v₁ with | inr b₁ => exact h _ _ hs | lit _ | pair _ _ | inl _ | lam _ _ => trivial
  | lit _ | pair _ _ | lam _ _ => trivial

mutual
  inductive ClosedSim (prog : HLLC.Prog) (V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop)
      (LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop) :
      MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → ValMask → Prop where
    | val {Δ v₀ v₁ τ m} : V τ v₀ v₁ → m.Holds v₀ v₁ → ClosedSim prog V LB Δ (.val v₀) (.val v₁) τ m
    | var {Δ x τ m₀ m} : MaskTyEnv.lookup? Δ x = some (τ, m₀) → m₀.Sub m →
        ClosedSim prog V LB Δ (.var x) (.var x) τ m
    | panic {Δ τ m} : ClosedSim prog V LB Δ .panic .panic τ m
    | unop {Δ op e₀ e₁ τ_in τ_out m} :
        ClosedSim prog V LB Δ e₀ e₁ τ_in .any → HLLC.UnOpHasType op τ_in τ_out → ValMask.Sub .eq m →
        ClosedSim prog V LB Δ (.unop op e₀) (.unop op e₁) τ_out m
    | binop {Δ op a₀ a₁ b₀ b₁ τ₀ τ₁ τ_out m} :
        ClosedSim prog V LB Δ a₀ a₁ τ₀ .any → ClosedSim prog V LB Δ b₀ b₁ τ₁ .any →
        HLLC.BinOpHasType op τ₀ τ₁ τ_out → ValMask.Sub .eq m →
        ClosedSim prog V LB Δ (.binop op a₀ b₀) (.binop op a₁ b₁) τ_out m
    | pair {Δ a₀ a₁ b₀ b₁ τ₀ τ₁ m₀ m₁ m} :
        ClosedSim prog V LB Δ a₀ a₁ τ₀ m₀ → ClosedSim prog V LB Δ b₀ b₁ τ₁ m₁ →
        (∀ x₀ x₁ y₀ y₁, m₀.Holds x₀ x₁ → m₁.Holds y₀ y₁ → m.Holds (.pair x₀ y₀) (.pair x₁ y₁)) →
        ClosedSim prog V LB Δ (.pair a₀ b₀) (.pair a₁ b₁) (.pair τ₀ τ₁) m
    | fst {Δ e₀ e₁ τ₀ τ₁ m₀ m} :
        ClosedSim prog V LB Δ e₀ e₁ (.pair τ₀ τ₁) (.pair m₀ .any) → m₀.Sub m →
        ClosedSim prog V LB Δ (.fst e₀) (.fst e₁) τ₀ m
    | snd {Δ e₀ e₁ τ₀ τ₁ m₁ m} :
        ClosedSim prog V LB Δ e₀ e₁ (.pair τ₀ τ₁) (.pair .any m₁) → m₁.Sub m →
        ClosedSim prog V LB Δ (.snd e₀) (.snd e₁) τ₁ m
    | inl {Δ e₀ e₁ τ₀ τ₁ m₀ m} :
        ClosedSim prog V LB Δ e₀ e₁ τ₀ m₀ →
        (∀ x₀ x₁, m₀.Holds x₀ x₁ → m.Holds (.inl x₀) (.inl x₁)) →
        ClosedSim prog V LB Δ (.inl e₀) (.inl e₁) (.sum τ₀ τ₁) m
    | inr {Δ e₀ e₁ τ₀ τ₁ m₁ m} :
        ClosedSim prog V LB Δ e₀ e₁ τ₁ m₁ →
        (∀ y₀ y₁, m₁.Holds y₀ y₁ → m.Holds (.inr y₀) (.inr y₁)) →
        ClosedSim prog V LB Δ (.inr e₀) (.inr e₁) (.sum τ₀ τ₁) m
    | ite {Δ c₀ c₁ t₀ t₁ e₀ e₁ τ m} :
        ClosedSim prog V LB Δ c₀ c₁ .bool .any → ClosedSim prog V LB Δ t₀ t₁ τ m → ClosedSim prog V LB Δ e₀ e₁ τ m →
        ClosedSim prog V LB Δ (.ite c₀ t₀ e₀) (.ite c₁ t₁ e₁) τ m
    | letIn {Δ x a₀ a₁ b₀ b₁ τ₁ τ₂ m₁ m} :
        ClosedSim prog V LB Δ a₀ a₁ τ₁ m₁ → ClosedSim prog V LB ((x, τ₁, m₁) :: Δ) b₀ b₁ τ₂ m →
        ClosedSim prog V LB Δ (.letIn x a₀ b₀) (.letIn x a₁ b₁) τ₂ m
    | matchSum {Δ s₀ s₁ x₀ l₀ l₁ x₁ r₀ r₁ τ₀ τ₁ τ m₀ m₁ m} :
        ClosedSim prog V LB Δ s₀ s₁ (.sum τ₀ τ₁) (.sum m₀ m₁) →
        ClosedSim prog V LB ((x₀, τ₀, m₀) :: Δ) l₀ l₁ τ m →
        ClosedSim prog V LB ((x₁, τ₁, m₁) :: Δ) r₀ r₁ τ m →
        ClosedSim prog V LB Δ (.matchSum s₀ x₀ l₀ x₁ r₀) (.matchSum s₁ x₀ l₁ x₁ r₁) τ m
    | loop {Δ init₀ init₁ x body₀ body₁ τ_acc τ_out m_acc m} :
        ClosedSim prog V LB Δ init₀ init₁ τ_acc m_acc →
        ClosedSim prog V LB ((x, τ_acc, m_acc) :: Δ) body₀ body₁ (.sum τ_acc τ_out) (.sum m_acc m) →
        ClosedSim prog V LB Δ (.loop init₀ x body₀) (.loop init₁ x body₁) τ_out m
    | app {Δ ef₀ ef₁ ea₀ ea₁ τ_arg τ_ret m} :
        ClosedSim prog V LB Δ ef₀ ef₁ (.fn τ_arg τ_ret) .any →
        ClosedSim prog V LB Δ ea₀ ea₁ τ_arg .eq →
        ValMask.Sub .eq m →
        ClosedSim prog V LB Δ (.app ef₀ ea₀) (.app ef₁ ea₁) τ_ret m
    | lam {Δ idx b₀ b₁ τ_arg τ_ret m} :
        LB ((tmpVar idx, τ_arg, .eq) :: Δ) b₀ b₁ τ_ret → ValMask.Sub .any m →
        ClosedSim prog V LB Δ (.lam (tmpVar idx) b₀) (.lam (tmpVar idx) b₁) (.fn τ_arg τ_ret) m
    | call {Δ fn args₀ args₁ paramTys fd m} :
        prog.findFun? fn = some fd → fd.params.map Prod.snd = paramTys →
        (∀ vs k v, List.Forall₂ (fun τ w => V τ w w) paramTys vs →
          HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) → V fd.retTy v v) →
        ClosedSimArgs prog V LB Δ args₀ args₁ paramTys → ValMask.Sub .eq m →
        ClosedSim prog V LB Δ (.call fn args₀) (.call fn args₁) fd.retTy m

  inductive ClosedSimArgs (prog : HLLC.Prog) (V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop)
      (LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop) :
      MaskTyEnv → List HLLC.Expr → List HLLC.Expr → List HLLC.Ty → Prop where
    | nil {Δ} : ClosedSimArgs prog V LB Δ [] [] []
    | cons {Δ e₀ e₁ es₀ es₁ τ τs} :
        ClosedSim prog V LB Δ e₀ e₁ τ .eq → ClosedSimArgs prog V LB Δ es₀ es₁ τs →
        ClosedSimArgs prog V LB Δ (e₀ :: es₀) (e₁ :: es₁) (τ :: τs)
end

mutual
  theorem ClosedSim.symm {prog V LB} (hV : ValSimSpec prog V) (hLB : LamSimSpec V LB)
      {Δ e₀ e₁ τ m} (h : ClosedSim prog V LB Δ e₀ e₁ τ m) : ClosedSim prog V LB Δ e₁ e₀ τ m := by
    cases h with
    | val hr hm => exact .val (hV.symm hr) hm.symm
    | var hlk hs => exact .var hlk hs
    | panic => exact .panic
    | unop he hop hs => exact .unop (he.symm hV hLB) hop hs
    | binop ha hb hop hs => exact .binop (ha.symm hV hLB) (hb.symm hV hLB) hop hs
    | pair ha hb hs => exact .pair (ha.symm hV hLB) (hb.symm hV hLB) hs
    | fst he hs => exact .fst (he.symm hV hLB) hs
    | snd he hs => exact .snd (he.symm hV hLB) hs
    | inl he hs => exact .inl (he.symm hV hLB) hs
    | inr he hs => exact .inr (he.symm hV hLB) hs
    | ite hc ht he => exact .ite (hc.symm hV hLB) (ht.symm hV hLB) (he.symm hV hLB)
    | letIn ha hb => exact .letIn (ha.symm hV hLB) (hb.symm hV hLB)
    | matchSum hs hl hr => exact .matchSum (hs.symm hV hLB) (hl.symm hV hLB) (hr.symm hV hLB)
    | loop hi hb => exact .loop (hi.symm hV hLB) (hb.symm hV hLB)
    | app hf ha hs => exact .app (hf.symm hV hLB) (ha.symm hV hLB) hs
    | lam hb hs => exact .lam (hLB.symm hb) hs
    | call hf hp hret ha hs => exact .call hf hp hret (ha.symm hV hLB) hs

  theorem ClosedSimArgs.symm {prog V LB} (hV : ValSimSpec prog V) (hLB : LamSimSpec V LB)
      {Δ es₀ es₁ τs} (h : ClosedSimArgs prog V LB Δ es₀ es₁ τs) : ClosedSimArgs prog V LB Δ es₁ es₀ τs := by
    cases h with
    | nil => exact .nil
    | cons he hes => exact .cons (he.symm hV hLB) (hes.symm hV hLB)
end

theorem ClosedSim.mono_mask {prog V LB Δ e₀ e₁ τ m m'}
    (h : ClosedSim prog V LB Δ e₀ e₁ τ m) (hsub : m.Sub m') : ClosedSim prog V LB Δ e₀ e₁ τ m' := by
  cases h with
  | val hr hm => exact .val hr (hsub _ _ hm)
  | var hlk hs => exact .var hlk (hs.trans hsub)
  | panic => exact .panic
  | unop he hop hs => exact .unop he hop (hs.trans hsub)
  | binop ha hb hop hs => exact .binop ha hb hop (hs.trans hsub)
  | pair ha hb hs => exact .pair ha hb (fun x₀ x₁ y₀ y₁ h₀ h₁ => hsub _ _ (hs x₀ x₁ y₀ y₁ h₀ h₁))
  | fst he hs => exact .fst he (hs.trans hsub)
  | snd he hs => exact .snd he (hs.trans hsub)
  | inl he hs => exact .inl he (fun x₀ x₁ h₀ => hsub _ _ (hs x₀ x₁ h₀))
  | inr he hs => exact .inr he (fun y₀ y₁ h₁ => hsub _ _ (hs y₀ y₁ h₁))
  | ite hc ht he => exact .ite hc (ht.mono_mask hsub) (he.mono_mask hsub)
  | letIn ha hb => exact .letIn ha (hb.mono_mask hsub)
  | matchSum hs hl hr => exact .matchSum hs (hl.mono_mask hsub) (hr.mono_mask hsub)
  | loop hi hb => exact .loop hi (hb.mono_mask hsub.sum_right)
  | app hf ha hs => exact .app hf ha (hs.trans hsub)
  | lam hb hs => exact .lam hb (hs.trans hsub)
  | call hf hp hret ha hs => exact .call hf hp hret ha (hs.trans hsub)

mutual
  theorem ClosedSim.substMany {prog V LB} (hLB : LamSimSpec V LB)
      {Δ Δ' e₀ e₁ τ m ρ₀ ρ₁} (h : ClosedSim prog V LB Δ e₀ e₁ τ m)
      (hρ : GenEnvSim V Δ Δ' ρ₀ ρ₁) :
      ClosedSim prog V LB Δ' (e₀.substMany ρ₀) (e₁.substMany ρ₁) τ m := by
    cases h with
    | val hr hm => simp only [Expr.substMany_val]; exact .val hr hm
    | var hlk hs =>
      rcases hρ _ _ _ hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨w₀, w₁, hs₀, hs₁, hr, hm⟩
      · rw [Expr.substMany_var_of_lookup?_none hn₀, Expr.substMany_var_of_lookup?_none hn₁]; exact .var hlk' hs
      · rw [Expr.substMany_var_of_lookup?_some hs₀, Expr.substMany_var_of_lookup?_some hs₁]; exact .val hr (hs _ _ hm)
    | panic => simp only [Expr.substMany_panic]; exact .panic
    | unop he hop hs => simp only [Expr.substMany_unop]; exact .unop (he.substMany hLB hρ) hop hs
    | binop ha hb hop hs =>
      simp only [Expr.substMany_binop]; exact .binop (ha.substMany hLB hρ) (hb.substMany hLB hρ) hop hs
    | pair ha hb hs => simp only [Expr.substMany_pair]; exact .pair (ha.substMany hLB hρ) (hb.substMany hLB hρ) hs
    | fst he hs => simp only [Expr.substMany_fst]; exact .fst (he.substMany hLB hρ) hs
    | snd he hs => simp only [Expr.substMany_snd]; exact .snd (he.substMany hLB hρ) hs
    | inl he hs => simp only [Expr.substMany_inl]; exact .inl (he.substMany hLB hρ) hs
    | inr he hs => simp only [Expr.substMany_inr]; exact .inr (he.substMany hLB hρ) hs
    | ite hc ht he =>
      simp only [Expr.substMany_ite]; exact .ite (hc.substMany hLB hρ) (ht.substMany hLB hρ) (he.substMany hLB hρ)
    | letIn ha hb =>
      simp only [Expr.substMany_letIn]; exact .letIn (ha.substMany hLB hρ) (hb.substMany hLB (hρ.erase_cons _ _ _))
    | matchSum hs hl hr =>
      simp only [Expr.substMany_matchSum]; exact .matchSum (hs.substMany hLB hρ)
        (hl.substMany hLB (hρ.erase_cons _ _ _)) (hr.substMany hLB (hρ.erase_cons _ _ _))
    | loop hi hb =>
      simp only [Expr.substMany_loop]; exact .loop (hi.substMany hLB hρ) (hb.substMany hLB (hρ.erase_cons _ _ _))
    | app hf ha hs => simp only [Expr.substMany_app]; exact .app (hf.substMany hLB hρ) (ha.substMany hLB hρ) hs
    | lam hb hs => simp only [Expr.substMany_lam]; exact .lam (hLB.substMany hb (hρ.erase_cons _ _ _)) hs
    | call hf hp hret ha hs =>
      simp only [Expr.substMany_call]; exact .call hf hp hret (ha.substMany hLB hρ) hs

  theorem ClosedSimArgs.substMany {prog V LB} (hLB : LamSimSpec V LB)
      {Δ Δ' es₀ es₁ τs ρ₀ ρ₁} (h : ClosedSimArgs prog V LB Δ es₀ es₁ τs) (hρ : GenEnvSim V Δ Δ' ρ₀ ρ₁) :
      ClosedSimArgs prog V LB Δ' (es₀.map fun e => e.substMany ρ₀) (es₁.map fun e => e.substMany ρ₁) τs := by
    cases h with | nil => exact .nil | cons he hes => exact .cons (he.substMany hLB hρ) (hes.substMany hLB hρ)
end

theorem ClosedSim.subst {prog V LB} (hLB : LamSimSpec V LB)
    {Δ x τ₁ m₁ e₀ e₁ τ m w₀ w₁} (h : ClosedSim prog V LB ((x, τ₁, m₁) :: Δ) e₀ e₁ τ m)
    (hr : V τ₁ w₀ w₁) (hm : m₁.Holds w₀ w₁) :
    ClosedSim prog V LB Δ (e₀.subst x w₀) (e₁.subst x w₁) τ m :=
  h.substMany hLB (GenEnvSim.single x hr hm)

def ClosedSimRes (V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop) (τ : HLLC.Ty) (m : ValMask) :
    HLLC.Result → HLLC.Result → Prop
  | .val v₀, .val v₁ => V τ v₀ v₁ ∧ m.Holds v₀ v₁
  | .panic, .panic => True
  | _, _ => False

private theorem ClosedSimRes.val_inv {V τ m v₀ res₁} (hr : ClosedSimRes V τ m (.val v₀) res₁) :
    ∃ v₁, res₁ = .val v₁ ∧ V τ v₀ v₁ ∧ m.Holds v₀ v₁ := by
  cases res₁ with | val v₁ => exact ⟨v₁, rfl, hr⟩ | panic => cases hr | div => cases hr

private theorem ClosedSimRes.eq_panic_of_abort {V τ m res₀ res₁}
    (hr : ClosedSimRes V τ m res₀ res₁) (hab : res₀.isAbort) (hne : res₀ ≠ .div) :
    res₀ = .panic ∧ res₁ = .panic := by
  cases res₀ with
  | val _ => cases hab
  | div => exact False.elim (hne rfl)
  | panic => cases res₁ with | panic => exact ⟨rfl, rfl⟩ | val _ => cases hr | div => cases hr

private theorem ClosedSimRes.ne_div_right {V τ m res₀ res₁} (hr : ClosedSimRes V τ m res₀ res₁) :
    res₁ ≠ .div := by rintro rfl; cases res₀ <;> cases hr

private theorem ValSimSpec.evalUnOp {prog V} (hV : ValSimSpec prog V) {op τ_in τ_out v₀ v₁ v'}
    (hut : HLLC.UnOpHasType op τ_in τ_out) (hv : V τ_in v₀ v₁) (hop : HLLC.evalUnOp op v₀ = some v') :
    HLLC.evalUnOp op v₁ = some v' ∧ V τ_out v' v' := by
  cases hut <;> obtain rfl := hV.eq_of_hasNoFn hv rfl
  · exact match v₀, hop with | .lit (.int k), rfl => ⟨rfl, hV.lit_int _⟩
  · exact match v₀, hop with | .lit (.bool b), rfl => ⟨rfl, hV.lit_bool _⟩

private theorem ValSimSpec.evalBinOp {prog V} (hV : ValSimSpec prog V) {op τ₀ τ₁ τ_out a₀ a₁ b₀ b₁ v'}
    (hbt : HLLC.BinOpHasType op τ₀ τ₁ τ_out) (ha : V τ₀ a₀ a₁) (hb : V τ₁ b₀ b₁)
    (hop : HLLC.evalBinOp op a₀ b₀ = some v') :
    HLLC.evalBinOp op a₁ b₁ = some v' ∧ V τ_out v' v' := by
  cases hbt <;> obtain rfl := hV.eq_of_hasNoFn ha rfl <;> obtain rfl := hV.eq_of_hasNoFn hb rfl
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, hV.lit_int _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, hV.lit_int _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, hV.lit_int _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, hV.lit_bool _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, hV.lit_bool _⟩

private theorem ClosedSimArgs.stepEval_val_eq {prog V LB} {n args₀ args₁ τs vs₀}
    (ha : ClosedSimArgs prog V LB [] args₀ args₁ τs)
    (hargs : HLLC.StepEvalArgs prog (n + 1) args₀ (.inr vs₀))
    (ih : ∀ e₀ ∈ args₀, ∀ e₁ τ res₀, ClosedSim prog V LB [] e₀ e₁ τ .eq →
      HLLC.StepEval prog (n + 1) e₀ res₀ → res₀ ≠ .div →
      ∃ m₁ res₁, HLLC.StepEval prog (m₁ + 1) e₁ res₁ ∧ ClosedSimRes V τ .eq res₀ res₁) :
    List.Forall₂ (fun τ w => V τ w w) τs vs₀ ∧ ∃ m₁, HLLC.StepEvalArgs prog (m₁ + 1) args₁ (.inr vs₀) := by
  induction args₀ generalizing args₁ τs vs₀ with
  | nil => cases ha; cases hargs with | nil _ => exact ⟨.nil, 0, .nil 0⟩
  | cons e₀ es₀ ihes =>
    cases ha with | cons he hes => cases hargs with | consVal he₀ hes₀ =>
      obtain ⟨m₁, res₁, he₁, hr₁⟩ := ih _ List.mem_cons_self _ _ _ he he₀ nofun
      obtain ⟨v₁, rfl, hv₁, hmeq⟩ := hr₁.val_inv
      cases hmeq
      obtain ⟨hvs, m₂, hes₁⟩ := ihes hes hes₀ (fun e hm => ih e (List.mem_cons_of_mem _ hm))
      exact ⟨.cons hv₁ hvs, m₁ + m₂ + 1, .consVal (HLLC.StepEval.mono_fuel (by omega) he₁ nofun)
        (HLLC.StepEvalArgs.mono_fuel (by omega) hes₁ nofun)⟩

private theorem ClosedSimArgs.stepEval_abort {prog V LB} {n args₀ args₁ τs res₀}
    (ha : ClosedSimArgs prog V LB [] args₀ args₁ τs)
    (hargs : HLLC.StepEvalArgs prog (n + 1) args₀ (.inl res₀)) (hne : res₀ ≠ .div)
    (ih : ∀ e₀ ∈ args₀, ∀ e₁ τ r₀, ClosedSim prog V LB [] e₀ e₁ τ .eq →
      HLLC.StepEval prog (n + 1) e₀ r₀ → r₀ ≠ .div →
      ∃ m₁ r₁, HLLC.StepEval prog (m₁ + 1) e₁ r₁ ∧ ClosedSimRes V τ .eq r₀ r₁) :
    res₀ = .panic ∧ ∃ m₁, HLLC.StepEvalArgs prog (m₁ + 1) args₁ (.inl .panic) := by
  induction args₀ generalizing args₁ τs with
  | nil => cases hargs
  | cons e₀ es₀ ihes =>
    cases ha with | cons he hes =>
      cases hargs with
      | consAbortHead he₀ hab =>
        obtain ⟨m₁, res₁, he₁, hr₁⟩ := ih _ List.mem_cons_self _ _ _ he he₀ hne
        obtain ⟨rfl, rfl⟩ := hr₁.eq_panic_of_abort hab hne; exact ⟨rfl, m₁, .consAbortHead he₁ trivial⟩
      | consAbortTail he₀ hes₀ =>
        obtain ⟨m₁, res₁, he₁, hr₁⟩ := ih _ List.mem_cons_self _ _ _ he he₀ nofun
        obtain ⟨_, rfl, _, _⟩ := hr₁.val_inv
        obtain ⟨rfl, m₂, hes₁⟩ := ihes hes hes₀ (fun e hm => ih e (List.mem_cons_of_mem _ hm))
        exact ⟨rfl, m₁ + m₂ + 1, .consAbortTail (HLLC.StepEval.mono_fuel (by omega) he₁ nofun)
          (HLLC.StepEvalArgs.mono_fuel (by omega) hes₁ nofun)⟩

private theorem ClosedSimRes.to_resultEquiv {prog V τ m res₀ res₁} (hV : ValSimSpec prog V)
    (hr : ClosedSimRes V τ m res₀ res₁) : HLLCResultEquiv res₀ res₁ := by
  cases res₀ with
  | val v₀ => obtain ⟨v₁, rfl, hv, _⟩ := hr.val_inv; exact .val (hV.to_valEquiv hv)
  | panic => cases res₁ with | panic => exact .panic | val _ => cases hr | div => cases hr
  | div => cases hr

theorem ClosedSim.stepEval {prog V LB} (hV : ValSimSpec prog V) (hLB : LamSimSpec V LB)
    (n : Nat) (e₀ : HLLC.Expr) {e₁ : HLLC.Expr} {τ : HLLC.Ty} {m : ValMask} {res₀ : HLLC.Result}
    (h : ClosedSim prog V LB [] e₀ e₁ τ m)
    (hev : HLLC.StepEval prog n e₀ res₀) (hne : res₀ ≠ .div) :
    ∃ m₁ res₁, HLLC.StepEval prog (m₁ + 1) e₁ res₁ ∧ ClosedSimRes V τ m res₀ res₁ := by
  have mono {j : Nat} (K : Nat) {e : HLLC.Expr} {r : HLLC.Result} (hle : j ≤ K) (hr : r ≠ .div)
      (hs : HLLC.StepEval prog j e r) : HLLC.StepEval prog K e r := HLLC.StepEval.mono_fuel hle hs hr
  match n, e₀ with
  | 0, _ => cases hev; exact False.elim (hne rfl)
  | k + 1, .val _ => cases h with | val hv hm => cases hev with | val _ _ => exact ⟨0, .val _, .val 0 _, hv, hm⟩
  | k + 1, .var _ => cases h with | var hlk _ => cases hlk
  | k + 1, .panic => cases h with | panic => cases hev with | panic _ => exact ⟨0, .panic, .panic 0, trivial⟩
  | k + 1, .unop _ _ => cases h with | unop he hut hs =>
      cases hev with
      | unopVal ha₀ hop =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ nofun
        obtain ⟨va₁, rfl, hva, _⟩ := hra.val_inv; obtain ⟨hop₁, hvo⟩ := hV.evalUnOp hut hva hop
        exact ⟨ma, .val _, .unopVal ha₁ hop₁, hvo, hs _ _ rfl⟩
      | unopAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .unopAbort ha₁ trivial, trivial⟩
  | k + 1, .binop _ _ _ => cases h with | binop ha hb hbt hs =>
      cases hev with
      | binopVal ha₀ hb₀ hop =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, hva, _⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ hb hb₀ nofun; obtain ⟨_, rfl, hvb, _⟩ := hrb.val_inv
        obtain ⟨hop₁, hvo⟩ := hV.evalBinOp hbt hva hvb hop
        exact ⟨ma + mb + 1, .val _, .binopVal (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁) hop₁, hvo, hs _ _ rfl⟩
      | binopAbortLeft ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .binopAbortLeft ha₁ trivial, trivial⟩
      | binopAbortRight ha₀ hb₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, _, _⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ hb hb₀ hne
        obtain ⟨rfl, rfl⟩ := hrb.eq_panic_of_abort hab hne
        exact ⟨ma + mb + 1, .panic, .binopAbortRight (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁) trivial, trivial⟩
  | k + 1, .pair _ _ => cases h with | pair ha hb hs =>
      cases hev with
      | pairVal ha₀ hb₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ hb hb₀ nofun; obtain ⟨_, rfl, hvb, hmb⟩ := hrb.val_inv
        exact ⟨ma + mb + 1, .val _, .pairVal (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁),
          hV.pair_mk hva hvb, hs _ _ _ _ hma hmb⟩
      | pairAbortLeft ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .pairAbortLeft ha₁ trivial, trivial⟩
      | pairAbortRight ha₀ hb₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, _, _⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ hb hb₀ hne
        obtain ⟨rfl, rfl⟩ := hrb.eq_panic_of_abort hab hne
        exact ⟨ma + mb + 1, .panic, .pairAbortRight (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁) trivial, trivial⟩
  | k + 1, .fst _ => cases h with | fst he hs =>
      cases hev with
      | fstVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨_, _, rfl, h₀, _⟩ := hV.pair_inv hva; exact ⟨ma, .val _, .fstVal ha₁, h₀, hs _ _ hma.1⟩
      | fstAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .fstAbort ha₁ trivial, trivial⟩
  | k + 1, .snd _ => cases h with | snd he hs =>
      cases hev with
      | sndVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨_, _, rfl, _, h₁⟩ := hV.pair_inv hva; exact ⟨ma, .val _, .sndVal ha₁, h₁, hs _ _ hma.2⟩
      | sndAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .sndAbort ha₁ trivial, trivial⟩
  | k + 1, .inl _ => cases h with | inl he hs =>
      cases hev with
      | inlVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        exact ⟨ma, .val _, .inlVal ha₁, hV.inl_mk hva, hs _ _ hma⟩
      | inlAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .inlAbort ha₁ trivial, trivial⟩
  | k + 1, .inr _ => cases h with | inr he hs =>
      cases hev with
      | inrVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        exact ⟨ma, .val _, .inrVal ha₁, hV.inr_mk hva, hs _ _ hma⟩
      | inrAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .inrAbort ha₁ trivial, trivial⟩
  | k + 1, .ite _ _ _ => cases h with | ite hc ht he =>
      cases hev with
      | iteTrue hc₀ ht₀ =>
        obtain ⟨mc, _, hc₁, hrc⟩ := stepEval hV hLB (k + 1) _ hc hc₀ nofun; obtain ⟨_, rfl, hvc, _⟩ := hrc.val_inv
        obtain rfl := hV.eq_of_hasNoFn hvc rfl
        obtain ⟨mt, res₁, ht₁, hrt⟩ := stepEval hV hLB (k + 1) _ ht ht₀ hne
        exact ⟨mc + mt + 1, res₁, .iteTrue (mono _ (by omega) nofun hc₁) (mono _ (by omega) hrt.ne_div_right ht₁), hrt⟩
      | iteFalse hc₀ he₀ =>
        obtain ⟨mc, _, hc₁, hrc⟩ := stepEval hV hLB (k + 1) _ hc hc₀ nofun; obtain ⟨_, rfl, hvc, _⟩ := hrc.val_inv
        obtain rfl := hV.eq_of_hasNoFn hvc rfl
        obtain ⟨me, res₁, he₁, hre⟩ := stepEval hV hLB (k + 1) _ he he₀ hne
        exact ⟨mc + me + 1, res₁, .iteFalse (mono _ (by omega) nofun hc₁) (mono _ (by omega) hre.ne_div_right he₁), hre⟩
      | iteAbort hc₀ hab =>
        obtain ⟨mc, _, hc₁, hrc⟩ := stepEval hV hLB (k + 1) _ hc hc₀ hne
        obtain ⟨rfl, rfl⟩ := hrc.eq_panic_of_abort hab hne; exact ⟨mc, .panic, .iteAbort hc₁ trivial, trivial⟩
  | k + 1, .letIn _ _ _ => cases h with | letIn ha hb =>
      cases hev with
      | letVal ha₀ hb₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨mb, res₁, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ (hb.subst hLB hva hma) hb₀ hne
        exact ⟨ma + mb + 1, res₁, .letVal (mono _ (by omega) nofun ha₁) (mono _ (by omega) hrb.ne_div_right hb₁), hrb⟩
      | letAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hV hLB (k + 1) _ ha ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .letAbort ha₁ trivial, trivial⟩
  | k + 1, .matchSum _ _ _ _ _ => cases h with | matchSum hs hl hr =>
      cases hev with
      | matchInl hs₀ hl₀ =>
        obtain ⟨ms, _, hs₁, hrs⟩ := stepEval hV hLB (k + 1) _ hs hs₀ nofun; obtain ⟨_, rfl, hvs, hms⟩ := hrs.val_inv
        obtain ⟨_, rfl, hva⟩ := hV.inl_inv hvs
        obtain ⟨ml, res₁, hl₁, hrl⟩ := stepEval hV hLB (k + 1) _ (hl.subst hLB hva hms) hl₀ hne
        exact ⟨ms + ml + 1, res₁, .matchInl (mono _ (by omega) nofun hs₁) (mono _ (by omega) hrl.ne_div_right hl₁), hrl⟩
      | matchInr hs₀ hr₀ =>
        obtain ⟨ms, _, hs₁, hrs⟩ := stepEval hV hLB (k + 1) _ hs hs₀ nofun; obtain ⟨_, rfl, hvs, hms⟩ := hrs.val_inv
        obtain ⟨_, rfl, hvb⟩ := hV.inr_inv hvs
        obtain ⟨mr, res₁, hr₁, hrr⟩ := stepEval hV hLB (k + 1) _ (hr.subst hLB hvb hms) hr₀ hne
        exact ⟨ms + mr + 1, res₁, .matchInr (mono _ (by omega) nofun hs₁) (mono _ (by omega) hrr.ne_div_right hr₁), hrr⟩
      | matchAbort hs₀ hab =>
        obtain ⟨ms, _, hs₁, hrs⟩ := stepEval hV hLB (k + 1) _ hs hs₀ hne
        obtain ⟨rfl, rfl⟩ := hrs.eq_panic_of_abort hab hne; exact ⟨ms, .panic, .matchAbort hs₁ trivial, trivial⟩
  | k + 1, .loop _ _ _ => cases h with | loop hi hb =>
      cases hev with
      | loopBreak hi₀ hb₀ =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hV hLB (k + 1) _ hi hi₀ nofun; obtain ⟨_, rfl, hvi, hmi⟩ := hri.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ (hb.subst hLB hvi hmi) hb₀ nofun; obtain ⟨_, rfl, hvb, hmb⟩ := hrb.val_inv
        obtain ⟨_, rfl, hvo⟩ := hV.inr_inv hvb
        exact ⟨mi + mb + 1, .val _, .loopBreak (mono _ (by omega) nofun hi₁) (mono _ (by omega) nofun hb₁), hvo, hmb⟩
      | loopContinue hi₀ hb₀ hrest =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hV hLB (k + 1) _ hi hi₀ nofun; obtain ⟨_, rfl, hvi, hmi⟩ := hri.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ (hb.subst hLB hvi hmi) hb₀ nofun; obtain ⟨_, rfl, hvb, hmb⟩ := hrb.val_inv
        obtain ⟨_, rfl, hvn⟩ := hV.inl_inv hvb
        obtain ⟨mr, res₁, hr₁, hrr⟩ := stepEval hV hLB k _ (.loop (.val hvn hmb) hb) hrest hne
        let M := mi + mb + mr + 2
        exact ⟨M, res₁, .loopContinue (mono _ (by omega) nofun hi₁) (mono _ (by omega) nofun hb₁)
          (mono _ (by omega) hrr.ne_div_right hr₁), hrr⟩
      | loopInitAbort hi₀ hab =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hV hLB (k + 1) _ hi hi₀ hne
        obtain ⟨rfl, rfl⟩ := hri.eq_panic_of_abort hab hne; exact ⟨mi, .panic, .loopInitAbort hi₁ trivial, trivial⟩
      | loopBodyAbort hi₀ hb₀ hab =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hV hLB (k + 1) _ hi hi₀ nofun; obtain ⟨_, rfl, hvi, hmi⟩ := hri.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hV hLB (k + 1) _ (hb.subst hLB hvi hmi) hb₀ hne
        obtain ⟨rfl, rfl⟩ := hrb.eq_panic_of_abort hab hne
        exact ⟨mi + mb + 1, .panic, .loopBodyAbort (mono _ (by omega) nofun hi₁) (mono _ (by omega) nofun hb₁) trivial, trivial⟩
  | k + 1, .app _ _ => cases h with | app hf ha hs =>
      cases hev with
      | appVal hef₀ hea₀ hb₀ =>
        obtain ⟨mf, _, hef₁, hrf⟩ := stepEval hV hLB (k + 1) _ hf hef₀ nofun; obtain ⟨_, rfl, hvf, _⟩ := hrf.val_inv
        obtain ⟨ma, _, hea₁, hra⟩ := stepEval hV hLB (k + 1) _ ha hea₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        cases hma
        obtain ⟨mb, res₁, happ₁, hres⟩ := hV.app_val hvf hva hne (.appVal (.val k _) (.val k _) hb₀)
        have hres_sim : ClosedSimRes V τ m res₀ res₁ := by
          cases res₀ <;> cases res₁ <;> try exact hres
          exact ⟨hres.2, hs _ _ hres.1⟩
        cases happ₁ with
        | zero => exact False.elim (hres_sim.ne_div_right rfl)
        | @appVal nb _ _ _ _ _ _ hf₁ ha₁ hb₁ =>
          cases hf₁ with | val _ _ =>
          cases ha₁ with | val _ _ =>
          let M := mf + ma + nb + 2
          exact ⟨M, res₁, .appVal (mono _ (by omega) nofun hef₁) (mono _ (by omega) nofun hea₁)
            (mono _ (by omega) hres_sim.ne_div_right hb₁), hres_sim⟩
        | appAbortFn hf₁ hab => cases hf₁; cases hab
        | appAbortArg _ ha₁ hab => cases ha₁; cases hab
      | appAbortFn hef₀ hab =>
        obtain ⟨mf, _, hef₁, hrf⟩ := stepEval hV hLB (k + 1) _ hf hef₀ hne
        obtain ⟨rfl, rfl⟩ := hrf.eq_panic_of_abort hab hne; exact ⟨mf, .panic, .appAbortFn hef₁ trivial, trivial⟩
      | appAbortArg hef₀ hea₀ hab =>
        obtain ⟨mf, _, hef₁, hrf⟩ := stepEval hV hLB (k + 1) _ hf hef₀ nofun; obtain ⟨_, rfl, _, _⟩ := hrf.val_inv
        obtain ⟨ma, _, hea₁, hra⟩ := stepEval hV hLB (k + 1) _ ha hea₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne
        exact ⟨mf + ma + 1, .panic, .appAbortArg (mono _ (by omega) nofun hef₁) (mono _ (by omega) nofun hea₁) trivial, trivial⟩
  | k + 1, .lam _ _ => cases h with | lam hb hs =>
      cases hev with | lam _ _ _ => exact ⟨0, .val _, .lam 0 _ _, hLB.eval_lam hb, hs _ _ trivial⟩
  | k + 1, .call _ args₀ => cases h with | call hfind _ hret ha hs =>
      cases hev with
      | callVal hargs₀ hfind' hlen hbody₀ =>
        rw [hfind] at hfind'; injection hfind' with hfd; subst hfd
        obtain ⟨hvs, ma, hargs₁⟩ := ha.stepEval_val_eq hargs₀
          (fun e' hm _ _ _ h' hev' hne' => stepEval hV hLB (k + 1) e' h' hev' hne')
        refine ⟨ma + k + 1, res₀, .callVal (HLLC.StepEvalArgs.mono_fuel (by omega) hargs₁ nofun) hfind hlen
          (mono _ (by omega) hne hbody₀), ?_⟩
        cases res₀ with | val v => exact ⟨hret _ k v hvs hbody₀, hs _ _ rfl⟩ | panic => trivial | div => exact False.elim (hne rfl)
      | callAbortArgs hargs₀ =>
        obtain ⟨rfl, ma, hargs₁⟩ := ha.stepEval_abort hargs₀ hne
          (fun e' hm _ _ _ h' hev' hne' => stepEval hV hLB (k + 1) e' h' hev' hne')
        exact ⟨ma, .panic, .callAbortArgs hargs₁, trivial⟩
termination_by (n, e₀.numNodes)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [HLLC.Expr.numNodes, HLLC.Expr.numNodes_subst];
       try have := HLLC.Expr.numNodesList_mem hm
       omega)

theorem ClosedSim.evalEquiv {prog V LB e₀ e₁ τ m} (hV : ValSimSpec prog V) (hLB : LamSimSpec V LB)
    (h : ClosedSim prog V LB [] e₀ e₁ τ m) : EvalEquiv prog e₀ e₁ := by
  refine ⟨fun n₀ res₀ hne hev => ?_, fun n₁ res₁ hne hev => ?_⟩
  · obtain ⟨m₁, res₁, hev₁, hr⟩ := h.stepEval hV hLB n₀ e₀ hev hne
    exact ⟨m₁ + 1, res₁, hev₁, hr.to_resultEquiv hV⟩
  · obtain ⟨m₀, res₀, hev₀, hr⟩ := (h.symm hV hLB).stepEval hV hLB n₁ e₁ hev hne
    exact ⟨m₀ + 1, res₀, hev₀, (hr.to_resultEquiv hV).symm⟩

/-! ## 5. Type-Free Synthesized Continuation Grammar (`SynthExpr`, `SynthCont`) -/

def defaultVarMask (x : Var) : ValMask :=
  if List.isPrefixOf ['_', 'b', 'a', 'c', 'k', '_'] x.toList ||
     List.isPrefixOf ['_', 't', 'm', 'p', '_'] x.toList then .any else .eq

@[simp] theorem defaultVarMask_progVar (x : Var) : defaultVarMask (progVar x) = .eq := by
  simp [defaultVarMask, progVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_anonVar (u : Unnamed) : defaultVarMask (anonVar u) = .eq := by
  simp [defaultVarMask, anonVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_identToHLLC (id : Ident) : defaultVarMask (identToHLLC id) = .eq := by
  cases id <;> simp [identToHLLC]
@[simp] theorem defaultVarMask_symVar (σ : SymId) : defaultVarMask (symVar σ) = .eq := by
  simp [defaultVarMask, symVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_backVar (a : AbsId) : defaultVarMask (backVar a) = .any := by
  simp [defaultVarMask, backVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_tmpVar (j : Nat) : defaultVarMask (tmpVar j) = .any := by
  simp [defaultVarMask, tmpVar, String.toList_append, List.isPrefixOf]

def lookupMask : List (Var × ValMask) → Var → ValMask
  | [], x => defaultVarMask x
  | (y, m) :: rest, x => if y == x then m else lookupMask rest x

@[simp] theorem lookupMask_nil (x : Var) : lookupMask [] x = defaultVarMask x := rfl
@[simp] theorem lookupMask_cons_self (x : Var) (m : ValMask) (M : List (Var × ValMask)) :
    lookupMask ((x, m) :: M) x = m := by simp [lookupMask]
theorem lookupMask_cons_ne {x y : Var} (hne : y ≠ x) (m : ValMask) (M : List (Var × ValMask)) :
    lookupMask ((y, m) :: M) x = lookupMask M x := by simp [lookupMask, beq_false_of_ne hne]

def MaskEnvCompat (Δ : MaskTyEnv) (M : List (Var × ValMask)) : Prop :=
  ∀ x τ, HLLC.TyEnv.lookup? Δ.toTyEnv x = some τ → MaskTyEnv.lookup? Δ x = some (τ, lookupMask M x)

theorem MaskEnvCompat.cons {Δ : MaskTyEnv} {M : List (Var × ValMask)} (h : MaskEnvCompat Δ M)
    (y : Var) (τ₁ : HLLC.Ty) (m₁ : ValMask) :
    MaskEnvCompat ((y, τ₁, m₁) :: Δ) ((y, m₁) :: M) := by
  intro x τ hlk
  change HLLC.TyEnv.lookup? ((y, τ₁) :: Δ.toTyEnv) x = some τ at hlk
  by_cases hyx : y = x
  · subst hyx; rw [HLLC.TyEnv.lookup?_cons_self] at hlk; injection hlk with hτ
    subst hτ; simp [MaskTyEnv.lookup?]
  · rw [HLLC.TyEnv.lookup?_cons_ne hyx] at hlk
    rw [MaskTyEnv.lookup?_cons_ne hyx, lookupMask_cons_ne hyx]
    exact h x τ hlk

def canonicalMaskEnv (Ω : State) : MaskTyEnv :=
  (canonicalTyEnv Ω).map fun (x, τ) => (x, τ, defaultVarMask x)

@[simp] theorem canonicalMaskEnv_toTyEnv (Ω : State) :
    (canonicalMaskEnv Ω).toTyEnv = canonicalTyEnv Ω := by
  unfold canonicalMaskEnv MaskTyEnv.toTyEnv
  induction canonicalTyEnv Ω with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨x, τ⟩; exact congrArg ((x, τ) :: ·) ih

theorem canonicalMaskEnv_compat (Ω : State) : MaskEnvCompat (canonicalMaskEnv Ω) [] := by
  intro x τ hlk; rw [canonicalMaskEnv_toTyEnv] at hlk
  unfold canonicalMaskEnv
  generalize canonicalTyEnv Ω = Γ at hlk
  induction Γ with
  | nil => cases hlk
  | cons hd tl ih =>
    rcases hd with ⟨y, τ_y⟩
    dsimp only [HLLC.TyEnv.lookup?, List.map_cons, MaskTyEnv.lookup?] at hlk ⊢
    split at hlk
    · rename_i heq; injection hlk with hτ; subst hτ; cases eq_of_beq heq; simp
    · rename_i hne; simp only [List.map_cons, MaskTyEnv.lookup?, hne]; exact ih hlk

inductive SynthLamBody : List (Var × ValMask) → HLLC.Expr → Prop where
  | val {M w} : ValSynthLams w = Bool.true → SynthLamBody M (.val w)
  | var {M x} : lookupMask M x = .eq → SynthLamBody M (.var x)
  | panic {M} : SynthLamBody M .panic
  | unop {M op e} : SynthLamBody M e → SynthLamBody M (.unop op e)
  | binop {M op a b} : SynthLamBody M a → SynthLamBody M b → SynthLamBody M (.binop op a b)
  | pair {M a b} : SynthLamBody M a → SynthLamBody M b → SynthLamBody M (.pair a b)
  | fst {M e} : SynthLamBody M e → SynthLamBody M (.fst e)
  | snd {M e} : SynthLamBody M e → SynthLamBody M (.snd e)
  | inl {M e} : SynthLamBody M e → SynthLamBody M (.inl e)
  | inr {M e} : SynthLamBody M e → SynthLamBody M (.inr e)
  | ite {M c t f} : SynthLamBody M c → SynthLamBody M t → SynthLamBody M f → SynthLamBody M (.ite c t f)
  | letIn (j : Nat) {M a b} :
      SynthLamBody M a → SynthLamBody ((tmpVar j, .eq) :: M) b →
      SynthLamBody M (.letIn (tmpVar j) a b)
  | matchSum (j₀ j₁ : Nat) {M s l r} :
      SynthLamBody M s → SynthLamBody ((tmpVar j₀, .eq) :: M) l →
      SynthLamBody ((tmpVar j₁, .eq) :: M) r →
      SynthLamBody M (.matchSum s (tmpVar j₀) l (tmpVar j₁) r)
  | appBack (a : AbsId) {M arg} : SynthLamBody M arg → SynthLamBody M (.app (.var (backVar a)) arg)

mutual
  inductive SynthExpr : List (Var × ValMask) → HLLC.Expr → ValMask → Prop where
    | val {M v m} : ValSynthLams v = Bool.true → m.Holds v v → SynthExpr M (.val v) m
    | var {M x m} : (lookupMask M x).Sub m → SynthExpr M (.var x) m
    | panic {M m} : SynthExpr M .panic m
    | unop {M op e m} : SynthExpr M e .any → ValMask.Sub .eq m → SynthExpr M (.unop op e) m
    | binop {M op a b m} : SynthExpr M a .any → SynthExpr M b .any → ValMask.Sub .eq m → SynthExpr M (.binop op a b) m
    | pair {M a b m₀ m₁ m} :
        SynthExpr M a m₀ → SynthExpr M b m₁ →
        (∀ x₀ x₁ y₀ y₁, m₀.Holds x₀ x₁ → m₁.Holds y₀ y₁ → m.Holds (.pair x₀ y₀) (.pair x₁ y₁)) →
        SynthExpr M (.pair a b) m
    | fst {M e m₀ m} : SynthExpr M e (.pair m₀ .any) → m₀.Sub m → SynthExpr M (.fst e) m
    | snd {M e m₁ m} : SynthExpr M e (.pair .any m₁) → m₁.Sub m → SynthExpr M (.snd e) m
    | inl {M e m₀ m} :
        SynthExpr M e m₀ → (∀ x₀ x₁, m₀.Holds x₀ x₁ → m.Holds (.inl x₀) (.inl x₁)) → SynthExpr M (.inl e) m
    | inr {M e m₁ m} :
        SynthExpr M e m₁ → (∀ y₀ y₁, m₁.Holds y₀ y₁ → m.Holds (.inr y₀) (.inr y₁)) → SynthExpr M (.inr e) m
    | ite {M c t f m} : SynthExpr M c .any → SynthExpr M t m → SynthExpr M f m → SynthExpr M (.ite c t f) m
    | letIn {M x a b m₁ m} : SynthExpr M a m₁ → SynthExpr ((x, m₁) :: M) b m → SynthExpr M (.letIn x a b) m
    | matchSum {M s x₀ l x₁ r m₀ m₁ m} :
        SynthExpr M s (.sum m₀ m₁) → SynthExpr ((x₀, m₀) :: M) l m → SynthExpr ((x₁, m₁) :: M) r m →
        SynthExpr M (.matchSum s x₀ l x₁ r) m
    | loop {M init x body m_acc m} :
        SynthExpr M init m_acc → SynthExpr ((x, m_acc) :: M) body (.sum m_acc m) →
        SynthExpr M (.loop init x body) m
    | app {M ef ea m} : SynthExpr M ef .any → SynthExpr M ea .eq → ValMask.Sub .eq m → SynthExpr M (.app ef ea) m
    | lam {M idx b m} :
        SynthLamBody ((tmpVar idx, .eq) :: M) b → ValMask.Sub .any m → SynthExpr M (.lam (tmpVar idx) b) m
    | call {M fn args m} : SynthExprArgs M args → ValMask.Sub .eq m → SynthExpr M (.call fn args) m

  inductive SynthExprArgs : List (Var × ValMask) → List HLLC.Expr → Prop where
    | nil {M} : SynthExprArgs M []
    | cons {M e es} : SynthExpr M e .eq → SynthExprArgs M es → SynthExprArgs M (e :: es)
end

structure SynthCont (e : HLLC.Expr) : Prop where
  synth : SynthExpr [] e .any
  no_tmp : ExprNoTmpVars e

theorem SynthExpr.mono_mask {M : List (Var × ValMask)} {e : HLLC.Expr} {m m' : ValMask}
    (h : SynthExpr M e m) (hsub : m.Sub m') : SynthExpr M e m' := by
  cases h with
  | val hv hm => exact .val hv (hsub _ _ hm)
  | var hs => exact .var (hs.trans hsub)
  | panic => exact .panic
  | unop he hs => exact .unop he (hs.trans hsub)
  | binop ha hb hs => exact .binop ha hb (hs.trans hsub)
  | pair ha hb hs => exact .pair ha hb (fun x₀ x₁ y₀ y₁ h₀ h₁ => hsub _ _ (hs x₀ x₁ y₀ y₁ h₀ h₁))
  | fst he hs => exact .fst he (hs.trans hsub)
  | snd he hs => exact .snd he (hs.trans hsub)
  | inl he hs => exact .inl he (fun x₀ x₁ h₀ => hsub _ _ (hs x₀ x₁ h₀))
  | inr he hs => exact .inr he (fun y₀ y₁ h₁ => hsub _ _ (hs y₀ y₁ h₁))
  | ite hc ht hf => exact .ite hc (ht.mono_mask hsub) (hf.mono_mask hsub)
  | letIn ha hb => exact .letIn ha (hb.mono_mask hsub)
  | matchSum hs hl hr => exact .matchSum hs (hl.mono_mask hsub) (hr.mono_mask hsub)
  | loop hi hb => exact .loop hi (hb.mono_mask hsub.sum_right)
  | app hf ha hs => exact .app hf ha (hs.trans hsub)
  | lam hb hs => exact .lam hb (hs.trans hsub)
  | call ha hs => exact .call ha (hs.trans hsub)

theorem SynthLamBody.to_synthExpr {M : List (Var × ValMask)} {e : HLLC.Expr}
    (h : SynthLamBody M e) : SynthExpr M e .eq := by
  induction h with
  | val hw => exact .val hw rfl
  | var hm => exact .var (hm ▸ ValMask.Sub.refl .eq)
  | panic => exact .panic
  | unop _ ih => exact .unop (ih.mono_mask (.any _)) (.refl .eq)
  | binop _ _ iha ihb => exact .binop (iha.mono_mask (.any _)) (ihb.mono_mask (.any _)) (.refl .eq)
  | pair _ _ iha ihb => exact .pair iha ihb (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)
  | fst _ ih =>
    exact .fst (ih.mono_mask fun v₀ v₁ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | snd _ ih =>
    exact .snd (ih.mono_mask fun v₀ v₁ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | inl _ ih => exact .inl ih (fun _ _ h₀ => h₀ ▸ rfl)
  | inr _ ih => exact .inr ih (fun _ _ h₁ => h₁ ▸ rfl)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc.mono_mask (.any _)) iht ihf
  | letIn j _ _ iha ihb => exact .letIn iha ihb
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr => exact .matchSum (ihs.mono_mask .eq_sum) ihl ihr
  | appBack a _ iha => exact .app (.var (.any _)) iha (.refl .eq)

theorem SynthLamBody.to_openAppSim (F : HLLC.Val → HLLC.Val → Prop) {prog : HLLC.Prog}
    {Δ : MaskTyEnv} {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty}
    (h : SynthLamBody M e) (hc : MaskEnvCompat Δ M) (ht : HLLC.HasType prog Δ.toTyEnv e τ) :
    OpenAppSim F Δ e e := by
  induction h generalizing Δ τ with
  | val _ => exact .val Δ _
  | var hm => cases ht with | var hlk => exact .var (.inl hm) (hc _ _ hlk)
  | panic => exact .panic Δ
  | unop _ ih => cases ht with | unop he _ => exact .unop (ih hc he)
  | binop _ _ iha ihb => cases ht with | binop ha hb _ => exact .binop (iha hc ha) (ihb hc hb)
  | pair _ _ iha ihb => cases ht with | pair ha hb => exact .pair (iha hc ha) (ihb hc hb)
  | fst _ ih => cases ht with | fst he => exact .fst (ih hc he)
  | snd _ ih => cases ht with | snd he => exact .snd (ih hc he)
  | inl _ ih => cases ht with | inl he => exact .inl (ih hc he)
  | inr _ ih => cases ht with | inr he => exact .inr (ih hc he)
  | ite _ _ _ ihc iht ihf =>
    cases ht with | ite hc' ht' hf' => exact .ite (ihc hc hc') (iht hc ht') (ihf hc hf')
  | letIn j _ _ iha ihb =>
    cases ht with | letIn ha hb => exact .letIn j _ (iha hc ha) (ihb (hc.cons _ _ _) hb)
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    cases ht with
    | matchSum hs hl hr =>
      exact .matchSum j₀ j₁ _ _ (ihs hc hs) (ihl (hc.cons _ _ _) hl) (ihr (hc.cons _ _ _) hr)
  | appBack a _ iha =>
    cases ht with | app hf ha => cases hf with | var hlk =>
      exact .appVar (backVar_ne_tmpVar a) (hc _ _ hlk) (iha hc ha)

theorem SynthLamBody.to_pureBodyTypedSim {prog : HLLC.Prog} {Γ : HLLC.TyEnv}
    {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty}
    (h : SynthLamBody M e) (ht : HLLC.HasType prog Γ e τ) :
    PureBodyTypedSim Γ e e τ := by
  induction h generalizing Γ τ with
  | val hw => cases ht with | val hv => exact .val (ValRel.refl_of_valSynthLams hv hw)
  | var _ => cases ht with | var hlk => exact .var hlk
  | panic => exact .panic
  | unop _ ih => cases ht with | unop he hop => exact .unop (ih he) hop
  | binop _ _ iha ihb => cases ht with | binop ha hb hop => exact .binop (iha ha) (ihb hb) hop
  | pair _ _ iha ihb => cases ht with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | fst _ ih => cases ht with | fst he => exact .fst (ih he)
  | snd _ ih => cases ht with | snd he => exact .snd (ih he)
  | inl _ ih => cases ht with | inl he => exact .inl (ih he)
  | inr _ ih => cases ht with | inr he => exact .inr (ih he)
  | ite _ _ _ ihc iht ihf => cases ht with | ite hc ht' hf => exact .ite (ihc hc) (iht ht') (ihf hf)
  | letIn j _ _ iha ihb => cases ht with | letIn ha hb => exact .letIn j (iha ha) (ihb hb)
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    cases ht with | matchSum hs hl hr => exact .matchSum j₀ j₁ (ihs hs) (ihl hl) (ihr hr)
  | appBack a _ iha =>
    cases ht with | app hf ha => cases hf with | var hlk =>
      exact .appVar (backVar_ne_tmpVar a) hlk (iha ha)

mutual
  theorem SynthExpr.to_closedSim {prog : HLLC.Prog} {V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop}
      {LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop}
      (hval : ∀ {v τ}, HLLC.ValHasType prog v τ → ValSynthLams v = Bool.true → V τ v v)
      (hlam : ∀ {Δ M idx b τ_arg τ_ret}, MaskEnvCompat Δ M → SynthLamBody ((tmpVar idx, .eq) :: M) b →
        HLLC.HasType prog ((tmpVar idx, τ_arg) :: Δ.toTyEnv) b τ_ret →
        LB ((tmpVar idx, τ_arg, .eq) :: Δ) b b τ_ret)
      (hcall : ∀ {fn fd vs k v}, prog.findFun? fn = some fd →
        List.Forall₂ (fun τ w => V τ w w) (fd.params.map Prod.snd) vs →
        HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) → V fd.retTy v v)
      {Δ : MaskTyEnv} {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty} {m : ValMask}
      (hs : SynthExpr M e m) (hc : MaskEnvCompat Δ M) (ht : HLLC.HasType prog Δ.toTyEnv e τ) :
      ClosedSim prog V LB Δ e e τ m := by
    cases hs with
    | val hvl hm => cases ht with | val hv => exact .val (hval hv hvl) hm
    | var hsub => cases ht with | var hlk => exact .var (hc _ _ hlk) hsub
    | panic => exact .panic
    | unop he hsub =>
      cases ht with | unop hte hop => exact .unop (he.to_closedSim hval hlam hcall hc hte) hop hsub
    | binop ha hb hsub =>
      cases ht with | binop hta htb hop =>
        exact .binop (ha.to_closedSim hval hlam hcall hc hta) (hb.to_closedSim hval hlam hcall hc htb) hop hsub
    | pair ha hb hsub =>
      cases ht with | pair hta htb =>
        exact .pair (ha.to_closedSim hval hlam hcall hc hta) (hb.to_closedSim hval hlam hcall hc htb) hsub
    | fst he hsub => cases ht with | fst hte => exact .fst (he.to_closedSim hval hlam hcall hc hte) hsub
    | snd he hsub => cases ht with | snd hte => exact .snd (he.to_closedSim hval hlam hcall hc hte) hsub
    | inl he hsub => cases ht with | inl hte => exact .inl (he.to_closedSim hval hlam hcall hc hte) hsub
    | inr he hsub => cases ht with | inr hte => exact .inr (he.to_closedSim hval hlam hcall hc hte) hsub
    | ite hcd htr hfl =>
      cases ht with | ite htc htt htf =>
        exact .ite (hcd.to_closedSim hval hlam hcall hc htc)
          (htr.to_closedSim hval hlam hcall hc htt) (hfl.to_closedSim hval hlam hcall hc htf)
    | letIn ha hb =>
      cases ht with | letIn hta htb =>
        exact .letIn (ha.to_closedSim hval hlam hcall hc hta) (hb.to_closedSim hval hlam hcall (hc.cons _ _ _) htb)
    | matchSum hsc hl hr =>
      cases ht with | matchSum hts htl htr =>
        exact .matchSum (hsc.to_closedSim hval hlam hcall hc hts)
          (hl.to_closedSim hval hlam hcall (hc.cons _ _ _) htl)
          (hr.to_closedSim hval hlam hcall (hc.cons _ _ _) htr)
    | loop hi hb =>
      cases ht with | loop hti htb =>
        exact .loop (hi.to_closedSim hval hlam hcall hc hti) (hb.to_closedSim hval hlam hcall (hc.cons _ _ _) htb)
    | app hf ha hsub =>
      cases ht with | app htf hta =>
        exact .app (hf.to_closedSim hval hlam hcall hc htf) (ha.to_closedSim hval hlam hcall hc hta) hsub
    | lam hb hsub =>
      cases ht with | lam htb => exact .lam (hlam hc hb htb) hsub
    | call ha hsub =>
      cases ht with | call hfind htargs =>
        exact .call hfind rfl (fun _ _ _ hvs hst => hcall hfind hvs hst)
          (ha.to_closedSim hval hlam hcall hc htargs) hsub

  theorem SynthExprArgs.to_closedSim {prog : HLLC.Prog} {V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop}
      {LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop}
      (hval : ∀ {v τ}, HLLC.ValHasType prog v τ → ValSynthLams v = Bool.true → V τ v v)
      (hlam : ∀ {Δ M idx b τ_arg τ_ret}, MaskEnvCompat Δ M → SynthLamBody ((tmpVar idx, .eq) :: M) b →
        HLLC.HasType prog ((tmpVar idx, τ_arg) :: Δ.toTyEnv) b τ_ret →
        LB ((tmpVar idx, τ_arg, .eq) :: Δ) b b τ_ret)
      (hcall : ∀ {fn fd vs k v}, prog.findFun? fn = some fd →
        List.Forall₂ (fun τ w => V τ w w) (fd.params.map Prod.snd) vs →
        HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) → V fd.retTy v v)
      {Δ : MaskTyEnv} {M : List (Var × ValMask)} {es : List HLLC.Expr} {τs : List HLLC.Ty}
      (hs : SynthExprArgs M es) (hc : MaskEnvCompat Δ M) (ht : HLLC.ArgsHaveType prog Δ.toTyEnv es τs) :
      ClosedSimArgs prog V LB Δ es es τs := by
    cases hs with
    | nil => cases ht; exact .nil
    | cons he hes =>
      cases ht with | cons hte htes =>
        exact .cons (he.to_closedSim hval hlam hcall hc hte) (hes.to_closedSim hval hlam hcall hc htes)
end

private theorem maskTyEnv_mem_of_lookup?_some {Δ : MaskTyEnv} {x : Var} {tm : HLLC.Ty × ValMask}
    (h : MaskTyEnv.lookup? Δ x = some tm) : (x, tm) ∈ Δ := by
  induction Δ with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨y, tm_y⟩; dsimp only [MaskTyEnv.lookup?] at h
    split at h
    · rename_i heq; injection h with htm; subst htm; cases eq_of_beq heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem canonicalMaskEnv_lookup?_cases {Ω : State} {x : Var} {τ : HLLC.Ty} {m : ValMask}
    (hlk : MaskTyEnv.lookup? (canonicalMaskEnv Ω) x = some (τ, m)) :
    (∃ id w, Ω id = some w ∧ w.isBot = Bool.false ∧ x = identToHLLC id ∧ τ = eraseTySharp w.ty ∧ m = .eq) ∨
    (∃ σ τ_s, Ω.containsSymWithTy σ τ_s ∧ x = symVar σ ∧ τ = eraseTySharp τ_s ∧ m = .eq) ∨
    (∃ A ∈ Ω.abs, x = backVar A.absId ∧ τ = A.backFnTy ∧ m = .any) := by
  obtain ⟨⟨x', τ'⟩, hmem, hmk⟩ := List.mem_map.mp (maskTyEnv_mem_of_lookup?_some hlk)
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  unfold canonicalTyEnv at hmem
  simp only [List.mem_append, List.mem_filterMap, List.mem_map, List.mem_flatMap, Prod.exists] at hmem
  rcases hmem with ((⟨id, v, hm, hif⟩ | ⟨σ, τ_s, ⟨w, hw, hcol⟩, hmk⟩) | ⟨A, hA, hmk⟩)
  · cases hb : v.isBot <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq] at hif
    rcases hif with ⟨rfl, rfl⟩
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm, hb, rfl, rfl, by simp⟩
  · simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl⟩
    have hcon : Ω.containsSymWithTy σ τ_s := by
      rcases hw with ⟨id, v, hm, rfl⟩ | ⟨A, hA, hv⟩
      · exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm, Val.mem_collectSyms_iff.mp hcol⟩
      · exact .inr ⟨A, hA, w, hv, Val.mem_collectSyms_iff.mp hcol⟩
    exact .inr (.inl ⟨σ, τ_s, hcon, rfl, rfl, by simp⟩)
  · simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl⟩
    exact .inr (.inr ⟨A, hA, rfl, rfl, by simp⟩)

/-- `EvalEquiv` continuation congruence when two runtime environments agree on all live state/symbolic
variables and relate region-abstraction backward closures via `PureFnSim` (used by `endMutBorrow`). -/
theorem evalEquiv_of_synthCont_pureFnSim {prog_hllc : HLLC.Prog} {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
    {k : HLLC.Expr} {τ_out : HLLC.Ty} (hΩ : Ω.WF) (hk : SynthCont k)
    (hwt : ContWellTyped prog_hllc Ω k τ_out)
    (henv : ∀ id w, Ω id = some w → w.isBot = Bool.false →
      ∃ hv, ρ₀.lookup? (identToHLLC id) = some hv ∧ ρ₁.lookup? (identToHLLC id) = some hv)
    (hsym : ∀ σ τ_s, Ω.containsSymWithTy σ τ_s →
      ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ ρ₁.lookup? (symVar σ) = some hv)
    (habs : ∀ A ∈ Ω.abs, ∃ f₀ f₁,
      ρ₀.lookup? (backVar A.absId) = some f₀ ∧ ρ₁.lookup? (backVar A.absId) = some f₁ ∧
      (f₀ = f₁ ∨ PureFnSim f₀ f₁)) :
    EvalEquiv prog_hllc (k.substMany ρ₀) (k.substMany ρ₁) := by
  have hopen : ClosedSim prog_hllc PureValRel (fun Δ b₀ b₁ _ => OpenAppSim PureFnSim Δ b₀ b₁)
      (canonicalMaskEnv Ω) k k τ_out .any :=
    hk.synth.to_closedSim (fun _ _ => GenValRel.refl _ _)
      (fun hc hb htb => hb.to_openAppSim PureFnSim (hc.cons _ _ _) htb)
      (fun _ _ _ => GenValRel.refl _ _)
      (canonicalMaskEnv_compat Ω)
      (by rw [canonicalMaskEnv_toTyEnv]; exact hwt (canonicalTyEnv Ω) hΩ.canonicalEnvWellTyped)
  have hρ : GenEnvSim PureValRel (canonicalMaskEnv Ω) [] ρ₀ ρ₁ := by
    intro x τ m hlk
    rcases canonicalMaskEnv_lookup?_cases hlk with
      ⟨id, w, hg, hb, rfl, rfl, rfl⟩ | ⟨σ, τ_s, hc, rfl, rfl, rfl⟩ | ⟨A, hA, rfl, rfl, rfl⟩
    · obtain ⟨hv, h₀, h₁⟩ := henv id w hg hb
      exact .inr ⟨hv, hv, h₀, h₁, GenValRel.refl _ _, rfl⟩
    · obtain ⟨hv, h₀, h₁⟩ := hsym σ τ_s hc
      exact .inr ⟨hv, hv, h₀, h₁, GenValRel.refl _ _, rfl⟩
    · obtain ⟨f₀, f₁, h₀, h₁, hf⟩ := habs A hA
      exact .inr ⟨f₀, f₁, h₀, h₁, hf, trivial⟩
  exact (hopen.substMany lamSimSpec_pure hρ).evalEquiv valSimSpec_pure lamSimSpec_pure

/-! ## 6. Program-Parameterized Logical Relation (`ProgValRel`) & `envEquiv` Congruence -/

def hllcTyFirstOrder : HLLC.Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => hllcTyFirstOrder τ₀ && hllcTyFirstOrder τ₁
  | .fn τ_arg τ_ret => hllcTyHasNoFn τ_arg && hllcTyHasNoFn τ_ret

theorem hllcTyFirstOrder_of_hasNoFn {τ : HLLC.Ty} (h : hllcTyHasNoFn τ = Bool.true) :
    hllcTyFirstOrder τ = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at h; simp [hllcTyFirstOrder, ih₀ h.1, ih₁ h.2]
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at h

theorem hllcTyFirstOrder_mkTupleTy {τs : List HLLC.Ty}
    (h : ∀ τ ∈ τs, hllcTyFirstOrder τ = Bool.true) : hllcTyFirstOrder (mkTupleTy τs) = Bool.true := by
  induction τs with
  | nil => rfl
  | cons τ rest ih =>
    cases rest with
    | nil => exact h τ List.mem_cons_self
    | cons τ₁ rs =>
      simp [mkTupleTy, hllcTyFirstOrder, h τ List.mem_cons_self, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

private theorem mutBorrowTysAt_hasNoFn (ρ : RegionVar) (τ : Ty) :
    ∀ t ∈ τ.mutBorrowTysAt ρ, hllcTyHasNoFn t = Bool.true := by
  induction τ with
  | bool | int | unit => intro _ hm; cases hm
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro t hm; rcases List.mem_append.mp hm with h₀ | h₁; exact ih₀ t h₀; exact ih₁ t h₁
  | ref _ _ ih => exact ih
  | refMut ρ' u ih =>
    intro t hm; dsimp [Ty.mutBorrowTysAt] at hm; split at hm
    · rcases List.mem_cons.mp hm with rfl | htl; exact eraseTySharp_hasNoFn u; exact ih t htl
    · exact ih t hm

theorem eraseReturnTy_firstOrder (fd : FunDecl) : hllcTyFirstOrder (eraseReturnTy fd) = Bool.true := by
  unfold eraseReturnTy; dsimp only []
  split
  · have hbt : hllcTyFirstOrder (mkTupleTy (fd.regions.map fun ρ =>
        HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
          (mkTupleTy ((fd.params.map Prod.snd).flatMap fun τ => τ.mutBorrowTysAt ρ)))) = Bool.true := by
      refine hllcTyFirstOrder_mkTupleTy fun t ht => ?_
      obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp ht
      simp only [hllcTyFirstOrder, Bool.and_eq_true]
      exact ⟨mkTupleTy_hasNoFn (mutBorrowTysAt_hasNoFn ρ fd.retTy),
        mkTupleTy_hasNoFn fun u hu => by
          obtain ⟨τ, _, hu'⟩ := List.mem_flatMap.mp hu; exact mutBorrowTysAt_hasNoFn ρ τ u hu'⟩
    cases hregs : fd.regions <;> simp only [hregs, List.map_nil, List.map_cons] at hbt ⊢
    · exact hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy)
    · simp [hllcTyFirstOrder, hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy), hbt]
  · exact hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy)

def ProgValRel (prog : HLLC.Prog) : HLLC.Ty → HLLC.Val → HLLC.Val → Prop
  | .bool, v₀, v₁ => v₀ = v₁ ∧ HLLC.ValHasType prog v₀ .bool
  | .int, v₀, v₁ => v₀ = v₁ ∧ HLLC.ValHasType prog v₀ .int
  | .unit, v₀, v₁ => v₀ = v₁ ∧ HLLC.ValHasType prog v₀ .unit
  | .pair τ₀ τ₁, v₀, v₁ =>
      ∃ a₀ b₀ a₁ b₁, v₀ = .pair a₀ b₀ ∧ v₁ = .pair a₁ b₁ ∧
        ProgValRel prog τ₀ a₀ a₁ ∧ ProgValRel prog τ₁ b₀ b₁
  | .sum τ₀ τ₁, v₀, v₁ =>
      (∃ a₀ a₁, v₀ = .inl a₀ ∧ v₁ = .inl a₁ ∧ ProgValRel prog τ₀ a₀ a₁) ∨
      (∃ b₀ b₁, v₀ = .inr b₀ ∧ v₁ = .inr b₁ ∧ ProgValRel prog τ₁ b₀ b₁)
  | .fn τ_arg τ_ret, f₀, f₁ =>
      (∃ x₀ b₀, f₀ = .lam x₀ b₀) ∧ (∃ x₁ b₁, f₁ = .lam x₁ b₁) ∧
      ClosureEquiv f₀ f₁ ∧
      (∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
        HLLC.StepEval prog m₀ (.app (.val f₀) (.val va)) res₀ →
        ∃ m₁, HLLC.StepEval prog m₁ (.app (.val f₁) (.val va)) res₀ ∧
          (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o)) ∧
      (∀ va m₁ res₁, ProgValRel prog τ_arg va va → res₁ ≠ .div →
        HLLC.StepEval prog m₁ (.app (.val f₁) (.val va)) res₁ →
        ∃ m₀, HLLC.StepEval prog m₀ (.app (.val f₀) (.val va)) res₁ ∧
          (∀ o, res₁ = .val o → ProgValRel prog τ_ret o o))

theorem ProgValRel.symm {prog τ v₀ v₁} (h : ProgValRel prog τ v₀ v₁) : ProgValRel prog τ v₁ v₀ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => obtain ⟨rfl, ht⟩ := h; exact ⟨rfl, ht⟩
  | pair _ _ ih₀ ih₁ => obtain ⟨a₀, b₀, a₁, b₁, rfl, rfl, h₀, h₁⟩ := h; exact ⟨a₁, b₁, a₀, b₀, rfl, rfl, ih₀ h₀, ih₁ h₁⟩
  | sum _ _ ih₀ ih₁ =>
    rcases h with ⟨a₀, a₁, rfl, rfl, ha⟩ | ⟨b₀, b₁, rfl, rfl, hb⟩
    · exact .inl ⟨a₁, a₀, rfl, rfl, ih₀ ha⟩
    · exact .inr ⟨b₁, b₀, rfl, rfl, ih₁ hb⟩
  | fn _ _ _ _ => exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

theorem ProgValRel.to_valEquiv {prog τ v₀ v₁} (h : ProgValRel prog τ v₀ v₁) : HLLCValEquiv v₀ v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => obtain ⟨rfl, _⟩ := h; exact .refl _
  | pair _ _ ih₀ ih₁ => obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := h; exact .pair (ih₀ h₀) (ih₁ h₁)
  | sum _ _ ih₀ ih₁ =>
    rcases h with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
    · exact .inl (ih₀ ha)
    · exact .inr (ih₁ hb)
  | fn _ _ _ _ => obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hcl, _⟩ := h; exact .lam hcl

theorem ProgValRel.eq_and_hasType_of_hasNoFn {prog τ v₀ v₁}
    (h : ProgValRel prog τ v₀ v₁) (hnf : hllcTyHasNoFn τ = Bool.true) :
    v₀ = v₁ ∧ HLLC.ValHasType [] v₀ τ ∧ HLLC.ValHasType prog v₀ τ := by
  induction τ generalizing v₀ v₁ with
  | bool => obtain ⟨rfl, hv⟩ := h; cases hv with | litBool b => exact ⟨rfl, .litBool b, .litBool b⟩
  | int => obtain ⟨rfl, hv⟩ := h; cases hv with | litInt n => exact ⟨rfl, .litInt n, .litInt n⟩
  | unit => obtain ⟨rfl, hv⟩ := h; cases hv; exact ⟨rfl, .litUnit, .litUnit⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := h
    obtain ⟨rfl, e₀, p₀⟩ := ih₀ h₀ hnf.1; obtain ⟨rfl, e₁, p₁⟩ := ih₁ h₁ hnf.2
    exact ⟨rfl, .pair e₀ e₁, .pair p₀ p₁⟩
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    rcases h with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
    · obtain ⟨rfl, ea, pa⟩ := ih₀ ha hnf.1; exact ⟨rfl, .inl ea, .inl pa⟩
    · obtain ⟨rfl, eb, pb⟩ := ih₁ hb hnf.2; exact ⟨rfl, .inr eb, .inr pb⟩
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at hnf

theorem ProgValRel.of_valHasType_firstOrder {prog} (hprog : HLLC.ProgWellTyped prog)
    {τ v} (hfo : hllcTyFirstOrder τ = Bool.true) (hv : HLLC.ValHasType prog v τ) :
    ProgValRel prog τ v v := by
  induction τ generalizing v with
  | bool | int | unit => exact ⟨rfl, hv⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases hv with | pair ha hb => exact ⟨_, _, _, _, rfl, rfl, ih₀ hfo.1 ha, ih₁ hfo.2 hb⟩
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases hv with
    | inl ha => exact .inl ⟨_, _, rfl, rfl, ih₀ hfo.1 ha⟩
    | inr hb => exact .inr ⟨_, _, rfl, rfl, ih₁ hfo.2 hb⟩
  | fn τ_arg τ_ret _ ih_ret =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases hv with | @lam x b _ _ hbody =>
    have hstep : ∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
        HLLC.StepEval prog m₀ (.app (.val (.lam x b)) (.val va)) res₀ →
        ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam x b)) (.val va)) res₀ ∧
          (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o) :=
      fun va m₀ res₀ hva _ hev => ⟨m₀, hev, fun o ho => by
        subst ho
        exact ih_ret (hllcTyFirstOrder_of_hasNoFn hfo.2)
          (stepEval_valHasType hprog (.app (.val (.lam hbody)) (.val (hva.eq_and_hasType_of_hasNoFn hfo.1).2.2)) hev)⟩
    exact ⟨⟨x, b, rfl⟩, ⟨x, b, rfl⟩, .refl _, hstep, hstep⟩

theorem ProgValRel.of_valRel_firstOrder {prog τ v₀ v₁}
    (hfo : hllcTyFirstOrder τ = Bool.true) (h : ValRel τ v₀ v₁) : ProgValRel prog τ v₀ v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool => obtain ⟨b, rfl, rfl⟩ := h; exact ⟨rfl, .litBool b⟩
  | int => obtain ⟨n, rfl, rfl⟩ := h; exact ⟨rfl, .litInt n⟩
  | unit => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .litUnit⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, ih₀ hfo.1 h₀, ih₁ hfo.2 h₁⟩
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    rcases h with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
    · exact .inl ⟨_, _, rfl, rfl, ih₀ hfo.1 ha⟩
    · exact .inr ⟨_, _, rfl, rfl, ih₁ hfo.2 hb⟩
  | fn τ_arg τ_ret _ ih_ret =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    have hfwd {g₀ g₁} (hg : ValRel (.fn τ_arg τ_ret) g₀ g₁) :
        ∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
          HLLC.StepEval prog m₀ (.app (.val g₀) (.val va)) res₀ →
          ∃ m₁, HLLC.StepEval prog m₁ (.app (.val g₁) (.val va)) res₀ ∧
            (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o) := by
      intro va m₀ res₀ hva hne hev
      have hva_rel := ValRel.refl_of_hasNoFn (hva.eq_and_hasType_of_hasNoFn hfo.1).2.1 hfo.1
      rcases hg.2.2.2 va va hva_rel with ⟨o₀, o₁, k₀, k₁, hs₀, hs₁, hro⟩ | ⟨k₀, k₁, hp₀, hp₁⟩
      · have heq := stepEval_det_nondiv hev (HLLC.StepEval.prog_weaken_empty (prog := prog) hs₀) hne nofun
        subst heq; obtain ⟨rfl, _⟩ := hro.eq_and_hasType_of_hasNoFn hfo.2
        exact ⟨k₁, HLLC.StepEval.prog_weaken_empty (prog := prog) hs₁,
          fun _ ho => by cases ho; exact ih_ret (hllcTyFirstOrder_of_hasNoFn hfo.2) hro⟩
      · have heq := stepEval_det_nondiv hev (HLLC.StepEval.prog_weaken_empty (prog := prog) hp₀) hne nofun
        subst heq; exact ⟨k₁, HLLC.StepEval.prog_weaken_empty (prog := prog) hp₁, nofun⟩
    exact ⟨h.1, h.2.1, h.2.2.1, hfwd h, hfwd h.symm⟩

theorem ProgValRel.refl_of_hasNoLam {prog τ v}
    (hv : HLLC.ValHasType prog v τ) (hnl : hllcValHasNoLam v = Bool.true) : ProgValRel prog τ v v := by
  induction τ generalizing v with
  | bool | int | unit => exact ⟨rfl, hv⟩
  | pair _ _ ih₀ ih₁ =>
    cases hv with | pair h₀ h₁ =>
    simp only [hllcValHasNoLam, Bool.and_eq_true] at hnl
    exact ⟨_, _, _, _, rfl, rfl, ih₀ h₀ hnl.1, ih₁ h₁ hnl.2⟩
  | sum _ _ ih₀ ih₁ =>
    cases hv with
    | inl h₀ => exact .inl ⟨_, _, rfl, rfl, ih₀ h₀ hnl⟩
    | inr h₁ => exact .inr ⟨_, _, rfl, rfl, ih₁ h₁ hnl⟩
  | fn _ _ _ _ => cases hv with | lam _ => simp [hllcValHasNoLam] at hnl

theorem ProgValRel.refl_of_valSynthLams {prog τ v}
    (hv : HLLC.ValHasType prog v τ) (hs : ValSynthLams v = Bool.true) : ProgValRel prog τ v v := by
  induction τ generalizing v with
  | bool | int | unit => exact ⟨rfl, hv⟩
  | pair _ _ ih₀ ih₁ =>
    cases hv with | pair h₀ h₁ =>
    simp only [ValSynthLams, Bool.and_eq_true] at hs
    exact ⟨_, _, _, _, rfl, rfl, ih₀ h₀ hs.1, ih₁ h₁ hs.2⟩
  | sum _ _ ih₀ ih₁ =>
    cases hv with
    | inl h₀ => exact .inl ⟨_, _, rfl, rfl, ih₀ h₀ hs⟩
    | inr h₁ => exact .inr ⟨_, _, rfl, rfl, ih₁ h₁ hs⟩
  | fn τ_arg τ_ret _ _ =>
    cases hv with | @lam x body _ _ hbody =>
    cases body with
    | val w =>
      cases hbody with | val hw =>
      have hstep : ∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
          HLLC.StepEval prog m₀ (.app (.val (.lam x (.val w))) (.val va)) res₀ →
          ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam x (.val w))) (.val va)) res₀ ∧
            (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o) := by
        intro va m₀ res₀ _ hne hev
        have hdet := stepEval_det_nondiv hev (.appVal (.val 1 _) (.val 1 _) (.val 0 w)) hne nofun
        subst hdet
        exact ⟨m₀, hev, fun _ ho => by cases ho; exact ProgValRel.refl_of_hasNoLam hw hs⟩
      exact ⟨⟨x, _, rfl⟩, ⟨x, _, rfl⟩, .refl _, hstep, hstep⟩
    | var y =>
      simp only [ValSynthLams, beq_iff_eq] at hs; subst hs
      cases hbody with | var hlk =>
      simp only [HLLC.TyEnv.lookup?_cons_self, Option.some.injEq] at hlk; subst hlk
      have hstep : ∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
          HLLC.StepEval prog m₀ (.app (.val (.lam x (.var x))) (.val va)) res₀ →
          ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam x (.var x))) (.val va)) res₀ ∧
            (∀ o, res₀ = .val o → ProgValRel prog τ_arg o o) := by
        intro va m₀ res₀ hva hne hev
        have happ : HLLC.StepEval prog 2 (.app (.val (.lam x (.var x))) (.val va)) (.val va) :=
          .appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 va)
        have hdet := stepEval_det_nondiv hev happ hne nofun
        subst hdet
        exact ⟨m₀, hev, fun _ ho => by cases ho; exact hva⟩
      exact ⟨⟨x, _, rfl⟩, ⟨x, _, rfl⟩, .refl _, hstep, hstep⟩
    | _ => simp [ValSynthLams] at hs

theorem valSimSpec_prog {prog : HLLC.Prog} : ValSimSpec prog (ProgValRel prog) where
  symm h := h.symm
  to_valEquiv h := h.to_valEquiv
  eq_of_hasNoFn h hnf := (h.eq_and_hasType_of_hasNoFn hnf).1
  lit_bool b := ⟨rfl, .litBool b⟩
  lit_int n := ⟨rfl, .litInt n⟩
  lit_unit := ⟨rfl, .litUnit⟩
  pair_mk h₀ h₁ := ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩
  pair_inv h := by obtain ⟨_, _, a₁, b₁, h₀, rfl, ha, hb⟩ := h; cases h₀; exact ⟨a₁, b₁, rfl, ha, hb⟩
  inl_mk ha := .inl ⟨_, _, rfl, rfl, ha⟩
  inr_mk hb := .inr ⟨_, _, rfl, rfl, hb⟩
  inl_inv h := by rcases h with ⟨_, a₁, h₀, rfl, ha⟩ | ⟨_, _, h₀, _⟩; (cases h₀; exact ⟨a₁, rfl, ha⟩); cases h₀
  inr_inv h := by rcases h with ⟨_, _, h₀, _⟩ | ⟨_, b₁, h₀, rfl, hb⟩; cases h₀; (cases h₀; exact ⟨b₁, rfl, hb⟩)
  app_val {τ_arg τ_ret f₀ f₁ va m₀ res₀} hf hva hne hev := by
    obtain ⟨m₁, hev₁, ho⟩ := hf.2.2.2.1 va m₀ res₀ hva hne hev
    refine ⟨m₁, res₀, hev₁, ?_⟩
    cases res₀ with
    | val o => exact ⟨rfl, ho o rfl⟩
    | panic => trivial
    | div => exact False.elim (hne rfl)

private theorem lamSimSpec_empty {V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop} :
    LamSimSpec V (fun _ _ _ _ => False) := ⟨nofun, nofun, nofun⟩

def ProgLamSim (prog : HLLC.Prog) (Δ : MaskTyEnv) (b₀ b₁ : HLLC.Expr) (τ_ret : HLLC.Ty) : Prop :=
  OpenAppSim ClosureEquiv Δ b₀ b₁ ∧ ClosedSim prog (ProgValRel prog) (fun _ _ _ _ => False) Δ b₀ b₁ τ_ret .eq

theorem lamSimSpec_prog {prog : HLLC.Prog} : LamSimSpec (ProgValRel prog) (ProgLamSim prog) where
  symm h := ⟨h.1.symm (fun hf => hf.symm), h.2.symm valSimSpec_prog lamSimSpec_empty⟩
  substMany h hρ := ⟨h.1.substMany (fun hr => .inr hr.2.2.1) hρ, h.2.substMany lamSimSpec_empty hρ⟩
  eval_lam {idx b₀ b₁ τ_arg τ_ret} h := by
    have hstep {g₀ g₁ : HLLC.Expr}
        (hc : ClosedSim prog (ProgValRel prog) (fun _ _ _ _ => False) [(tmpVar idx, τ_arg, .eq)] g₀ g₁ τ_ret .eq)
        (va : HLLC.Val) (m₀ : Nat) (res₀ : HLLC.Result)
        (hva : ProgValRel prog τ_arg va va) (hne : res₀ ≠ .div)
        (hev : HLLC.StepEval prog m₀ (.app (.val (.lam (tmpVar idx) g₀)) (.val va)) res₀) :
        ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam (tmpVar idx) g₁)) (.val va)) res₀ ∧
          (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o) := by
      cases hev with
      | zero => exact False.elim (hne rfl)
      | appAbortFn hf hab => cases hf; cases hab
      | appAbortArg _ ha hab => cases ha; cases hab
      | @appVal k _ _ _ _ _ _ hf ha hb₀ =>
        cases hf; cases ha
        obtain ⟨mb₁, res₁, hb₁, hres⟩ :=
          (hc.subst lamSimSpec_empty hva rfl).stepEval valSimSpec_prog lamSimSpec_empty k _ hb₀ hne
        cases res₀ with
        | div => exact False.elim (hne rfl)
        | panic =>
          obtain ⟨_, rfl⟩ := hres.eq_panic_of_abort trivial hne
          exact ⟨mb₁ + 2, .appVal (.val (mb₁ + 1) _) (.val (mb₁ + 1) _) hb₁, nofun⟩
        | val o₀ =>
          obtain ⟨o₁, rfl, hvo, heq⟩ := hres.val_inv; cases heq
          exact ⟨mb₁ + 2, .appVal (.val (mb₁ + 1) _) (.val (mb₁ + 1) _) hb₁, fun _ ho => by cases ho; exact hvo⟩
    exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
      (h.1.to_appOnlySim fun z hz => by rw [MaskTyEnv.lookup?_cons_ne (hz _).symm]; rfl).closureEquiv_lam _,
      hstep h.2, hstep (h.2.symm valSimSpec_prog lamSimSpec_empty)⟩

theorem SynthLamBody.to_closedSim_empty {prog : HLLC.Prog} {V : HLLC.Ty → HLLC.Val → HLLC.Val → Prop}
    (hval : ∀ {v τ}, HLLC.ValHasType prog v τ → ValSynthLams v = Bool.true → V τ v v)
    {Δ : MaskTyEnv} {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hs : SynthLamBody M e) (hc : MaskEnvCompat Δ M) (ht : HLLC.HasType prog Δ.toTyEnv e τ) :
    ClosedSim prog V (fun _ _ _ _ => False) Δ e e τ .eq := by
  induction hs generalizing Δ τ with
  | val hw => cases ht with | val hv => exact .val (hval hv hw) rfl
  | var hm => cases ht with | var hlk => exact .var (hc _ _ hlk) (hm ▸ .refl .eq)
  | panic => exact .panic
  | unop _ ih => cases ht with | unop hte hop => exact .unop ((ih hc hte).mono_mask (.any _)) hop (.refl .eq)
  | binop _ _ iha ihb =>
    cases ht with | binop hta htb hop =>
      exact .binop ((iha hc hta).mono_mask (.any _)) ((ihb hc htb).mono_mask (.any _)) hop (.refl .eq)
  | pair _ _ iha ihb =>
    cases ht with | pair hta htb => exact .pair (iha hc hta) (ihb hc htb) (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)
  | fst _ ih =>
    cases ht with | fst hte =>
      exact .fst ((ih hc hte).mono_mask fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | snd _ ih =>
    cases ht with | snd hte =>
      exact .snd ((ih hc hte).mono_mask fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | inl _ ih => cases ht with | inl hte => exact .inl (ih hc hte) (fun _ _ h₀ => h₀ ▸ rfl)
  | inr _ ih => cases ht with | inr hte => exact .inr (ih hc hte) (fun _ _ h₁ => h₁ ▸ rfl)
  | ite _ _ _ ihc iht ihf =>
    cases ht with | ite htc htt htf => exact .ite ((ihc hc htc).mono_mask (.any _)) (iht hc htt) (ihf hc htf)
  | letIn j _ _ iha ihb => cases ht with | letIn hta htb => exact .letIn (iha hc hta) (ihb (hc.cons _ _ _) htb)
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    cases ht with | matchSum hts htl htr =>
      exact .matchSum ((ihs hc hts).mono_mask .eq_sum) (ihl (hc.cons _ _ _) htl) (ihr (hc.cons _ _ _) htr)
  | appBack a _ iha =>
    cases ht with | app htf hta => cases htf with | var hlk =>
      exact .app (.var (hc _ _ hlk) (.any _)) (iha hc hta) (.refl .eq)

theorem loanMutTys_hasNoFn (A : RegionAbs) : hllcTyHasNoFn (mkTupleTy A.loanMutTys) = Bool.true := by
  have hval : ∀ (v : Val) p, p ∈ v.activeLoansMutTyped → hllcTyHasNoFn p.2 = Bool.true := by
    intro v; induction v with
    | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => intro _ hm; cases hm
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | pair _ _ ih₀ ih₁ =>
      intro p hm; rcases List.mem_append.mp hm with h₀ | h₁; exact ih₀ p h₀; exact ih₁ p h₁
    | loanMut _ τ => intro p hm; rcases List.mem_singleton.mp hm with rfl; exact eraseTySharp_hasNoFn τ
  refine mkTupleTy_hasNoFn fun t ht => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, hpv⟩ := List.mem_flatMap.mp hp
  exact hval v p hpv

private theorem stepEvalArgs_map_val (prog : HLLC.Prog) (n : Nat) (vs : List HLLC.Val) :
    HLLC.StepEvalArgs prog (n + 1) (vs.map HLLC.Expr.val) (.inr vs) := by
  induction vs with
  | nil => exact .nil n
  | cons v rest ih => exact .consVal (.val n v) ih

private theorem argsHaveType_map_val {prog : HLLC.Prog} {τs : List HLLC.Ty} {vs : List HLLC.Val}
    (hnf : ∀ τ ∈ τs, hllcTyHasNoFn τ = Bool.true)
    (hvs : List.Forall₂ (fun τ w => ProgValRel prog τ w w) τs vs) :
    HLLC.ArgsHaveType prog [] (vs.map HLLC.Expr.val) τs := by
  induction hvs with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (.val (hr.eq_and_hasType_of_hasNoFn (hnf _ List.mem_cons_self)).2.2)
      (ih fun τ hτ => hnf τ (List.mem_cons_of_mem _ hτ))

/-- `EvalEquiv` continuation congruence for `SynthCont` continuations (including `.call` and `.loop`)
when region-abstraction closures are related by `ClosureEquiv` and live variables are typed. -/
theorem evalEquiv_of_synthCont_closureEquiv {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S₀ S₁ : EnvState} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS₀ : S₀.SemWF prog_hllc) (hΩ_eq : S₀.Ω = S₁.Ω)
    (hk : SynthCont k) (hwt : ContWellTyped prog_hllc S₀.Ω k τ_out)
    (hlive : ∀ id w, S₀.Ω id = some w → w.isBot = Bool.false →
      ∃ hv, S₀.ρ.lookup? (identToHLLC id) = some hv ∧ S₁.ρ.lookup? (identToHLLC id) = some hv ∧
        HLLC.ValHasType prog_hllc hv (eraseTySharp w.ty))
    (hsym : ∀ σ τ_s, S₀.Ω.containsSymWithTy σ τ_s →
      ∃ hv, S₀.ρ.lookup? (symVar σ) = some hv ∧ S₁.ρ.lookup? (symVar σ) = some hv)
    (habs : ∀ A ∈ S₀.Ω.abs, ∃ x₀ b₀ x₁ b₁,
      S₀.ρ.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      S₁.ρ.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁)) :
    EvalEquiv prog_hllc (k.substMany S₀.ρ) (k.substMany S₁.ρ) := by
  have hcall : ∀ {fn fd vs n v}, prog_hllc.findFun? fn = some fd →
      List.Forall₂ (fun τ w => ProgValRel prog_hllc τ w w) (fd.params.map Prod.snd) vs →
      HLLC.StepEval prog_hllc n (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) →
      ProgValRel prog_hllc fd.retTy v v := by
    intro fn fd vs n v hfind hvs hbody
    obtain ⟨hp_nf, hret_fo⟩ := hprog_fo fd (List.mem_of_find?_eq_some hfind)
    have hargs_ty := argsHaveType_map_val
      (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hp_nf p hp) hvs
    have hlen : fd.params.length = vs.length := by have := hvs.length_eq; simpa using this
    have hv_ty := stepEval_valHasType hprog (.call hfind hargs_ty)
      (.callVal (stepEvalArgs_map_val prog_hllc n vs) hfind hlen hbody)
    exact ProgValRel.of_valHasType_firstOrder hprog hret_fo hv_ty
  have hopen : ClosedSim prog_hllc (ProgValRel prog_hllc) (ProgLamSim prog_hllc)
      (canonicalMaskEnv S₀.Ω) k k τ_out .any :=
    hk.synth.to_closedSim (fun hv hsl => ProgValRel.refl_of_valSynthLams hv hsl)
      (fun hc hb htb => ⟨hb.to_openAppSim ClosureEquiv (hc.cons _ _ _) htb,
        hb.to_closedSim_empty (fun hv hsl => ProgValRel.refl_of_valSynthLams hv hsl) (hc.cons _ _ _) htb⟩)
      hcall (canonicalMaskEnv_compat S₀.Ω)
      (by rw [canonicalMaskEnv_toTyEnv]; exact hwt (canonicalTyEnv S₀.Ω) hS₀.wf.wf_Ω.canonicalEnvWellTyped)
  have hρ : GenEnvSim (ProgValRel prog_hllc) (canonicalMaskEnv S₀.Ω) [] S₀.ρ S₁.ρ := by
    intro x τ m hlk
    rcases canonicalMaskEnv_lookup?_cases hlk with
      ⟨id, w, hg, hb, rfl, rfl, rfl⟩ | ⟨σ, τ_s, hc, rfl, rfl, rfl⟩ | ⟨A, hA, rfl, rfl, rfl⟩
    · obtain ⟨hv, h₀, h₁, hty⟩ := hlive id w hg hb
      exact .inr ⟨hv, hv, h₀, h₁,
        ProgValRel.of_valHasType_firstOrder hprog (hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn w.ty)) hty, rfl⟩
    · obtain ⟨hv, h₀, h₁⟩ := hsym σ τ_s hc
      obtain ⟨hv', h₀', hty⟩ := hS₀.sym_wt σ τ_s hc
      rw [h₀] at h₀'; injection h₀' with he; subst he
      exact .inr ⟨hv, hv, h₀, h₁,
        ProgValRel.of_valRel_firstOrder (hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn τ_s))
          (ValRel.refl_of_hasNoFn hty (eraseTySharp_hasNoFn τ_s)), rfl⟩
    · obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hcl⟩ := habs A hA
      obtain ⟨f₀, hf₀_lk, hf₀⟩ := hS₀.abs_wt A hA
      rw [h₀] at hf₀_lk; injection hf₀_lk with he; subst he
      have hvr := ValRel.of_closureSemWF (loanMutTys_hasNoFn A) (borrowMutTys_hasNoFn A) hf₀ ⟨x₁, b₁, rfl⟩ hcl
      have hfo : hllcTyFirstOrder A.backFnTy = Bool.true := by
        simp [RegionAbs.backFnTy, hllcTyFirstOrder, loanMutTys_hasNoFn A, borrowMutTys_hasNoFn A]
      exact .inr ⟨_, _, h₀, h₁, ProgValRel.of_valRel_firstOrder hfo hvr, trivial⟩
  let _ := hΩ_eq
  exact (hopen.substMany lamSimSpec_prog hρ).evalEquiv valSimSpec_prog lamSimSpec_prog

private theorem valHasType_weaken_noFn {prog : HLLC.Prog} {v : HLLC.Val} {τ : HLLC.Ty}
    (ht : HLLC.ValHasType [] v τ) (hnf : hllcTyHasNoFn τ = Bool.true) : HLLC.ValHasType prog v τ :=
  ((ProgValRel.of_valRel_firstOrder (prog := prog) (hllcTyFirstOrder_of_hasNoFn hnf)
    (ValRel.refl_of_hasNoFn ht hnf)).eq_and_hasType_of_hasNoFn hnf).2.2

/-- Corollary of `evalEquiv_of_synthCont_closureEquiv` for `StateRelEnv.envEquiv` when live state entries
contain no dead `.bot`/`.loanMut` leaves. -/
theorem StateRelEnv.envEquiv_evalEquiv_of_noDeadLeaves {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS₀ : ({ Ω := Ω, ρ := ρ₀ } : EnvState).SemWF prog_hllc)
    (hk : SynthCont k) (hwt : ContWellTyped prog_hllc Ω k τ_out)
    (hnd : ∀ id w, Ω id = some w → w.isBot = Bool.false → w.hasNoDeadLeaves = Bool.true)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ ρ₁.lookup? (symVar σ) = some hv)
    (habs : ∀ A ∈ Ω.abs, ∃ x₀ b₀ x₁ b₁,
      ρ₀.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      ρ₁.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁))
    (hlive : ∀ id w, Ω id = some w → w.isBot = Bool.false →
      ∃ hv₀ hv₁, ρ₀.lookup? (identToHLLC id) = some hv₀ ∧
        ρ₁.lookup? (identToHLLC id) = some hv₁ ∧ ValLiveAgree w hv₀ hv₁) :
    EvalEquiv prog_hllc (k.substMany ρ₀) (k.substMany ρ₁) := by
  refine evalEquiv_of_synthCont_closureEquiv (S₁ := { Ω := Ω, ρ := ρ₁ }) hprog hprog_fo hS₀ rfl hk hwt
    (fun id w hg hb => ?_)
    (fun σ _ hc => hsym σ (fun hf => hf (State.containsSym_of_containsSymWithTy hc))) habs
  obtain ⟨hv₀, hv₁, h₀, h₁, hag⟩ := hlive id w hg hb
  obtain rfl := hag.eq_of_hasNoDeadLeaves (hnd id w hg hb)
  obtain ⟨hv', h₀', hevp⟩ := hS₀.wf.val_coherent id w hg hb
  rw [h₀] at h₀'; injection h₀' with he; subst he
  have hty₀ := hS₀.valHasType_of_evalValWithPrev_noDeadLeaves hevp rfl (hnd id w hg hb)
    (fun σ' τ' hs => .inl ⟨id, w, hg, hs⟩)
    (fun ℓ' τ' hb' w' hf => eqUpToRegions_of_containsBorrowShrResWithTy hS₀.wf.wf_Ω (.inl ⟨id, w, hg, hb'⟩) hf)
  exact ⟨hv₀, h₀, h₁, valHasType_weaken_noFn hty₀ (eraseTySharp_hasNoFn w.ty)⟩

/-! ## 7. Reorganization Bridge (`ReorgHLLCM.preserves_synthExpr` & `ReorgHLLCM.eval_hllc`) -/

def MaskEnvClean (M : List (Var × ValMask)) : Prop :=
  (∀ id, lookupMask M (identToHLLC id) = .eq) ∧ (∀ σ, lookupMask M (symVar σ) = .eq)

theorem MaskEnvClean.nil : MaskEnvClean [] :=
  ⟨fun id => defaultVarMask_identToHLLC id, fun σ => defaultVarMask_symVar σ⟩

theorem MaskEnvClean.cons_eq {M : List (Var × ValMask)} (h : MaskEnvClean M) (x : Var) :
    MaskEnvClean ((x, .eq) :: M) :=
  ⟨fun id => by by_cases he : x = identToHLLC id; (subst he; simp); simp [lookupMask_cons_ne he, h.1 id],
   fun σ => by by_cases he : x = symVar σ; (subst he; simp); simp [lookupMask_cons_ne he, h.2 σ]⟩

theorem MaskEnvClean.cons_backVar {M : List (Var × ValMask)} (h : MaskEnvClean M) (a : AbsId) (m : ValMask) :
    MaskEnvClean ((backVar a, m) :: M) :=
  ⟨fun id => by rw [lookupMask_cons_ne (identToHLLC_ne_backVar id a).symm]; exact h.1 id,
   fun σ => by rw [lookupMask_cons_ne (symVar_ne_backVar σ a).symm]; exact h.2 σ⟩

theorem MaskEnvClean.cons_tmpVar {M : List (Var × ValMask)} (h : MaskEnvClean M) (j : Nat) (m : ValMask) :
    MaskEnvClean ((tmpVar j, m) :: M) :=
  ⟨fun id => by rw [lookupMask_cons_ne (identToHLLC_ne_tmpVar id j).symm]; exact h.1 id,
   fun σ => by rw [lookupMask_cons_ne (symVar_ne_tmpVar σ j).symm]; exact h.2 σ⟩

theorem defaultHLLCVal_hasNoLam (τ : Ty) : hllcValHasNoLam (defaultHLLCVal τ) = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ => simp [defaultHLLCVal, hllcValHasNoLam, ih₀, ih₁]
  | sum _ _ ih₀ _ => exact ih₀
  | ref _ _ ih | refMut _ _ ih => exact ih

theorem valSynthLams_of_hasNoLam : ∀ (v : HLLC.Val), hllcValHasNoLam v = Bool.true → ValSynthLams v = Bool.true
  | .lit _, _ => rfl
  | .pair a b, h => by
    simp only [hllcValHasNoLam, ValSynthLams, Bool.and_eq_true] at h ⊢
    exact ⟨valSynthLams_of_hasNoLam a h.1, valSynthLams_of_hasNoLam b h.2⟩
  | .inl a, h => valSynthLams_of_hasNoLam a h
  | .inr a, h => valSynthLams_of_hasNoLam a h
  | .lam _ _, h => by simp [hllcValHasNoLam] at h

theorem defaultValOfHLLCTy_hasNoLam {τ : HLLC.Ty} (h : hllcTyHasNoFn τ = Bool.true) :
    hllcValHasNoLam (defaultValOfHLLCTy τ) = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at h
    simp [defaultValOfHLLCTy, hllcValHasNoLam, ih₀ h.1, ih₁ h.2]
  | sum _ _ ih₀ _ => simp only [hllcTyHasNoFn, Bool.and_eq_true] at h; exact ih₀ h.1
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at h

theorem lookupMask_cons_eq_of_eq {M : List (Var × ValMask)} {x z : Var}
    (hz : lookupMask M z = .eq) : lookupMask ((x, .eq) :: M) z = .eq := by
  by_cases hx : x = z; (subst hx; simp); simp [lookupMask_cons_ne hx, hz]

theorem holeToExprHLLC_synthLamBody {M : List (Var × ValMask)} {h : Hole} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (he : holeToExprHLLC h = some e) : SynthLamBody M e := by
  induction h generalizing e with
  | id x => injection he with he'; subst he'; exact .var (hc.1 x)
  | abs _ _ => cases he
  | step h₀ δ ih =>
    cases δ <;> simp only [holeToExprHLLC] at he
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; exact .fst (ih he₀)
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; exact .snd (ih he₀)
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
      exact .matchSum 0 0 (ih he₀) (.var (by simp)) .panic
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
      exact .matchSum 0 0 (ih he₀) .panic (.var (by simp))
    · exact ih he
    · exact ih he

theorem holeToExprStateHLLC_synthLamBody {M : List (Var × ValMask)} {Ω : State} {h : Hole} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (he : holeToExprStateHLLC Ω h = some e) : SynthLamBody M e := by
  unfold holeToExprStateHLLC at he
  split at he
  · injection he with he'; subst he'; exact .var (hc.2 _)
  · injection he with he'; subst he'; exact .var (hc.2 _)
  · cases he
  · cases he
  · cases he
  · exact holeToExprHLLC_synthLamBody hc he

theorem TranslateValHLLC.synthLamBody {M : List (Var × ValMask)} {Ω : State} {v : Val} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (htr : TranslateValHLLC Ω v e) : SynthLamBody M e := by
  induction htr with
  | lit _ => exact .val rfl
  | sym σ _ => exact .var (hc.2 σ)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih
  | borrowMut _ _ ih | loanShr _ _ ih | borrowShr _ _ _ ih | borrowRes _ _ _ ih => exact ih
  | bot τ | loanMut _ τ | ignored τ => exact .val (valSynthLams_of_hasNoLam _ (defaultHLLCVal_hasNoLam τ))

theorem HoleOrValToExprHLLC.synthLamBody {M : List (Var × ValMask)} {Ω : State} {h : Hole} {v : Val} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (htr : HoleOrValToExprHLLC Ω h v e) : SynthLamBody M e := by
  cases htr with
  | someHole hs => exact holeToExprStateHLLC_synthLamBody hc hs
  | noneHole _ ht => exact ht.synthLamBody hc

theorem holeUpdateExprHLLC_synthExpr {M : List (Var × ValMask)} {h : Hole} {rhs : HLLC.Expr}
    {x : Var} {e_upd : HLLC.Expr} (hc : MaskEnvClean M) (hrhs : SynthExpr M rhs .eq)
    (hu : holeUpdateExprHLLC h rhs = some (x, e_upd)) :
    (∃ id, x = identToHLLC id) ∧ SynthExpr M e_upd .eq := by
  induction h generalizing rhs x e_upd with
  | id id =>
    simp only [holeUpdateExprHLLC, Option.some.injEq, Prod.mk.injEq] at hu
    exact ⟨⟨id, hu.1.symm⟩, hu.2 ▸ hrhs⟩
  | abs _ _ => cases hu
  | step h₀ δ ih =>
    cases δ <;> simp only [holeUpdateExprHLLC] at hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        have heh := (holeToExprHLLC_synthLamBody hc he).to_synthExpr
        exact ih (.pair hrhs (.snd (heh.mono_mask fun v₀ _ hv => by subst hv; cases v₀ <;> trivial) (.refl .eq))
          (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)) hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        have heh := (holeToExprHLLC_synthLamBody hc he).to_synthExpr
        exact ih (.pair (.fst (heh.mono_mask fun v₀ _ hv => by subst hv; cases v₀ <;> trivial) (.refl .eq)) hrhs
          (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)) hu
    · exact ih (.inl hrhs (fun _ _ h₀ => h₀ ▸ rfl)) hu
    · exact ih (.inr hrhs (fun _ _ h₁ => h₁ ▸ rfl)) hu
    · exact ih hrhs hu
    · exact ih hrhs hu

theorem SynthLamBody.mono_eq {M M' : List (Var × ValMask)} {e : HLLC.Expr}
    (hs : SynthLamBody M e) (hm : ∀ z, lookupMask M z = .eq → lookupMask M' z = .eq) :
    SynthLamBody M' e := by
  induction hs generalizing M' with
  | val hw => exact .val hw
  | var hx => exact .var (hm _ hx)
  | panic => exact .panic
  | unop _ ih => exact .unop (ih hm)
  | binop _ _ iha ihb => exact .binop (iha hm) (ihb hm)
  | pair _ _ iha ihb => exact .pair (iha hm) (ihb hm)
  | fst _ ih => exact .fst (ih hm)
  | snd _ ih => exact .snd (ih hm)
  | inl _ ih => exact .inl (ih hm)
  | inr _ ih => exact .inr (ih hm)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc hm) (iht hm) (ihf hm)
  | letIn j _ _ iha ihb =>
    exact .letIn j (iha hm) (ihb fun z hz => by
      by_cases h : tmpVar j = z; (subst h; simp); (rw [lookupMask_cons_ne h] at hz ⊢; exact hm z hz))
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    exact .matchSum j₀ j₁ (ihs hm)
      (ihl fun z hz => by by_cases h : tmpVar j₀ = z; (subst h; simp); (rw [lookupMask_cons_ne h] at hz ⊢; exact hm z hz))
      (ihr fun z hz => by by_cases h : tmpVar j₁ = z; (subst h; simp); (rw [lookupMask_cons_ne h] at hz ⊢; exact hm z hz))
  | appBack a _ iha => exact .appBack a (iha hm)

theorem SynthLamBody.mkTupleExpr {M : List (Var × ValMask)} {es : List HLLC.Expr}
    (h : ∀ e ∈ es, SynthLamBody M e) : SynthLamBody M (mkTupleExpr es) := by
  induction es with
  | nil => exact .val rfl
  | cons e rest ih =>
    cases rest with
    | nil => exact h e List.mem_cons_self
    | cons _ _ => exact .pair (h e List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem SynthLamBody.lookupLoanExpr {M : List (Var × ValMask)}
    {table : List ((Loan × HLLC.Ty) × HLLC.Expr)} {p : Loan × HLLC.Ty}
    (ht : ∀ q e, (q, e) ∈ table → SynthLamBody M e) (hnf : hllcTyHasNoFn p.2 = Bool.true) :
    SynthLamBody M (lookupLoanExpr table p) := by
  unfold _root_.LeanDev.LLBCSharp.lookupLoanExpr
  induction table with
  | nil => exact .val (valSynthLams_of_hasNoLam _ (defaultValOfHLLCTy_hasNoLam hnf))
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩; simp only [List.findSome?_cons]
    by_cases hqp : (q == p) = Bool.true
    · simp only [hqp, ↓reduceIte]; exact ht q e List.mem_cons_self
    · simp only [Bool.not_eq_true] at hqp; simp only [hqp, Bool.false_eq_true, ↓reduceIte]
      exact ih fun q' e' hm => ht q' e' (List.mem_cons_of_mem _ hm)

def MaskRefines (m₁ m₀ : ValMask) : Prop :=
  m₁ = m₀ ∨ (m₀ = .any ∧ m₁ = .eq)

theorem MaskRefines.sub {m₁ m₀ : ValMask} (h : MaskRefines m₁ m₀) : m₁.Sub m₀ := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact .refl _
  · exact .any _

theorem MaskRefines.eq_of_eq {m₁ : ValMask} (h : MaskRefines m₁ .eq) : m₁ = .eq := by
  rcases h with rfl | ⟨hc, _⟩; rfl; cases hc

def EnvMaskClean (M : List (Var × ValMask)) : Prop :=
  ∀ x, (∀ j, x ≠ tmpVar j) → MaskRefines (lookupMask M x) (defaultVarMask x)

theorem EnvMaskClean.nil : EnvMaskClean [] := fun _ _ => .inl rfl

theorem EnvMaskClean.toMaskEnvClean {M : List (Var × ValMask)} (hc : EnvMaskClean M) : MaskEnvClean M :=
  ⟨fun id => (by simpa using hc (identToHLLC id) (identToHLLC_ne_tmpVar id) : MaskRefines _ .eq).eq_of_eq,
   fun σ => (by simpa using hc (symVar σ) (symVar_ne_tmpVar σ) : MaskRefines _ .eq).eq_of_eq⟩

theorem EnvMaskClean.cons_eq {M : List (Var × ValMask)} (hc : EnvMaskClean M) (y : Var) :
    EnvMaskClean ((y, .eq) :: M) := fun x hx => by
  by_cases h : y = x
  · subst h; rw [lookupMask_cons_self]; unfold defaultVarMask; split
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  · rw [lookupMask_cons_ne h]; exact hc x hx

theorem EnvMaskClean.cons_backVar {M : List (Var × ValMask)} (hc : EnvMaskClean M) (a : AbsId) :
    EnvMaskClean ((backVar a, .any) :: M) := fun x hx => by
  by_cases h : backVar a = x
  · subst h; simp [MaskRefines]
  · rw [lookupMask_cons_ne h]; exact hc x hx

theorem EnvMaskClean.cons_tmpVar {M : List (Var × ValMask)} (hc : EnvMaskClean M) (j : Nat) (m : ValMask) :
    EnvMaskClean ((tmpVar j, m) :: M) := fun x hx => by
  rw [lookupMask_cons_ne (hx j).symm]; exact hc x hx

theorem SynthLamBody.letTuple_tmpVars (js : List Nat) :
    ∀ {M : List (Var × ValMask)} {e_tup body : HLLC.Expr} (tmpBase : Nat),
      SynthLamBody M e_tup →
      (∀ M', (∀ z, lookupMask M z = .eq → lookupMask M' z = .eq) →
        (∀ j ∈ js, lookupMask M' (tmpVar j) = .eq) → SynthLamBody M' body) →
      SynthLamBody M (letTuple (js.map tmpVar) e_tup body tmpBase) := by
  induction js with
  | nil =>
    intro M e_tup body tmpBase he hb
    exact .letIn tmpBase he (hb _ (fun _ hz => lookupMask_cons_eq_of_eq hz) nofun)
  | cons j rest ih =>
    intro M e_tup body tmpBase he hb
    cases rest with
    | nil =>
      exact .letIn j he (hb _ (fun _ hz => lookupMask_cons_eq_of_eq hz)
        fun j' hj' => by rcases List.mem_singleton.mp hj' with rfl; simp)
    | cons j₁ rs =>
      refine .letIn tmpBase he (.letIn j (.fst (.var (by simp))) (ih (tmpBase + 1)
        (.snd (.var (lookupMask_cons_eq_of_eq (by simp)))) fun M' hm' hj' => hb M'
          (fun z hz => hm' z (lookupMask_cons_eq_of_eq (lookupMask_cons_eq_of_eq hz)))
          fun k hk => ?_))
      rcases List.mem_cons.mp hk with rfl | htl
      · exact hm' _ (by simp)
      · exact hj' k htl

theorem SynthExpr.letTuple_eq (xs : List Var) :
    ∀ {M : List (Var × ValMask)} {e_tup body : HLLC.Expr} {m : ValMask} (tmpBase : Nat),
      EnvMaskClean M → SynthExpr M e_tup .eq →
      (∀ M', EnvMaskClean M' → SynthExpr M' body m) →
      SynthExpr M (letTuple xs e_tup body tmpBase) m := by
  induction xs with
  | nil => intro _ _ _ _ _ hc he hb; exact .letIn he (hb _ (hc.cons_eq _))
  | cons x rest ih =>
    intro M e_tup body m tmpBase hc he hb
    cases rest with
    | nil => exact .letIn he (hb _ (hc.cons_eq _))
    | cons r rs =>
      have hfst : SynthExpr ((tmpVar tmpBase, .eq) :: M) (.fst (.var (tmpVar tmpBase))) .eq :=
        .fst (.var (by simp; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial)) (.refl .eq)
      have hsnd : SynthExpr ((x, .eq) :: (tmpVar tmpBase, .eq) :: M) (.snd (.var (tmpVar tmpBase))) .eq :=
        .snd (.var (by rw [lookupMask_cons_eq_of_eq (by simp)]; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial))
          (.refl .eq)
      exact .letIn he (.letIn hfst (ih (tmpBase + 1) ((hc.cons_eq _).cons_eq _) hsnd hb))

theorem BindShrReleasesHLLC.synthExpr {M : List (Var × ValMask)} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k e : HLLC.Expr} {m : ValMask}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k e) (hc : EnvMaskClean M)
    (hk : ∀ M', EnvMaskClean M' → SynthExpr M' k m) : SynthExpr M e m := by
  induction hshr generalizing M with
  | nil _ => exact hk M hc
  | cons he _ ih => exact .letIn (he.synthLamBody hc.toMaskEnvClean).to_synthExpr (ih (hc.cons_eq _) hk)

theorem SynthLamBody.congr_maskRefines {M₀ M₁ : List (Var × ValMask)} {e : HLLC.Expr}
    (hs : SynthLamBody M₀ e)
    (hm : ∀ x, e.hasVar x = Bool.true → MaskRefines (lookupMask M₁ x) (lookupMask M₀ x)) :
    SynthLamBody M₁ e := by
  induction hs generalizing M₁ with
  | val hw => exact .val hw
  | var hx => exact .var (hx ▸ hm _ (by simp [HLLC.Expr.hasVar])).eq_of_eq
  | panic => exact .panic
  | unop _ ih => exact .unop (ih hm)
  | binop _ _ iha ihb =>
    exact .binop (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihb fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
  | pair _ _ iha ihb =>
    exact .pair (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihb fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
  | fst _ ih => exact .fst (ih hm)
  | snd _ ih => exact .snd (ih hm)
  | inl _ ih => exact .inl (ih hm)
  | inr _ ih => exact .inr (ih hm)
  | ite _ _ _ ihc iht ihf =>
    exact .ite (ihc fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (iht fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihf fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
  | letIn j _ _ iha ihb =>
    refine .letIn j (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) (ihb fun x hx => ?_)
    by_cases h : tmpVar j = x; (subst h; simp [MaskRefines])
    rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    refine .matchSum j₀ j₁ (ihs fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihl fun x hx => ?_) (ihr fun x hx => ?_)
    · by_cases h : tmpVar j₀ = x; (subst h; simp [MaskRefines])
      rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])
    · by_cases h : tmpVar j₁ = x; (subst h; simp [MaskRefines])
      rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])
  | appBack a _ iha => exact .appBack a (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))

mutual
  theorem SynthExpr.congr_maskRefines :
      ∀ {M₀ M₁ : List (Var × ValMask)} {e : HLLC.Expr} {m : ValMask},
        SynthExpr M₀ e m →
        (∀ x, e.hasVar x = Bool.true → MaskRefines (lookupMask M₁ x) (lookupMask M₀ x)) →
        SynthExpr M₁ e m
    | _, _, .val _, _, .val hv hmh, _ => .val hv hmh
    | _, _, .var _, _, .var hsub, hm => .var ((hm _ (by simp [HLLC.Expr.hasVar])).sub.trans hsub)
    | _, _, .panic, _, .panic, _ => .panic
    | _, _, .unop _ _, _, .unop he hsub, hm => .unop (he.congr_maskRefines hm) hsub
    | _, _, .binop _ _ _, _, .binop ha hb hsub, hm =>
      .binop (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) hsub
    | _, _, .pair _ _, _, .pair ha hb hsub, hm =>
      .pair (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) hsub
    | _, _, .fst _, _, .fst he hsub, hm => .fst (he.congr_maskRefines hm) hsub
    | _, _, .snd _, _, .snd he hsub, hm => .snd (he.congr_maskRefines hm) hsub
    | _, _, .inl _, _, .inl he hsub, hm => .inl (he.congr_maskRefines hm) hsub
    | _, _, .inr _, _, .inr he hsub, hm => .inr (he.congr_maskRefines hm) hsub
    | _, _, .ite _ _ _, _, .ite hc ht hf, hm =>
      .ite (hc.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (ht.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hf.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
    | _, _, .letIn y _ _, _, .letIn ha hb, hm =>
      .letIn (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => by
          by_cases h : y = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
    | _, _, .matchSum _ x₀ _ x₁ _, _, .matchSum hsc hl hr, hm =>
      .matchSum (hsc.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hl.congr_maskRefines fun x hx => by
          by_cases h : x₀ = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
        (hr.congr_maskRefines fun x hx => by
          by_cases h : x₁ = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
    | _, _, .loop _ y _, _, .loop hi hb, hm =>
      .loop (hi.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => by
          by_cases h : y = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
    | _, _, .app _ _, _, .app hf ha hsub, hm =>
      .app (hf.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) hsub
    | _, _, .lam _ _, _, @SynthExpr.lam _ idx _ _ hb hsub, hm =>
      .lam (hb.congr_maskRefines fun x hx => by
        by_cases h : tmpVar idx = x; (subst h; simp [MaskRefines])
        rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])) hsub
    | _, _, .call _ _, _, .call ha hsub, hm => .call (ha.congr_maskRefines hm) hsub

  theorem SynthExprArgs.congr_maskRefines :
      ∀ {M₀ M₁ : List (Var × ValMask)} {es : List HLLC.Expr},
        SynthExprArgs M₀ es →
        (∀ x, HLLC.Expr.hasVarList x es = Bool.true → MaskRefines (lookupMask M₁ x) (lookupMask M₀ x)) →
        SynthExprArgs M₁ es
    | _, _, [], .nil, _ => .nil
    | _, _, _ :: _, .cons he hes, hm =>
      .cons (he.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVarList, hx]))
        (hes.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVarList, hx]))
end

theorem SynthCont.lift {k : HLLC.Expr} (hk : SynthCont k) {M : List (Var × ValMask)}
    (hc : EnvMaskClean M) : SynthExpr M k .any :=
  hk.synth.congr_maskRefines fun x hx => hc x fun j hj => by subst hj; rw [hk.no_tmp j] at hx; cases hx

private theorem activeLoansMutTyped_hasNoFn (v : Val) :
    ∀ p ∈ v.activeLoansMutTyped, hllcTyHasNoFn p.2 = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => nofun
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with h₀ | h₁; exact ih₀ p h₀; exact ih₁ p h₁
  | loanMut _ τ => intro p hp; rcases List.mem_singleton.mp hp with rfl; exact eraseTySharp_hasNoFn τ

theorem holeToExprHLLC_noTmpVars {h : Hole} {e : HLLC.Expr}
    (he : holeToExprHLLC h = some e) : ExprNoTmpVars e := by
  induction h generalizing e with
  | id x => injection he with he'; subst he'; intro j; simp [HLLC.Expr.hasVar, identToHLLC_ne_tmpVar x j]
  | abs _ _ => cases he
  | step h₀ δ ih =>
    cases δ <;> simp only [holeToExprHLLC] at he
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j; exact ih he₀ j
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j; exact ih he₀ j
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j
      by_cases hj : tmpVar 0 = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, ih he₀ j]
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j
      by_cases hj : tmpVar 0 = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, ih he₀ j]
    · exact ih he
    · exact ih he

theorem holeToExprStateHLLC_noTmpVars {Ω : State} {h : Hole} {e : HLLC.Expr}
    (he : holeToExprStateHLLC Ω h = some e) : ExprNoTmpVars e := by
  unfold holeToExprStateHLLC at he; split at he
  · injection he with he'; subst he'; intro j; simp [HLLC.Expr.hasVar, symVar_ne_tmpVar _ j]
  · injection he with he'; subst he'; intro j; simp [HLLC.Expr.hasVar, symVar_ne_tmpVar _ j]
  · cases he
  · cases he
  · cases he
  · exact holeToExprHLLC_noTmpVars he

theorem TranslateValHLLC.noTmpVars {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) : ExprNoTmpVars e := by
  induction htr with
  | lit _ | bot _ | loanMut _ _ | ignored _ => intro _; rfl
  | sym σ _ => intro j; simp [HLLC.Expr.hasVar, symVar_ne_tmpVar σ j]
  | pair _ _ ih₀ ih₁ => intro j; simp [HLLC.Expr.hasVar, ih₀ j, ih₁ j]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih
  | borrowShr _ _ _ ih | borrowRes _ _ _ ih => exact ih

theorem holeUpdateExprHLLC_noTmpVars {h : Hole} {rhs : HLLC.Expr} {x : Var} {e_upd : HLLC.Expr}
    (hrhs : ExprNoTmpVars rhs) (hu : holeUpdateExprHLLC h rhs = some (x, e_upd)) :
    ExprNoTmpVars e_upd := by
  induction h generalizing rhs x e_upd with
  | id _ => simp only [holeUpdateExprHLLC, Option.some.injEq, Prod.mk.injEq] at hu; exact hu.2 ▸ hrhs
  | abs _ _ => cases hu
  | step h₀ δ ih =>
    cases δ <;> simp only [holeUpdateExprHLLC] at hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        exact ih (fun j => by simp [HLLC.Expr.hasVar, hrhs j, holeToExprHLLC_noTmpVars he j]) hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        exact ih (fun j => by simp [HLLC.Expr.hasVar, holeToExprHLLC_noTmpVars he j, hrhs j]) hu
    · exact ih (rhs := .inl rhs) (fun j => hrhs j) hu
    · exact ih (rhs := .inr rhs) (fun j => hrhs j) hu
    · exact ih hrhs hu
    · exact ih hrhs hu

theorem letTuple_hasVar_false (xs : List Var) :
    ∀ (e_tup body : HLLC.Expr) (tmpBase : Nat) {z : Var},
      e_tup.hasVar z = Bool.false → (z ∈ xs ∨ body.hasVar z = Bool.false) →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false := by
  induction xs with
  | nil =>
    intro e_tup body tmpBase z he hb; dsimp [letTuple]
    by_cases ht : tmpVar tmpBase = z; (subst ht; simp [HLLC.Expr.hasVar, he])
    rcases hb with hm | hb'; cases hm; simp [HLLC.Expr.hasVar, he, hb']
  | cons x rest ih =>
    intro e_tup body tmpBase z he hb
    cases rest with
    | nil =>
      dsimp [letTuple]
      by_cases hx : x = z; (subst hx; simp [HLLC.Expr.hasVar, he])
      rcases hb with hm | hb'
      · exact False.elim (hx (List.mem_singleton.mp hm).symm)
      · simp [HLLC.Expr.hasVar, he, hb']
    | cons x₁ rx =>
      dsimp [letTuple]
      by_cases ht : tmpVar tmpBase = z; (subst ht; simp [HLLC.Expr.hasVar, he])
      by_cases hx : x = z; (subst hx; simp [HLLC.Expr.hasVar, ht, he])
      have hb' : z ∈ x₁ :: rx ∨ body.hasVar z = Bool.false := by
        rcases hb with hm | h
        · rcases List.mem_cons.mp hm with rfl | htl; exact False.elim (hx rfl); exact .inl htl
        · exact .inr h
      have hi := ih (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1) (by simp [HLLC.Expr.hasVar, ht]) hb'
      simp [HLLC.Expr.hasVar, ht, he, hi]

end LeanDev.LLBCSharp
