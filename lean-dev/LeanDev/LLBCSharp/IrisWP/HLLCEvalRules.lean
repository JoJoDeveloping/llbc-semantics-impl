import LeanDev.LLBCSharp.IrisWP.HLLCHelpers

/-!
# HLLC Iris Weakest-Precondition Evaluation Rules (`HLLCEvalRules`)

Equational and structural `HLLC.Iris.wp` lemmas (without `StepEval`) for:
1. `TranslateValHLLC`, `EvalVal` / `EvalValDefault` / `EvalValWithPrev`,
   `holeToExprHLLC`, `holeToExprStateHLLC`, and `HoleOrValToExprHLLC`.
2. `translatePlace`, `translatePlaceUpdate`, `translateOperand`, and `translateRval`.
3. `applyReorgExpandPair`, `BindShrReleasesHLLC`, `buildCallExpr`, and
   `applyCallSymbolicHLLC`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.HLLC
open LeanDev.HLLC.Iris

/-! ## 1. Pure Hygiene & `EvalVal` Helpers -/

theorem TranslateValHLLC_hasVar_false_of_ne_symVar {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) {y : Var} (hy : ∀ σ : SymId, y ≠ symVar σ) :
    e.hasVar y = Bool.false := by
  induction htr with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | sym σ _ => exact beq_false_of_ne (hy σ).symm
  | pair _ _ ih₀ ih₁ => simp only [HLLC.Expr.hasVar, ih₀, ih₁, Bool.or_self]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih
  | borrowShr _ _ _ ih | borrowRes _ _ _ ih => exact ih

theorem TranslateValHLLC_hasVar_tmpVar_false {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) (idx : Nat) :
    e.hasVar (tmpVar idx) = Bool.false :=
  TranslateValHLLC_hasVar_false_of_ne_symVar htr fun σ => (symVar_ne_tmpVar σ idx).symm

theorem TranslateValHLLC_hasVar_anonVar_false {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) (u : Unnamed) :
    e.hasVar (anonVar u) = Bool.false :=
  TranslateValHLLC_hasVar_false_of_ne_symVar htr fun σ => (anonVar_ne_symVar u σ)

theorem TranslateValHLLC_hasVar_progVar_false {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) (x : LLBC.Var) :
    e.hasVar (progVar x) = Bool.false :=
  TranslateValHLLC_hasVar_false_of_ne_symVar htr fun σ => (progVar_ne_symVar x σ)

theorem TranslateValHLLC_hasVar_backVar_false {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) (b : AbsId) :
    e.hasVar (backVar b) = Bool.false :=
  TranslateValHLLC_hasVar_false_of_ne_symVar htr fun σ => (symVar_ne_backVar σ b).symm

theorem hasVar_tmpVar_translatePlace (Ω : State) (p : Place) (idx : Nat) :
    (translatePlace Ω p).hasVar (tmpVar idx) = Bool.false := by
  induction p with
  | var x _ => exact beq_false_of_ne (progVar_ne_tmpVar x idx)
  | deref _ ih => exact ih
  | proj p δ ih =>
    have hml : (HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0)
        .panic).hasVar (tmpVar idx) = Bool.false := by
      by_cases h0 : tmpVar 0 = tmpVar idx
      · rw [← h0] at ih ⊢; simp [HLLC.Expr.hasVar, ih]
      · simp [HLLC.Expr.hasVar, ih, beq_false_of_ne h0]
    have hmr : (HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0)
        (.var (tmpVar 0))).hasVar (tmpVar idx) = Bool.false := by
      by_cases h0 : tmpVar 0 = tmpVar idx
      · rw [← h0] at ih ⊢; simp [HLLC.Expr.hasVar, ih]
      · simp [HLLC.Expr.hasVar, ih, beq_false_of_ne h0]
    cases δ with
    | fst | snd => exact ih
    | left =>
      dsimp only [translatePlace]
      split
      · split
        · exact beq_false_of_ne (symVar_ne_tmpVar _ idx)
        · exact hml
      · exact hml
    | right =>
      dsimp only [translatePlace]
      split
      · split
        · exact beq_false_of_ne (symVar_ne_tmpVar _ idx)
        · exact hmr
      · exact hmr

theorem hasVar_tmpVar_translatePlaceUpdate (Ω : State) (p : Place) {e : HLLC.Expr} {idx : Nat}
    (he : e.hasVar (tmpVar idx) = Bool.false) :
    (translatePlaceUpdate Ω p e).hasVar (tmpVar idx) = Bool.false := by
  induction p generalizing e with
  | var _ _ => exact he
  | deref _ ih => exact ih he
  | proj q δ ih =>
    cases δ <;> refine ih ?_ <;>
      simp [HLLC.Expr.hasVar, he, hasVar_tmpVar_translatePlace Ω q idx]

theorem hasVar_anonVar_translatePlace (Ω : State) (p : Place) (u : Unnamed) :
    (translatePlace Ω p).hasVar (anonVar u) = Bool.false := by
  have hta : (tmpVar 0 == anonVar u) = Bool.false := beq_false_of_ne (anonVar_ne_tmpVar u 0).symm
  induction p with
  | var x _ => exact beq_false_of_ne (progVar_ne_anonVar x u)
  | deref _ ih => exact ih
  | proj p δ ih =>
    have hml : (HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0)
        .panic).hasVar (anonVar u) = Bool.false := by
      simp [HLLC.Expr.hasVar, ih, hta]
    have hmr : (HLLC.Expr.matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0)
        (.var (tmpVar 0))).hasVar (anonVar u) = Bool.false := by
      simp [HLLC.Expr.hasVar, ih, hta]
    cases δ with
    | fst | snd => exact ih
    | left =>
      dsimp only [translatePlace]
      split
      · split
        · exact beq_false_of_ne (anonVar_ne_symVar u _).symm
        · exact hml
      · exact hml
    | right =>
      dsimp only [translatePlace]
      split
      · split
        · exact beq_false_of_ne (anonVar_ne_symVar u _).symm
        · exact hmr
      · exact hmr

theorem hasVar_tmpVar_translateOperand (Ω : State) (op : Operand) (idx : Nat) :
    (translateOperand Ω op).hasVar (tmpVar idx) = Bool.false := by
  induction op with
  | move p | copy p => exact hasVar_tmpVar_translatePlace Ω p idx
  | lit l => cases l <;> rfl
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp only [translateOperand, HLLC.Expr.hasVar, ih₀, ih₁, Bool.or_self]

theorem hasVar_anonVar_translateOperand (Ω : State) (op : Operand) (u : Unnamed) :
    (translateOperand Ω op).hasVar (anonVar u) = Bool.false := by
  induction op with
  | move p | copy p => exact hasVar_anonVar_translatePlace Ω p u
  | lit l => cases l <;> rfl
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp only [translateOperand, HLLC.Expr.hasVar, ih₀, ih₁, Bool.or_self]

private theorem eq_some_of_pairHLLCOpt {a b : Option HLLC.Val} {w : HLLC.Val}
    (h : pairHLLCOpt a b = some w) : (∃ va, a = some va) ∧ (∃ vb, b = some vb) := by
  cases ha : a <;> cases hb : b <;> simp [pairHLLCOpt, ha, hb] at h
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem eq_some_of_map_some {α β : Type} {f : α → β} {a : Option α} {w : β}
    (h : a.map f = some w) : ∃ va, a = some va := by
  cases ha : a <;> simp [ha] at h
  exact ⟨_, rfl⟩

theorem EvalVal.toEvalValDefault {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (hev : EvalVal Ω ρ v (some hv)) :
    EvalValDefault Ω ρ v (some hv) := by
  suffices h : ∀ hv?, EvalVal Ω ρ v hv? → ∀ w, hv? = some w → EvalValDefault Ω ρ v hv? from
    h (some hv) hev hv rfl
  clear hev
  intro hv? hev w hopt
  induction hev generalizing w with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    rcases eq_some_of_pairHLLCOpt hopt with ⟨⟨va, rfl⟩, ⟨vb, rfl⟩⟩
    exact .pair (ih₀ va rfl) (ih₁ vb rfl)
  | left τ _ ih =>
    rcases eq_some_of_map_some hopt with ⟨va, rfl⟩
    exact .left τ (ih va rfl)
  | right τ _ ih =>
    rcases eq_some_of_map_some hopt with ⟨va, rfl⟩
    exact .right τ (ih va rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih w hopt)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih w hopt)
  | borrowShr τ hfind _ ih => exact .borrowShr τ hfind (ih w hopt)
  | borrowRes τ hfind _ ih => exact .borrowRes τ hfind (ih w hopt)
  | bot _ | loanMut _ _ | ignored _ => cases hopt

theorem EvalVal.toEvalValWithPrev {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (hev : EvalVal Ω ρ v (some hv)) (prev? : Option HLLC.Val) :
    EvalValWithPrev Ω ρ v prev? (some hv) := by
  suffices h : ∀ hv?, EvalVal Ω ρ v hv? →
      ∀ prev? w, hv? = some w → EvalValWithPrev Ω ρ v prev? hv? from
    h (some hv) hev prev? hv rfl
  clear hev
  intro hv? hev prev? w hopt
  induction hev generalizing prev? w with
  | lit l => exact .lit l prev?
  | rawPtr bi off τ => exact .rawPtr bi off τ prev?
  | sym σ τ => exact .sym σ τ prev?
  | pair _ _ ih₀ ih₁ =>
    rcases eq_some_of_pairHLLCOpt hopt with ⟨⟨va, rfl⟩, ⟨vb, rfl⟩⟩
    exact .pair (ih₀ (fstHLLCOpt prev?) va rfl) (ih₁ (sndHLLCOpt prev?) vb rfl)
  | left τ _ ih =>
    rcases eq_some_of_map_some hopt with ⟨va, rfl⟩
    exact .left τ (ih (inlPrevHLLCOpt prev?) va rfl)
  | right τ _ ih =>
    rcases eq_some_of_map_some hopt with ⟨va, rfl⟩
    exact .right τ (ih (inrPrevHLLCOpt prev?) va rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih prev? w hopt)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih prev? w hopt)
  | borrowShr τ hfind hw _ => exact .borrowShr τ prev? hfind hw
  | borrowRes τ hfind hw _ => exact .borrowRes τ prev? hfind hw
  | bot _ | loanMut _ _ | ignored _ => cases hopt

theorem lookup?_symVar_of_evalValWithPrev_stripLoans_sym {Ω : State} {ρ : HLLCEnv} {w : Val}
    {prev? hv? : Option HLLC.Val} {σ : SymId} {τ : Ty}
    (hstrip : w.stripLoans = .sym σ τ) (hev : EvalValWithPrev Ω ρ w prev? hv?) :
    ρ.lookup? (symVar σ) = hv? := by
  induction w with
  | loanShr _ _ ih =>
    simp only [Val.stripLoans] at hstrip
    cases hev with
    | loanShr _ hsub => exact ih hstrip hsub
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩
    cases hev; rfl
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.stripLoans] at hstrip

theorem lookup?_symVar_of_evalValWithPrev_stripLoans_borrowMut_sym {Ω : State} {ρ : HLLCEnv}
    {w : Val} {prev? hv? : Option HLLC.Val} {ℓ : Loan} {σ : SymId} {τ : Ty}
    (hstrip : w.stripLoans = .borrowMut ℓ (.sym σ τ)) (hev : EvalValWithPrev Ω ρ w prev? hv?) :
    ρ.lookup? (symVar σ) = hv? := by
  induction w with
  | loanShr _ _ ih =>
    simp only [Val.stripLoans] at hstrip
    cases hev with
    | loanShr _ hsub => exact ih hstrip hsub
  | borrowMut ℓ' v =>
    simp only [Val.stripLoans, Val.borrowMut.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩
    cases hev with
    | borrowMut _ hsub => cases hsub; rfl
  | lit _ | rawPtr _ _ _ | sym _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.stripLoans] at hstrip

theorem lookup?_symVar_of_evalVal_stripLoans_sym {Ω : State} {ρ : HLLCEnv} {w : Val}
    {hv? : Option HLLC.Val} {σ : SymId} {τ : Ty}
    (hstrip : w.stripLoans = .sym σ τ) (hev : EvalVal Ω ρ w hv?) :
    ρ.lookup? (symVar σ) = hv? := by
  induction w with
  | loanShr _ _ ih =>
    simp only [Val.stripLoans] at hstrip
    cases hev with
    | loanShr _ hsub => exact ih hstrip hsub
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩
    cases hev; rfl
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.stripLoans] at hstrip

/-! ## 2. Value & Hole Translation `wp` Rules -/

theorem wp_substMany_translateValDefault {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {v : Val} {e : HLLC.Expr}
    {hv : HLLC.Val} (htr : TranslateValHLLC Ω v e) (hev : EvalValDefault Ω ρ v (some hv))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) := by
  suffices h : ∀ hv?, EvalValDefault Ω ρ v hv? → ∀ hv Φ, hv? = some hv →
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) from
    h (some hv) hev hv Φ rfl
  clear hev hv Φ
  induction htr with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    intro hv? hev hv Φ hopt; cases hev; cases hopt; simp only [substMany_val, wpWith_val]
  | sym σ _ =>
    intro hv? hev hv Φ hopt
    cases hev
    simp only [substMany_var_of_lookup?_some hopt, wpWith_val]
  | pair _ _ ih₀ ih₁ =>
    intro hv? hev hv Φ hopt
    cases hev with
    | pair hev₀ hev₁ =>
      rcases eq_some_of_pairHLLCOpt hopt with ⟨⟨va, hva⟩, ⟨vb, hvb⟩⟩
      have hpair : hv = .pair va vb := by simp_all [pairHLLCOpt]
      subst hpair
      simp only [substMany_pair, wpWith_pair]
      rw [ih₀ _ hev₀ va _ hva, bindVal_val, ih₁ _ hev₁ vb _ hvb, bindVal_val,
        fupd_idem_eq, fupd_idem_eq]
  | left _ _ ih =>
    intro hv? hev hv Φ hopt
    cases hev with
    | left _ hev_sub =>
      rcases eq_some_of_map_some hopt with ⟨va, hva⟩
      have hinl : hv = .inl va := by simp_all
      subst hinl
      simp only [substMany_inl, wpWith_inl]
      rw [ih _ hev_sub va _ hva, bindVal_val, fupd_idem_eq]
  | right _ _ ih =>
    intro hv? hev hv Φ hopt
    cases hev with
    | right _ hev_sub =>
      rcases eq_some_of_map_some hopt with ⟨va, hva⟩
      have hinr : hv = .inr va := by simp_all
      subst hinr
      simp only [substMany_inr, wpWith_inr]
      rw [ih _ hev_sub va _ hva, bindVal_val, fupd_idem_eq]
  | borrowMut _ _ ih =>
    intro hv? hev hv Φ hopt
    cases hev with | borrowMut _ hev_sub => exact ih hv? hev_sub hv Φ hopt
  | loanShr _ _ ih =>
    intro hv? hev hv Φ hopt
    cases hev with | loanShr _ hev_sub => exact ih hv? hev_sub hv Φ hopt
  | borrowShr _ hfind_tr _ ih =>
    intro hv? hev hv Φ hopt
    cases hev with
    | borrowShr _ hfind_ev hev_w =>
      rw [hfind_tr] at hfind_ev; cases hfind_ev; exact ih hv? hev_w hv Φ hopt
  | borrowRes _ hfind_tr _ ih =>
    intro hv? hev hv Φ hopt
    cases hev with
    | borrowRes _ hfind_ev hev_w =>
      rw [hfind_tr] at hfind_ev; cases hfind_ev; exact ih hv? hev_w hv Φ hopt

theorem wp_substMany_translateVal {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {v : Val} {e : HLLC.Expr}
    {hv : HLLC.Val} (htr : TranslateValHLLC Ω v e) (hev : EvalVal Ω ρ v (some hv))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) :=
  wp_substMany_translateValDefault htr (EvalVal.toEvalValDefault hev) Φ

theorem wp_substMany_unwrapInl {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv} {e : HLLC.Expr} {hv : HLLC.Val}
    (he : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.inl hv))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((HLLC.Expr.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  have hnone : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none := by
    simp [HLLCEnv.lookup?_erase]
  simp only [substMany_matchSum, substMany_var_of_lookup?_none hnone, substMany_panic]
  rw [wpWith_matchSum, he, bindVal_val]
  simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte, wpWith_val, fupd_idem_eq]

theorem wp_substMany_unwrapInr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv} {e : HLLC.Expr} {hv : HLLC.Val}
    (he : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val (.inr hv))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((HLLC.Expr.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  have hnone : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none := by
    simp [HLLCEnv.lookup?_erase]
  simp only [substMany_matchSum, substMany_var_of_lookup?_none hnone, substMany_panic]
  rw [wpWith_matchSum, he, bindVal_val]
  simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte, wpWith_val, fupd_idem_eq]

theorem wp_substMany_holeToExprHLLC {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {ρ : HLLCEnv} {h : Hole} {e : HLLC.Expr} {hv : HLLC.Val}
    (htr : holeToExprHLLC h = some e) (hep : evalHolePrev? ρ h = some hv)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) := by
  induction h generalizing e hv Φ with
  | id x =>
    simp only [holeToExprHLLC, Option.some.injEq] at htr
    subst htr
    simp only [evalHolePrev?] at hep
    simp only [substMany_var_of_lookup?_some hep, wpWith_val]
  | abs _ _ => simp [holeToExprHLLC] at htr
  | step h δ ih =>
    cases δ with
    | fst =>
      change (holeToExprHLLC h).map HLLC.Expr.fst = some e at htr
      rcases eq_some_of_map_some htr with ⟨e', he'⟩
      simp only [he', Option.map_some, Option.some.injEq] at htr; subst htr
      change fstHLLCOpt (evalHolePrev? ρ h) = some hv at hep
      cases hprev : evalHolePrev? ρ h with
      | none => simp [fstHLLCOpt, hprev] at hep
      | some w =>
        cases w with
        | pair va vb =>
          simp only [hprev, fstHLLCOpt, Option.some.injEq] at hep; subst hep
          simp only [substMany_fst, wpWith_fst]
          rw [ih he' hprev, bindVal_val, fupd_idem_eq]
        | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp [fstHLLCOpt, hprev] at hep
    | snd =>
      change (holeToExprHLLC h).map HLLC.Expr.snd = some e at htr
      rcases eq_some_of_map_some htr with ⟨e', he'⟩
      simp only [he', Option.map_some, Option.some.injEq] at htr; subst htr
      change sndHLLCOpt (evalHolePrev? ρ h) = some hv at hep
      cases hprev : evalHolePrev? ρ h with
      | none => simp [sndHLLCOpt, hprev] at hep
      | some w =>
        cases w with
        | pair va vb =>
          simp only [hprev, sndHLLCOpt, Option.some.injEq] at hep; subst hep
          simp only [substMany_snd, wpWith_snd]
          rw [ih he' hprev, bindVal_val, fupd_idem_eq]
        | lit _ | rawPtr _ _ | inl _ | inr _ | lam _ _ => simp [sndHLLCOpt, hprev] at hep
    | left =>
      change (holeToExprHLLC h).map
          (fun e' => .matchSum e' (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic) = some e at htr
      rcases eq_some_of_map_some htr with ⟨e', he'⟩
      simp only [he', Option.map_some, Option.some.injEq] at htr; subst htr
      change inlPrevHLLCOpt (evalHolePrev? ρ h) = some hv at hep
      cases hprev : evalHolePrev? ρ h with
      | none => simp [inlPrevHLLCOpt, hprev] at hep
      | some w =>
        cases w with
        | inl va =>
          simp only [hprev, inlPrevHLLCOpt, Option.some.injEq] at hep; subst hep
          exact wp_substMany_unwrapInl (fun Ψ => ih he' hprev Ψ) Φ
        | lit _ | rawPtr _ _ | pair _ _ | inr _ | lam _ _ => simp [inlPrevHLLCOpt, hprev] at hep
    | right =>
      change (holeToExprHLLC h).map
          (fun e' => .matchSum e' (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))) = some e at htr
      rcases eq_some_of_map_some htr with ⟨e', he'⟩
      simp only [he', Option.map_some, Option.some.injEq] at htr; subst htr
      change inrPrevHLLCOpt (evalHolePrev? ρ h) = some hv at hep
      cases hprev : evalHolePrev? ρ h with
      | none => simp [inrPrevHLLCOpt, hprev] at hep
      | some w =>
        cases w with
        | inr vb =>
          simp only [hprev, inrPrevHLLCOpt, Option.some.injEq] at hep; subst hep
          exact wp_substMany_unwrapInr (fun Ψ => ih he' hprev Ψ) Φ
        | lit _ | rawPtr _ _ | pair _ _ | inl _ | lam _ _ => simp [inrPrevHLLCOpt, hprev] at hep
    | borrowMut | loanShr => exact ih htr hep Φ

theorem wp_substMany_holeToExprStateHLLC {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {h : Hole} {e : HLLC.Expr}
    {hv : HLLC.Val} (htr : holeToExprStateHLLC Ω h = some e)
    (hsym : ∀ σ τ, (Ω.lookup h).map Val.stripLoans = some (.sym σ τ) →
      ρ.lookup? (symVar σ) = some hv)
    (hbm : ∀ ℓ σ τ, (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ (.sym σ τ)) →
      ρ.lookup? (symVar σ) = some hv)
    (hprev : (∀ σ τ, (Ω.lookup h).map Val.stripLoans ≠ some (.sym σ τ)) →
      (∀ ℓ σ τ, (Ω.lookup h).map Val.stripLoans ≠ some (.borrowMut ℓ (.sym σ τ))) →
      evalHolePrev? ρ h = some hv)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) := by
  dsimp only [holeToExprStateHLLC] at htr
  cases hm : (Ω.lookup h).map Val.stripLoans with
  | none => simp [hm] at htr
  | some s =>
    rw [hm] at htr
    cases s with
    | sym σ τ =>
      simp only [Option.some.injEq] at htr; subst htr
      simp only [substMany_var_of_lookup?_some (hsym σ τ hm), wpWith_val]
    | borrowMut ℓ w =>
      cases w with
      | sym σ τ =>
        simp only [Option.some.injEq] at htr; subst htr
        simp only [substMany_var_of_lookup?_some (hbm ℓ σ τ hm), wpWith_val]
      | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
      | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        exact wp_substMany_holeToExprHLLC htr
          (hprev (fun _ _ => by simp [hm]) (fun _ _ _ => by simp [hm])) Φ
    | bot _ | loanMut _ _ => cases htr
    | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | loanShr _ _ | borrowShr _ _
    | borrowRes _ _ | ignored _ =>
      exact wp_substMany_holeToExprHLLC htr
        (hprev (fun _ _ => by simp [hm]) (fun _ _ _ => by simp [hm])) Φ

theorem wp_substMany_holeToExprStateHLLC_of_evalValWithPrev {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {h : Hole}
    {w : Val} {e : HLLC.Expr} {hv : HLLC.Val} (hlook : Ω.lookup h = some w)
    (htr : holeToExprStateHLLC Ω h = some e)
    (hev : EvalValWithPrev Ω ρ w (evalHolePrev? ρ h) (some hv))
    (hprev : (∀ σ τ, w.stripLoans ≠ .sym σ τ) →
      (∀ ℓ σ τ, w.stripLoans ≠ .borrowMut ℓ (.sym σ τ)) →
      evalHolePrev? ρ h = some hv)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) := by
  refine wp_substMany_holeToExprStateHLLC htr ?_ ?_ ?_ Φ
  · intro σ τ hmap
    simp only [hlook, Option.map_some, Option.some.injEq] at hmap
    exact lookup?_symVar_of_evalValWithPrev_stripLoans_sym hmap hev
  · intro ℓ σ τ hmap
    simp only [hlook, Option.map_some, Option.some.injEq] at hmap
    exact lookup?_symVar_of_evalValWithPrev_stripLoans_borrowMut_sym hmap hev
  · intro hns hnb
    exact hprev (fun σ τ hs => hns σ τ (by simp [hlook, hs]))
      (fun ℓ σ τ hb => hnb ℓ σ τ (by simp [hlook, hb]))

theorem wp_substMany_holeOrValToExprHLLC {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {h : Hole}
    {v : Val} {e : HLLC.Expr} {hv : HLLC.Val}
    (htr : HoleOrValToExprHLLC Ω h v e) (hevh : EvalHoleOrVal Ω ρ h v (some hv))
    (hlook : holeToExprStateHLLC Ω h = some e → Ω.lookup h = some v)
    (hprev : holeToExprStateHLLC Ω h = some e → (∀ σ τ, v.stripLoans ≠ .sym σ τ) →
      (∀ ℓ σ τ, v.stripLoans ≠ .borrowMut ℓ (.sym σ τ)) → evalHolePrev? ρ h = some hv)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv)) := by
  cases htr with
  | someHole hsome =>
    cases hevh with
    | someHole _ hev_v =>
      exact wp_substMany_holeToExprStateHLLC_of_evalValWithPrev
        (hlook hsome) hsome hev_v (hprev hsome) Φ
    | noneHole hnone _ => rw [hsome] at hnone; cases hnone
  | noneHole hnone htr_v =>
    cases hevh with
    | someHole hsome _ => rw [hsome] at hnone; cases hnone
    | noneHole _ hev_v => exact wp_substMany_translateValDefault htr_v hev_v Φ

/-! ## 3. `Place`, `PlaceUpdate`, `Operand`, & `Rval` Translation `wp` Rules -/

theorem wp_substMany_translatePlace_var {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {x : LLBC.Var} {τ : Ty}
    {hv : HLLC.Val} (hlook : ρ.lookup? (progVar x) = some hv) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.var x τ)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  simp only [translatePlace, substMany_var_of_lookup?_some hlook, wpWith_val]

theorem wp_substMany_translatePlace_deref {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.deref p)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Φ := rfl

theorem wp_substMany_translatePlace_proj_fst {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    {hv₀ hv₁ : HLLC.Val}
    (hp : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.pair hv₀ hv₁))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.proj p .fst)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv₀)) := by
  simp only [translatePlace, substMany_fst, wpWith_fst]
  rw [hp, bindVal_val, fupd_idem_eq]

theorem wp_substMany_translatePlace_proj_snd {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    {hv₀ hv₁ : HLLC.Val}
    (hp : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.pair hv₀ hv₁))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.proj p .snd)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv₁)) := by
  simp only [translatePlace, substMany_snd, wpWith_snd]
  rw [hp, bindVal_val, fupd_idem_eq]

theorem wp_substMany_translatePlace_proj_left_shortcut {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    {v : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hrd : readPlace? Ω .imm (.proj p .left) = some v) (hstrip : v.stripLoans = .sym σ τ)
    (hlook : ρ.lookup? (symVar σ) = some hv) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.proj p .left)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  simp only [translatePlace, hrd, hstrip, substMany_var_of_lookup?_some hlook, wpWith_val]

theorem wp_substMany_translatePlace_proj_right_shortcut {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    {v : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hrd : readPlace? Ω .imm (.proj p .right) = some v) (hstrip : v.stripLoans = .sym σ τ)
    (hlook : ρ.lookup? (symVar σ) = some hv) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.proj p .right)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  simp only [translatePlace, hrd, hstrip, substMany_var_of_lookup?_some hlook, wpWith_val]

theorem wp_substMany_translatePlace_proj_left {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    {hv : HLLC.Val}
    (hrd : ∀ v σ τ, readPlace? Ω .imm (.proj p .left) = some v → v.stripLoans = .sym σ τ →
      ρ.lookup? (symVar σ) = some hv)
    (hp : (∀ v σ τ, readPlace? Ω .imm (.proj p .left) = some v → v.stripLoans ≠ .sym σ τ) →
      ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.inl hv))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.proj p .left)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  cases h : readPlace? Ω .imm (.proj p .left) with
  | none =>
    simp only [translatePlace, h]
    exact wp_substMany_unwrapInl (hp (fun _ _ _ h' => by simp [h] at h')) Φ
  | some v =>
    cases hs : v.stripLoans with
    | sym σ τ =>
      simp only [translatePlace, h, hs, substMany_var_of_lookup?_some (hrd v σ τ h hs), wpWith_val]
    | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
    | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp only [translatePlace, h, hs]
      exact wp_substMany_unwrapInl
        (hp (fun v' _ _ h' => by rw [h] at h'; cases h'; simp [hs])) Φ

theorem wp_substMany_translatePlace_proj_right {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    {hv : HLLC.Val}
    (hrd : ∀ v σ τ, readPlace? Ω .imm (.proj p .right) = some v → v.stripLoans = .sym σ τ →
      ρ.lookup? (symVar σ) = some hv)
    (hp : (∀ v σ τ, readPlace? Ω .imm (.proj p .right) = some v → v.stripLoans ≠ .sym σ τ) →
      ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.inr hv))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω (.proj p .right)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := by
  cases h : readPlace? Ω .imm (.proj p .right) with
  | none =>
    simp only [translatePlace, h]
    exact wp_substMany_unwrapInr (hp (fun _ _ _ h' => by simp [h] at h')) Φ
  | some v =>
    cases hs : v.stripLoans with
    | sym σ τ =>
      simp only [translatePlace, h, hs, substMany_var_of_lookup?_some (hrd v σ τ h hs), wpWith_val]
    | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
    | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp only [translatePlace, h, hs]
      exact wp_substMany_unwrapInr
        (hp (fun v' _ _ h' => by rw [h] at h'; cases h'; simp [hs])) Φ

theorem wp_substMany_translatePlaceUpdate_congr {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} (p : Place)
    {e₁ e₂ : HLLC.Expr}
    (he : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog (e₁.substMany ρ) Ψ =
      HLLC.Iris.wpWith MSpecs E prog (e₂.substMany ρ) Ψ)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω p e₁).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω p e₂).substMany ρ) Φ := by
  induction p generalizing e₁ e₂ Φ with
  | var _ _ => exact he Φ
  | deref _ ih => exact ih he Φ
  | proj q δ ih =>
    cases δ with
    | fst =>
      apply ih
      intro Ψ
      simp only [substMany_pair, wpWith_pair, he]
    | snd =>
      apply ih
      intro Ψ
      simp only [substMany_pair, wpWith_pair]
      congr 1; funext r; cases r <;> simp only [bindVal_panic, bindVal_val]
      exact he _
    | left =>
      apply ih
      intro Ψ
      simp only [substMany_inl, wpWith_inl, he]
    | right =>
      apply ih
      intro Ψ
      simp only [substMany_inr, wpWith_inr, he]

theorem wp_substMany_translatePlaceUpdate_var {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {x : LLBC.Var} {τ : Ty} {e : HLLC.Expr} {hv : HLLC.Val} {Φ : Post GF}
    (he : HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Φ = iprop(|={E}=> Φ (.val hv))) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω (.var x τ) e).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv)) := he

theorem wp_substMany_translatePlaceUpdate_deref {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} {e : HLLC.Expr} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω (.deref p) e).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω p e).substMany ρ) Φ := rfl

theorem wp_substMany_translatePlaceUpdate_proj_fst {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} {e : HLLC.Expr} {hv hv₀ hv₁ : HLLC.Val}
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv)))
    (hp : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.pair hv₀ hv₁))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω (.proj p .fst) e).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω p (.val (.pair hv hv₁))).substMany ρ) Φ := by
  refine wp_substMany_translatePlaceUpdate_congr p (fun Ψ => ?_) Φ
  simp only [substMany_pair, substMany_snd, substMany_val, wpWith_pair, wpWith_val]
  rw [he, bindVal_val, wpWith_snd, hp]
  simp only [bindVal_val, fupd_idem_eq]

theorem wp_substMany_translatePlaceUpdate_proj_snd {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} {e : HLLC.Expr} {hv hv₀ hv₁ : HLLC.Val}
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv)))
    (hp : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.pair hv₀ hv₁))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω (.proj p .snd) e).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω p (.val (.pair hv₀ hv))).substMany ρ) Φ := by
  refine wp_substMany_translatePlaceUpdate_congr p (fun Ψ => ?_) Φ
  simp only [substMany_pair, substMany_fst, substMany_val, wpWith_pair, wpWith_val, wpWith_fst]
  rw [hp]
  simp only [bindVal_val, fupd_idem_eq]
  rw [he]
  simp only [bindVal_val, fupd_idem_eq]

theorem wp_substMany_translatePlaceUpdate_proj_left {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} {e : HLLC.Expr} {hv : HLLC.Val}
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω (.proj p .left) e).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω p (.val (.inl hv))).substMany ρ) Φ := by
  refine wp_substMany_translatePlaceUpdate_congr p (fun Ψ => ?_) Φ
  simp only [substMany_inl, substMany_val, wpWith_inl, wpWith_val, he, bindVal_val, fupd_idem_eq]

theorem wp_substMany_translatePlaceUpdate_proj_right {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} {e : HLLC.Expr} {hv : HLLC.Val}
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω (.proj p .right) e).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω p (.val (.inr hv))).substMany ρ) Φ := by
  refine wp_substMany_translatePlaceUpdate_congr p (fun Ψ => ?_) Φ
  simp only [substMany_inr, substMany_val, wpWith_inr, wpWith_val, he, bindVal_val, fupd_idem_eq]

theorem wp_substMany_translateOperand_move {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω (.move p)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Φ := rfl

theorem wp_substMany_translateOperand_copy {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {p : Place}
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω (.copy p)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Φ := rfl

theorem wp_substMany_translateOperand_lit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    (l : LLBCSharp.Lit) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω (.lit l)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (.lit (evalLit l)))) := by
  cases l <;> simp only [translateOperand, evalLit, substMany_val, wpWith_val]

theorem wp_substMany_translateOperand_left {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {op : Operand} {τ₁ : Ty} {hv : HLLC.Val}
    (ho : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
      iprop(|={E}=> Ψ (.val hv)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω (.left op τ₁)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (.inl hv))) := by
  simp only [translateOperand, substMany_inl, wpWith_inl, ho, bindVal_val, fupd_idem_eq]

theorem wp_substMany_translateOperand_right {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {op : Operand} {τ₀ : Ty} {hv : HLLC.Val}
    (ho : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
      iprop(|={E}=> Ψ (.val hv)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω (.right op τ₀)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (.inr hv))) := by
  simp only [translateOperand, substMany_inr, wpWith_inr, ho, bindVal_val, fupd_idem_eq]

theorem wp_substMany_translateOperand_pair {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {op₀ op₁ : Operand} {hv₀ hv₁ : HLLC.Val}
    (ho₀ : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op₀).substMany ρ) Ψ =
      iprop(|={E}=> Ψ (.val hv₀)))
    (ho₁ : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op₁).substMany ρ) Ψ =
      iprop(|={E}=> Ψ (.val hv₁)))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω (.pair op₀ op₁)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val (.pair hv₀ hv₁))) := by
  simp only [translateOperand, substMany_pair, wpWith_pair, ho₀, bindVal_val, ho₁, fupd_idem_eq]

theorem wpArgs_eq_vals {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {es : List HLLC.Expr} {vs : List HLLC.Val}
    (hes : List.Forall₂ (fun e hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog e Ψ = iprop(|={E}=> Ψ (.val hv))) es vs)
    (Φ_panic : Post GF) (K_vals : List HLLC.Val → IProp GF) :
    wpArgsWith MSpecs E prog es Φ_panic K_vals = iprop(|={E}=> K_vals vs) := by
  induction hes generalizing K_vals with
  | nil => exact wpArgsWith_nil Φ_panic K_vals
  | cons he _ ih =>
    simp only [wpArgsWith_cons, he, bindVal_val]
    rw [ih, fupd_idem_eq]

theorem wpArgs_substMany_map_translateOperand {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {args : List Operand} {vs : List HLLC.Val}
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args vs)
    (Φ_panic : Post GF) (K_vals : List HLLC.Val → IProp GF) :
    wpArgsWith MSpecs E prog (args.map fun op => (translateOperand Ω op).substMany ρ) Φ_panic K_vals =
      iprop(|={E}=> K_vals vs) := by
  refine wpArgs_eq_vals ?_ Φ_panic K_vals
  induction hargs with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem wp_substMany_translateRval_op {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {op : Operand} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.op op)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Φ := rfl

theorem wp_substMany_translateRval_unop {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {uop : UnOp} {op : Operand} {hv hv' : HLLC.Val}
    (ho : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
      iprop(|={E}=> Ψ (.val hv)))
    (hop : HLLC.evalUnOp (translateUnOp uop) hv = some hv') (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.unop uop op)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv')) := by
  simp only [translateRval, substMany_unop, wpWith_unop, ho, bindVal_val, hop, fupd_idem_eq]

theorem wp_substMany_translateRval_unop_bind {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {uop : UnOp} {op : Operand} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.unop uop op)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) (bindVal Φ fun v =>
        match HLLC.evalUnOp (translateUnOp uop) v with
        | some v' => iprop(|={E}=> Φ (.val v'))
        | none => iprop(|={E}=> False)) := by
  simp only [translateRval, substMany_unop, wpWith_unop]; rfl

theorem wp_substMany_translateRval_binop {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {bop : BinOp} {op₀ op₁ : Operand} {hv₀ hv₁ hv' : HLLC.Val}
    (ho₀ : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op₀).substMany ρ) Ψ =
      iprop(|={E}=> Ψ (.val hv₀)))
    (ho₁ : ∀ Ψ : Post GF, HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op₁).substMany ρ) Ψ =
      iprop(|={E}=> Ψ (.val hv₁)))
    (hop : HLLC.evalBinOp (translateBinOp bop) hv₀ hv₁ = some hv') (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.binop bop op₀ op₁)).substMany ρ) Φ =
      iprop(|={E}=> Φ (.val hv')) := by
  simp only [translateRval, substMany_binop, wpWith_binop, ho₀, bindVal_val, ho₁, hop, fupd_idem_eq]

theorem wp_substMany_translateRval_binop_bind {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {bop : BinOp} {op₀ op₁ : Operand} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.binop bop op₀ op₁)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op₀).substMany ρ) (bindVal Φ fun v₀ =>
        HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op₁).substMany ρ) (bindVal Φ fun v₁ =>
          match HLLC.evalBinOp (translateBinOp bop) v₀ v₁ with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))) := by
  simp only [translateRval, substMany_binop, wpWith_binop]; rfl

theorem wp_substMany_translateRval_mutBorrow {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.mutBorrow p)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Φ := rfl

theorem wp_substMany_translateRval_sharedBorrow {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.sharedBorrow p)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Φ := rfl

theorem wp_substMany_translateRval_reservedBorrow {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.reservedBorrow p)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Φ := rfl

theorem wp_substMany_translateRval_rawPtr {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {p : Place} (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((translateRval Ω (.rawPtr p)).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω p).substMany ρ) Φ := rfl

/-! ## 4. Reorg & Symbolic Call `wp` Helpers -/

theorem wp_substMany_applyReorgExpandPair {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv} {h : Hole}
    {σ₀ σ₁ : SymId} {k : HLLC.Expr} {hv₀ hv₁ : HLLC.Val}
    (he : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (((holeToExprStateHLLC Ω h).getD (.val (.lit .unit))).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val (.pair hv₀ hv₁))))
    (hfresh : ((holeToExprStateHLLC Ω h).getD (.val (.lit .unit))).hasVar (symVar σ₀) = Bool.false)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((applyReorgExpandPair Ω h σ₀ σ₁ k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany ((ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) Φ := by
  dsimp only [applyReorgExpandPair]
  rw [wp_substMany_letIn_bind]
  simp only [substMany_fst, wpWith_fst, he, bindVal_val, fupd_wpWith]
  rw [wp_substMany_letIn_bind]
  simp only [substMany_snd, substMany_set_of_hasVar_false hfresh, wpWith_snd, he, bindVal_val, fupd_wpWith]

theorem EvalVal.set_anonVar {Ω : State} {ρ : HLLCEnv} {u : Unnamed} {hv_u : HLLC.Val}
    {v : Val} {hv? : Option HLLC.Val} (hev : EvalVal Ω ρ v hv?) :
    EvalVal Ω (ρ.set (anonVar u) hv_u) v hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ =>
    simpa [HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm] using
      (EvalVal.sym (Ω := Ω) (ρ := ρ.set (anonVar u) hv_u) σ τ)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ hfind ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ hfind ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValDefault.set_anonVar {Ω : State} {ρ : HLLCEnv} {u : Unnamed} {hv_u : HLLC.Val}
    {v : Val} {hv? : Option HLLC.Val} (hev : EvalValDefault Ω ρ v hv?) :
    EvalValDefault Ω (ρ.set (anonVar u) hv_u) v hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ =>
    simpa [HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm] using
      (EvalValDefault.sym (Ω := Ω) (ρ := ρ.set (anonVar u) hv_u) σ τ)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ hfind ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ hfind ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem wp_substMany_bindShrReleasesHLLC_step {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω_rem : State} {ρ : HLLCEnv}
    {u : Unnamed} {ℓ : Loan} {τ : Ty} {e_shr k_rest : HLLC.Expr} {hv : HLLC.Val}
    (htr : TranslateValHLLC Ω_rem (.borrowShr ℓ τ) e_shr)
    (hev : EvalValDefault Ω_rem ρ (.borrowShr ℓ τ) (some hv)) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.letIn (anonVar u) e_shr k_rest).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k_rest.substMany (ρ.set (anonVar u) hv)) Φ := by
  rw [wp_substMany_letIn_bind, wp_substMany_translateValDefault htr hev, bindVal_val, fupd_wpWith]

theorem wp_substMany_bindShrReleasesHLLC_default {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr} {ρ : HLLCEnv}
    {hvs : List HLLC.Val}
    (hrel : BindShrReleasesHLLC Ω_rem shrPairs k k_shr)
    (hev : List.Forall₂
      (fun p hv => EvalValDefault Ω_rem ρ (.borrowShr p.2.1 p.2.2) (some hv)) shrPairs hvs)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (k_shr.substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (setList ρ ((shrPairs.map fun p => anonVar p.1).zip hvs))) Φ := by
  induction hrel generalizing ρ hvs Φ with
  | nil _ => cases hev; rfl
  | cons htr_shr hrest ih =>
    cases hev with
    | cons hev_hd hev_tl =>
      rw [wp_substMany_bindShrReleasesHLLC_step htr_shr hev_hd]
      exact ih (List.Forall₂.imp (fun h => EvalValDefault.set_anonVar h) hev_tl) Φ

theorem wp_substMany_bindShrReleasesHLLC {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr} {ρ ρ_out : HLLCEnv}
    (hrel : BindShrReleasesHLLC Ω_rem shrPairs k k_shr)
    (henv : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out)
    (hlive : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ∃ hv, EvalVal Ω_rem ρ (.borrowShr ℓ τ) (some hv))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (k_shr.substMany ρ) Φ = HLLC.Iris.wpWith MSpecs E prog (k.substMany ρ_out) Φ := by
  induction hrel generalizing ρ Φ with
  | nil _ => cases henv; rfl
  | @cons u ℓ τ rest k _ e_shr htr_shr hrest ih =>
    cases henv with
    | cons hev_hd henv_tl =>
      obtain ⟨hv, hev_some⟩ := hlive u ℓ τ (List.mem_cons_self ..)
      have hopt := EvalVal.det hev_hd hev_some
      subst hopt
      rw [wp_substMany_bindShrReleasesHLLC_step htr_shr (EvalVal.toEvalValDefault hev_some)]
      refine ih henv_tl (fun u' ℓ' τ' hm => ?_) Φ
      obtain ⟨hv', hev'⟩ := hlive u' ℓ' τ' (.tail _ hm)
      exact ⟨hv', EvalVal.set_anonVar hev'⟩

theorem wp_substMany_call_map_translateOperand {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    (fnName : FunName) {args : List Operand} {args_hv : List HLLC.Val}
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((HLLC.Expr.call fnName (args.map (translateOperand Ω))).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val)) Φ := by
  simp only [substMany_call, List.map_map, Function.comp_def, wpWith_call]
  rw [wpArgs_substMany_map_translateOperand hargs]
  change _ = wpArgsWith MSpecs E prog (EctxItem.valExprs args_hv) Φ _
  rw [wpArgsWith_valExprs]

theorem wp_substMany_buildCallExpr_eq {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    (dest : Var) (fnName : FunName) {args : List Operand} {args_hv : List HLLC.Val}
    (backVars : List Var) (k : HLLC.Expr)
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((buildCallExpr Ω dest fnName args backVars k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val))
        (bindVal Φ fun v_tup =>
          HLLC.Iris.wpWith MSpecs E prog ((letTuple (dest :: backVars) (.val v_tup) k 1).substMany ρ) Φ) := by
  dsimp only [buildCallExpr]
  rw [wp_substMany_letTuple_bind, wp_substMany_call_map_translateOperand fnName hargs]

theorem wp_substMany_buildCallExpr_mono {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {dest : Var} {fnName : FunName} {args : List Operand} {args_hv : List HLLC.Val}
    {backVars : List Var} {k : HLLC.Expr}
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (hvars : ∀ x ∈ dest :: backVars, ∀ j, 1 ≤ j → x ≠ tmpVar j)
    (hk : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val))
      (bindVal Φ fun v_tup => iprop(
        ∃ vs : List HLLC.Val,
          ⌜v_tup = mkTupleVal vs ∧ (dest :: backVars).length = vs.length⌝ ∗
          HLLC.Iris.wpWith MSpecs E prog (k.substMany (setList ρ ((dest :: backVars).zip vs))) Φ)) ⊢
      HLLC.Iris.wpWith MSpecs E prog ((buildCallExpr Ω dest fnName args backVars k).substMany ρ) Φ := by
  rw [wp_substMany_buildCallExpr_eq dest fnName backVars k hargs Φ]
  refine wpWith_mono (fun r => ?_)
  cases r with
  | panic => exact .rfl
  | val v_tup =>
    simp only [bindVal_val]
    iintro ⟨%vs, %hvtup, Hwp⟩
    rcases hvtup with ⟨rfl, hlen⟩
    rw [wp_substMany_letTuple_val hlen hvars hk Φ]
    iexact Hwp

theorem wp_substMany_buildCallExpr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {dest : Var} {fnName : FunName} {args : List Operand} {args_hv vs : List HLLC.Val}
    {backVars : List Var} {k : HLLC.Expr}
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (hlen : (dest :: backVars).length = vs.length)
    (hvars : ∀ x ∈ dest :: backVars, ∀ j, 1 ≤ j → x ≠ tmpVar j)
    (hk : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hcall : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val)) Ψ =
        iprop(|={E}=> Ψ (.val (mkTupleVal vs))))
    (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog ((buildCallExpr Ω dest fnName args backVars k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany (setList ρ ((dest :: backVars).zip vs))) Φ := by
  rw [wp_substMany_buildCallExpr_eq dest fnName backVars k hargs Φ, hcall, bindVal_val, fupd_wpWith]
  exact wp_substMany_letTuple_val hlen hvars hk Φ

theorem hasVar_tmpVar_foldr_defaultBackClosures (As : List RegionAbs) (k : HLLC.Expr) (idx : Nat)
    (hk : k.hasVar (tmpVar idx) = Bool.false) :
    (As.foldr (fun A acc =>
      HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
      k).hasVar (tmpVar idx) = Bool.false := by
  induction As with
  | nil => exact hk
  | cons A rest ih =>
    simp [List.foldr_cons, HLLC.Expr.hasVar, ih]

theorem wp_substMany_foldr_defaultBackClosures {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} (As : List RegionAbs) (k : HLLC.Expr)
    (ρ : HLLCEnv) (Φ : Post GF) :
    HLLC.Iris.wpWith MSpecs E prog
        ((As.foldr (fun A acc =>
          HLLC.Expr.letIn (backVar A.absId)
            (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
          k).substMany ρ)
        Φ =
      HLLC.Iris.wpWith MSpecs E prog
        (k.substMany (setList ρ (As.map fun A =>
          (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))))))
        Φ := by
  induction As generalizing ρ with
  | nil => rfl
  | cons A rest ih =>
    rw [List.foldr_cons, wp_substMany_letIn_val]
    exact ih _

private theorem lookup?_tmpVar0_bindValSymsEnv_setList (v : Val) (hv : HLLC.Val)
    (ρ : HLLCEnv) (As : List RegionAbs) (hasMut : Bool) (hv_ret : HLLC.Val)
    (backHVs : List HLLC.Val) :
    (bindValSymsEnv v hv
      (setList ρ (((tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else [])).zip
        (hv_ret :: backHVs)))).lookup? (tmpVar 0) = some hv_ret := by
  rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ (fun σ _ => (symVar_ne_tmpVar σ 0).symm)]
  simp only [List.zip_cons_cons, setList_cons]
  refine (lookup?_setList_of_not_mem _ _ ?_).trans (by simp)
  intro hmem
  rcases List.mem_map.mp hmem with ⟨⟨x, _⟩, hzip, rfl⟩
  have hx := (List.of_mem_zip hzip).1
  by_cases hm : hasMut = true <;> simp only [hm, ↓reduceIte] at hx
  · rcases List.mem_map.mp hx with ⟨A, _, hbk⟩
    exact backVar_ne_tmpVar A.absId 0 hbk
  · simp at hx

private theorem hasVar_tmpVar_succ_applyCallUpd (dest : Place) (As : List RegionAbs)
    (v_out : Val) (hasMut : Bool) (k : HLLC.Expr) (j : Nat) (hj : 1 ≤ j)
    (hk : k.hasVar (tmpVar j) = Bool.false) :
    (bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (HLLC.Expr.letIn (progVar dest.rootVar)
        (translatePlaceUpdate Ω dest (.var (tmpVar 0)))
        (if hasMut = true then k
        else As.foldr (fun A acc =>
          HLLC.Expr.letIn (backVar A.absId)
            (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
          k))).hasVar (tmpVar j) = Bool.false := by
  have hne0 : tmpVar 0 ≠ tmpVar j := mt tmpVar_inj.mp (by omega)
  have he0 : (HLLC.Expr.var (tmpVar 0)).hasVar (tmpVar j) = Bool.false := beq_false_of_ne hne0
  refine bindValSyms_hasVar_tmpVar_false _ _ _ j he0 ?_
  have hk_backs :
      (if hasMut = true then k
      else As.foldr (fun A acc =>
        HLLC.Expr.letIn (backVar A.absId)
          (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
        k).hasVar (tmpVar j) = Bool.false := by
    cases hasMut <;> simp [hk, hasVar_tmpVar_foldr_defaultBackClosures As k j hk]
  simp [HLLC.Expr.hasVar, hasVar_tmpVar_translatePlaceUpdate Ω dest he0, hk_backs]

private theorem wpArgs_translateOperand_set_anonVar {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {args : List Operand} {args_hv : List HLLC.Val} (u : Unnamed) (hv_p : HLLC.Val)
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv) :
    List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany (ρ.set (anonVar u) hv_p)) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv :=
  List.Forall₂.imp (fun {op _} h Ψ => by
    rw [substMany_set_of_hasVar_false (hasVar_anonVar_translateOperand Ω op u)]
    exact h Ψ) hargs

private theorem wp_substMany_applyCallUpd_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ_pre : HLLCEnv}
    {dest : Place} {As : List RegionAbs} {v_out : Val} {hasMut : Bool} {k : HLLC.Expr}
    {hv_ret hv_root : HLLC.Val} {backHVs : List HLLC.Val}
    (hagree : ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret)
    (hupd : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω dest (.var (tmpVar 0))).substMany
        (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
          (setList ρ_pre (((tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else [])).zip
            (hv_ret :: backHVs))))) Ψ =
        iprop(|={E}=> Ψ (.val hv_root)))
    (Φ : Post GF) :
    let backVars := if hasMut then As.map fun A => backVar A.absId else []
    let k_backs := if hasMut then k
      else As.foldr (fun A acc =>
        HLLC.Expr.letIn (backVar A.absId)
          (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
        k
    let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (HLLC.Expr.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var (tmpVar 0))) k_backs)
    let ρ₂ := bindValSymsEnv (v_out.expandShrLoans As) hv_ret
      (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))
    let ρ₃ := ρ₂.set (progVar dest.rootVar) hv_root
    let ρ_fin := if hasMut then ρ₃
      else setList ρ₃ (As.map fun A =>
        (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))))
    HLLC.Iris.wpWith MSpecs E prog
        (k_upd.substMany (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany ρ_fin) Φ := by
  dsimp only
  have htmp :
      ∀ Ψ : Post GF,
        HLLC.Iris.wpWith MSpecs E prog
            ((HLLC.Expr.var (tmpVar 0)).substMany
              (setList ρ_pre (((tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else [])).zip
                (hv_ret :: backHVs)))) Ψ =
          iprop(|={E}=> Ψ (.val hv_ret)) := by
    intro Ψ
    have hl :
        (setList ρ_pre (((tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else [])).zip
          (hv_ret :: backHVs))).lookup? (tmpVar 0) = some hv_ret := by
      simp only [List.zip_cons_cons, setList_cons]
      refine (lookup?_setList_of_not_mem _ _ ?_).trans (by simp)
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨x, _⟩, hzip, rfl⟩
      have hx := (List.of_mem_zip hzip).1
      cases hasMut <;> simp at hx
      · rcases hx with ⟨A, _, hbk⟩
        exact backVar_ne_tmpVar A.absId 0 hbk
    simp only [substMany_var_of_lookup?_some hl, wpWith_val]
  have hno : ∀ σ ∈ (v_out.expandShrLoans As).allSyms,
      (HLLC.Expr.var (tmpVar 0)).hasVar (symVar σ) = Bool.false :=
    fun σ _ => beq_false_of_ne (symVar_ne_tmpVar σ 0).symm
  rw [wp_substMany_bindValSyms htmp hagree hno, wp_substMany_letIn_bind, hupd, bindVal_val, fupd_wpWith]
  cases hasMut
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact wp_substMany_foldr_defaultBackClosures As k _ Φ
  · rfl

private theorem wp_substMany_applyCallCore_mono {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} (ρ_pre : HLLCEnv)
    {dest : Place} {fnName : FunName} {args : List Operand} {args_hv : List HLLC.Val}
    {As : List RegionAbs} {v_out : Val} {hasMut : Bool} {k : HLLC.Expr}
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ_pre) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (hk : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false) (Φ : Post GF) :
    let backVars := if hasMut then As.map fun A => backVar A.absId else []
    let k_backs := if hasMut then k
      else As.foldr (fun A acc =>
        HLLC.Expr.letIn (backVar A.absId)
          (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
        k
    let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (HLLC.Expr.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var (tmpVar 0))) k_backs)
    HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val))
      (bindVal Φ fun v_tup => iprop(
        ∃ (hv_ret : HLLC.Val) (backHVs : List HLLC.Val) (hv_root : HLLC.Val),
          ⌜v_tup = mkTupleVal (hv_ret :: backHVs) ∧ backHVs.length = backVars.length ∧
            ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret ∧
            (∀ Ψ : Post GF,
              HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω dest (.var (tmpVar 0))).substMany
                (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
                  (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs))))) Ψ =
                iprop(|={E}=> Ψ (.val hv_root)))⌝ ∗
          HLLC.Iris.wpWith MSpecs E prog (k.substMany
            (let ρ₃ := (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
              (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))).set
                (progVar dest.rootVar) hv_root
            if hasMut then ρ₃
            else setList ρ₃ (As.map fun A =>
              (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))))) Φ)) ⊢
      HLLC.Iris.wpWith MSpecs E prog ((buildCallExpr Ω (tmpVar 0) fnName args backVars k_upd).substMany ρ_pre) Φ := by
  have hvars : ∀ x ∈ (tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else []),
      ∀ j, 1 ≤ j → x ≠ tmpVar j := by
    intro x hx j hj
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact mt tmpVar_inj.mp (by omega)
    · split at hrest
      · rcases List.mem_map.mp hrest with ⟨A, _, rfl⟩; exact backVar_ne_tmpVar A.absId j
      · cases hrest
  have hk_upd := hasVar_tmpVar_succ_applyCallUpd (Ω := Ω) dest As v_out hasMut k
  refine (wpWith_mono (fun r => ?_)).trans
    (wp_substMany_buildCallExpr_mono hargs hvars (fun j hj => hk_upd j hj (hk j hj)) Φ)
  cases r with
  | panic => exact .rfl
  | val v_tup =>
    simp only [bindVal_val]
    iintro ⟨%hv_ret, %backHVs, %hv_root, %hspec, Hwp⟩
    rcases hspec with ⟨rfl, hlen, hagree, hupd⟩
    iexists (hv_ret :: backHVs)
    have hlen' : ((tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else [])).length =
        (hv_ret :: backHVs).length := by simp [hlen]
    rw [wp_substMany_applyCallUpd_eq hagree hupd Φ]
    isplitl []
    · exact BI.pure_intro ⟨rfl, hlen'⟩
    · iexact Hwp

theorem wp_substMany_applyCallSymbolicHLLC_mono {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {dest : Place} {fnName : FunName} {args : List Operand} {args_hv : List HLLC.Val}
    {fd : FunDecl} {As : List RegionAbs} {v_out v_p : Val} {u : Unnamed} {k : HLLC.Expr}
    {hv_p : HLLC.Val}
    (hp : v_p.isBot = Bool.false → ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω dest).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_p)))
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (hk : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (Φ : Post GF) :
    let hasMut := fd.hasMutSignature
    let backVars := if hasMut then As.map fun A => backVar A.absId else []
    let ρ_pre := if v_p.isBot then ρ else ρ.set (anonVar u) hv_p
    HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val))
      (bindVal Φ fun v_tup => iprop(
        ∃ (hv_ret : HLLC.Val) (backHVs : List HLLC.Val) (hv_root : HLLC.Val),
          ⌜v_tup = mkTupleVal (hv_ret :: backHVs) ∧ backHVs.length = backVars.length ∧
            ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret ∧
            (∀ Ψ : Post GF,
              HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω dest (.var (tmpVar 0))).substMany
                (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
                  (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs))))) Ψ =
                iprop(|={E}=> Ψ (.val hv_root)))⌝ ∗
          HLLC.Iris.wpWith MSpecs E prog (k.substMany
            (let ρ₃ := (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
              (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))).set
                (progVar dest.rootVar) hv_root
            if hasMut then ρ₃
            else setList ρ₃ (As.map fun A =>
              (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))))) Φ)) ⊢
      HLLC.Iris.wpWith MSpecs E prog ((applyCallSymbolicHLLC Ω dest fnName args fd As v_out v_p u k).substMany ρ) Φ := by
  dsimp only [applyCallSymbolicHLLC]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_substMany_letIn_bind, hp hbot, bindVal_val, fupd_wpWith]
    exact wp_substMany_applyCallCore_mono (ρ.set (anonVar u) hv_p)
      (wpArgs_translateOperand_set_anonVar u hv_p hargs) hk Φ
  · simp only [↓reduceIte]
    exact wp_substMany_applyCallCore_mono ρ hargs hk Φ

private theorem wp_substMany_applyCallCore {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} (ρ_pre : HLLCEnv)
    {dest : Place} {fnName : FunName} {args : List Operand} {args_hv : List HLLC.Val}
    {As : List RegionAbs} {v_out : Val} {hasMut : Bool} {k : HLLC.Expr}
    {hv_ret hv_root : HLLC.Val} {backHVs : List HLLC.Val}
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ_pre) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (hlen : backHVs.length = (if hasMut then As.map fun A => backVar A.absId else []).length)
    (hk : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hcall : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val)) Ψ =
        iprop(|={E}=> Ψ (.val (mkTupleVal (hv_ret :: backHVs)))))
    (hagree : ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret)
    (hupd : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω dest (.var (tmpVar 0))).substMany
        (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
          (setList ρ_pre (((tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else [])).zip
            (hv_ret :: backHVs))))) Ψ =
        iprop(|={E}=> Ψ (.val hv_root)))
    (Φ : Post GF) :
    let backVars := if hasMut then As.map fun A => backVar A.absId else []
    let k_backs := if hasMut then k
      else As.foldr (fun A acc =>
        HLLC.Expr.letIn (backVar A.absId)
          (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
        k
    let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (HLLC.Expr.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var (tmpVar 0))) k_backs)
    let ρ₃ := (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
      (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))).set
        (progVar dest.rootVar) hv_root
    let ρ_fin := if hasMut then ρ₃
      else setList ρ₃ (As.map fun A =>
        (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))))
    HLLC.Iris.wpWith MSpecs E prog ((buildCallExpr Ω (tmpVar 0) fnName args backVars k_upd).substMany ρ_pre) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany ρ_fin) Φ := by
  have hvars : ∀ x ∈ (tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else []),
      ∀ j, 1 ≤ j → x ≠ tmpVar j := by
    intro x hx j hj
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact mt tmpVar_inj.mp (by omega)
    · split at hrest
      · rcases List.mem_map.mp hrest with ⟨A, _, rfl⟩; exact backVar_ne_tmpVar A.absId j
      · cases hrest
  have hlen' : ((tmpVar 0) :: (if hasMut then As.map fun A => backVar A.absId else [])).length =
      (hv_ret :: backHVs).length := by simp [hlen]
  have hk_upd := hasVar_tmpVar_succ_applyCallUpd (Ω := Ω) dest As v_out hasMut k
  dsimp only
  rw [wp_substMany_buildCallExpr hargs hlen' hvars (fun j hj => hk_upd j hj (hk j hj)) hcall Φ]
  exact wp_substMany_applyCallUpd_eq hagree hupd Φ

theorem wp_substMany_applyCallSymbolicHLLC {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog : HLLC.Prog} {Ω : State} {ρ : HLLCEnv}
    {dest : Place} {fnName : FunName} {args : List Operand} {args_hv : List HLLC.Val}
    {fd : FunDecl} {As : List RegionAbs} {v_out v_p : Val} {u : Unnamed} {k : HLLC.Expr}
    {hv_p hv_ret hv_root : HLLC.Val} {backHVs : List HLLC.Val}
    (hp : v_p.isBot = Bool.false → ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlace Ω dest).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_p)))
    (hargs : List.Forall₂ (fun op hv => ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translateOperand Ω op).substMany ρ) Ψ =
        iprop(|={E}=> Ψ (.val hv))) args args_hv)
    (hlen : backHVs.length =
      (if fd.hasMutSignature then As.map fun A => backVar A.absId else []).length)
    (hk : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hcall : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog (.call fnName (args_hv.map HLLC.Expr.val)) Ψ =
        iprop(|={E}=> Ψ (.val (mkTupleVal (hv_ret :: backHVs)))))
    (hagree : ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret)
    (hupd : ∀ Ψ : Post GF,
      HLLC.Iris.wpWith MSpecs E prog ((translatePlaceUpdate Ω dest (.var (tmpVar 0))).substMany
        (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
          (setList (if v_p.isBot then ρ else ρ.set (anonVar u) hv_p)
            (((tmpVar 0) :: (if fd.hasMutSignature then
              As.map fun A => backVar A.absId else [])).zip (hv_ret :: backHVs))))) Ψ =
        iprop(|={E}=> Ψ (.val hv_root)))
    (Φ : Post GF) :
    let hasMut := fd.hasMutSignature
    let backVars := if hasMut then As.map fun A => backVar A.absId else []
    let ρ_pre := if v_p.isBot then ρ else ρ.set (anonVar u) hv_p
    let ρ₃ := (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
      (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))).set
        (progVar dest.rootVar) hv_root
    let ρ_fin := if hasMut then ρ₃
      else setList ρ₃ (As.map fun A =>
        (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))))
    HLLC.Iris.wpWith MSpecs E prog ((applyCallSymbolicHLLC Ω dest fnName args fd As v_out v_p u k).substMany ρ) Φ =
      HLLC.Iris.wpWith MSpecs E prog (k.substMany ρ_fin) Φ := by
  dsimp only [applyCallSymbolicHLLC]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_substMany_letIn_bind, hp hbot, bindVal_val, fupd_wpWith]
    exact wp_substMany_applyCallCore (ρ.set (anonVar u) hv_p)
      (wpArgs_translateOperand_set_anonVar u hv_p hargs) hlen hk hcall hagree
      (by simpa [hbot] using hupd) Φ
  · simp only [↓reduceIte]
    exact wp_substMany_applyCallCore ρ hargs hlen hk hcall hagree (by simpa [hbot] using hupd) Φ

end LeanDev.LLBCSharp.IrisWP
