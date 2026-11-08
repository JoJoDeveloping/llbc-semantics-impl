/-
  Preservation of the Refinement Relation `StateRel` (`≤`) under `LLBC+` State Reorganization
  (Lemma C.3 of arXiv:2404.02680) — Base Commutation Lemmas.
-/
import LeanDev.LLBCSharp.StateWF.Semantics

namespace LeanDev.LLBCSharp

attribute [simp] Hole.absId?_eq_root_absId?

/-! ## Section 1: Value, Hole, and `StateRel` Helper Lemmas -/

theorem List.set_eq_self_of_getElem? {α : Type _} {l : List α} {idx : Nat} {v : α}
    (h : l[idx]? = some v) : l.set idx v = l := by
  induction l generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp [List.set, ih h]

/-- If `h.insideAbs = Bool.true`, then `h = (Hole.abs absId idx).append vh` for some `absId, idx, vh`. -/
theorem Hole.exists_abs_append_of_insideAbs_true {h : Hole} (hin : h.insideAbs = Bool.true) :
    ∃ absId idx vh, h = (Hole.abs absId idx).append vh := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i =>
    have hfalse := Hole.insideAbs_eq_false_of_root_id hr
    rw [hin] at hfalse
    contradiction
  | abs absId idx =>
    rw [hr] at h_eq
    exact ⟨absId, idx, vh, h_eq⟩

theorem StateRelMEnv.trans_zero_left {m : Nat} {S₀ S₁ S₂ : EnvState}
    (h₀₁ : StateRelMEnv 0 S₀ S₁) (h₁₂ : StateRelMEnv m S₁ S₂) :
    StateRelMEnv m S₀ S₂ :=
  Nat.zero_add m ▸ .trans h₀₁ h₁₂

theorem StateRelMEnv.trans_zero_right {m : Nat} {S₀ S₁ S₂ : EnvState}
    (h₀₁ : StateRelMEnv m S₀ S₁) (h₁₂ : StateRelMEnv 0 S₁ S₂) :
    StateRelMEnv m S₀ S₂ :=
  .trans h₀₁ h₁₂

theorem StateRelMEnv.preserves_wf {m : Nat} {S_l S_r : EnvState}
    (hrel : StateRelMEnv m S_l S_r) (hS : S_l.WF) : S_r.WF :=
  hrel.to_stateRelEnv.preserves_wf hS

theorem ValLiveAgree.of_evalValWithPrev₂ {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {w : Val} {hv₀ hv₁ : HLLC.Val}
    (h₀ : EvalValWithPrev Ω ρ₀ w (some hv₀) (some hv₀))
    (h₁ : EvalValWithPrev Ω ρ₁ w (some hv₁) (some hv₁))
    (hwin : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    ValLiveAgree w hv₀ hv₁ := by
  induction w generalizing hv₀ hv₁ with
  | lit l =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀; cases h₁; cases e₀; cases e₁; exact .lit l _
  | sym σ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀; cases h₁
    rw [hsym σ (hwin σ (by simp [Val.containsSym])), ← e₁] at e₀
    cases e₀; exact .sym σ τ _
  | pair v₀ v₁ ih₀ ih₁ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with
    | @pair _ _ _ a₀? b₀? g₀₀ g₀₁ =>
      cases h₁ with
      | @pair _ _ _ a₁? b₁? g₁₀ g₁₁ =>
        cases a₀? <;> cases b₀? <;> simp [pairHLLCOpt] at e₀
        cases a₁? <;> cases b₁? <;> simp [pairHLLCOpt] at e₁
        subst e₀; subst e₁
        exact .pair (ih₀ g₀₀ g₁₀ fun σ h => hwin σ (by simp [Val.containsSym, h]))
          (ih₁ g₀₁ g₁₁ fun σ h => hwin σ (by simp [Val.containsSym, h]))
  | left v τ ih =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with
    | @left _ _ _ a₀? g₀ =>
      cases h₁ with
      | @left _ _ _ a₁? g₁ =>
        cases a₀? <;> simp at e₀; cases a₁? <;> simp at e₁
        subst e₀; subst e₁
        exact .left τ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | right v τ ih =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with
    | @right _ _ _ a₀? g₀ =>
      cases h₁ with
      | @right _ _ _ a₁? g₁ =>
        cases a₀? <;> simp at e₀; cases a₁? <;> simp at e₁
        subst e₀; subst e₁
        exact .right τ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | borrowMut ℓ v ih =>
    cases h₀ with | borrowMut _ g₀ => cases h₁ with | borrowMut _ g₁ =>
      exact .borrowMut ℓ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | loanShr ℓ v ih =>
    cases h₀ with | loanShr _ g₀ => cases h₁ with | loanShr _ g₁ =>
      exact .loanShr ℓ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | borrowShr ℓ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with
    | borrowShr _ _ hf₀ ev₀ =>
      cases h₁ with
      | borrowShr _ _ hf₁ ev₁ =>
        rw [hf₀] at hf₁; cases hf₁
        have ev₀' := ev₀.congr_sym (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hf₀ h)) hsym
        rw [← e₀, ← e₁] at *; cases ev₀'.det ev₁; exact .borrowShr ℓ τ _
  | borrowRes ℓ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with
    | borrowRes _ _ hf₀ ev₀ =>
      cases h₁ with
      | borrowRes _ _ hf₁ ev₁ =>
        rw [hf₀] at hf₁; cases hf₁
        have ev₀' := ev₀.congr_sym (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hf₀ h)) hsym
        rw [← e₀, ← e₁] at *; cases ev₀'.det ev₁; exact .borrowRes ℓ τ _
  | bot τ => exact .bot τ hv₀ hv₁
  | loanMut ℓ τ => exact .loanMut ℓ τ hv₀ hv₁
  | ignored τ => exact .ignored τ hv₀ hv₁

theorem StateRelMEnv.of_wf_sym_abs {S₀ S₁ : EnvState}
    (hΩ : S₀.Ω = S₁.Ω) (hwf₀ : S₀.WF) (hwf₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₀.Ω.FreshSym σ → S₀.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S₀.Ω.abs, ∀ f₀ f₁,
      S₀.ρ.lookup? (backVar A.absId) = some f₀ →
      S₁.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelMEnv 0 S₀ S₁ := by
  rcases S₀ with ⟨Ω, ρ₀⟩; rcases S₁ with ⟨Ω₁, ρ₁⟩
  dsimp only at hΩ; subst hΩ
  refine .envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id w hlook hnb => ?_) (fun idx => ?_)
  · obtain ⟨hv, h₀⟩ := hwf₀.sym_bound σ hnot
    exact ⟨hv, h₀, (hsym σ hnot).symm.trans h₀⟩
  · obtain ⟨x₀, b₀, h₀⟩ := hwf₀.abs_bound A hA
    obtain ⟨x₁, b₁, h₁⟩ := hwf₁.abs_bound A hA
    exact ⟨x₀, b₀, x₁, b₁, h₀, h₁, habs A hA _ _ h₀ h₁⟩
  · obtain ⟨hv₀, hl₀, hev₀⟩ := hwf₀.val_coherent id w hlook hnb
    obtain ⟨hv₁, hl₁, hev₁⟩ := hwf₁.val_coherent id w hlook hnb
    exact ⟨hv₀, hv₁, hl₀, hl₁, ValLiveAgree.of_evalValWithPrev₂ hev₀ hev₁
      (fun _ hc hf => hf (.inl ⟨id, w, hlook, hc⟩)) hsym⟩
  · exact (hwf₀.no_tmp idx).trans (hwf₁.no_tmp idx).symm

theorem StateRelEnv.of_wf_sym_abs {S₀ S₁ : EnvState}
    (hΩ : S₀.Ω = S₁.Ω) (hwf₀ : S₀.WF) (hwf₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₀.Ω.FreshSym σ → S₀.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S₀.Ω.abs, ∀ f₀ f₁,
      S₀.ρ.lookup? (backVar A.absId) = some f₀ →
      S₁.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelEnv S₀ S₁ :=
  (StateRelMEnv.of_wf_sym_abs hΩ hwf₀ hwf₁ hsym habs).to_stateRelEnv

theorem StateRelMEnv.of_update_self {S : EnvState} {Ω' : State} {h : Hole} {v : Val}
    (hlook : S.lookup h = some v) (hupd : S.Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn S.Ω := by
      first | trivial | decide | assumption | (apply Hole.uniqueAbsIn_of_insideAbs_false; assumption)) :
    StateRelMEnv 0 S (S.stepTo Ω' S.ρ) := by
  rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
  injection hupd with hEq; subst hEq
  cases S; exact .refl _

theorem StateRelEnv.of_update_self {S : EnvState} {Ω' : State} {h : Hole} {v : Val}
    (hlook : S.lookup h = some v) (hupd : S.Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn S.Ω := by
      first | trivial | decide | assumption | (apply Hole.uniqueAbsIn_of_insideAbs_false; assumption)) :
    StateRelEnv S (S.stepTo Ω' S.ρ) :=
  (StateRelMEnv.of_update_self hlook hupd huniq).to_stateRelEnv

theorem EvalVal.exists_any_ρ {Ω₁ Ω₂ : State} {ρ₁ : HLLCEnv} {w : Val} {hv₁? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ w hv₁?)
    (hw_bor : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω₂.containsBorrowShrRes ℓ)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (ρ₂ : HLLCEnv) :
    ∃ hv₂?, EvalVal Ω₂ ρ₂ w hv₂? := by
  induction hev with
  | lit l => exact ⟨_, .lit l⟩
  | sym σ τ => exact ⟨_, .sym σ τ⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨_, g₀⟩ := ih₀ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h])
    obtain ⟨_, g₁⟩ := ih₁ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h])
    exact ⟨_, .pair g₀ g₁⟩
  | left τ _ ih =>
    obtain ⟨_, g⟩ := ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h)
    exact ⟨_, .left τ g⟩
  | right τ _ ih =>
    obtain ⟨_, g⟩ := ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h)
    exact ⟨_, .right τ g⟩
  | borrowMut ℓ _ ih | loanShr ℓ _ ih =>
    obtain ⟨_, g⟩ := ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h)
    first | exact ⟨_, .borrowMut ℓ g⟩ | exact ⟨_, .loanShr ℓ g⟩
  | @borrowShr ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    obtain ⟨_, g⟩ := ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h
    exact ⟨_, .borrowShr τ hf₂ g⟩
  | @borrowRes ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    obtain ⟨_, g⟩ := ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h
    exact ⟨_, .borrowRes τ hf₂ g⟩
  | bot τ => exact ⟨_, .bot τ⟩
  | loanMut ℓ τ => exact ⟨_, .loanMut ℓ τ⟩
  | ignored τ => exact ⟨_, .ignored τ⟩

theorem RefreshHoleRootEnv.exists_of_wf_find {S : EnvState} {Ω₂ : State}
    (hS : S.WF) (hWF₂ : Ω₂.WF) (huniq₂ : Ω₂.UniqueLoanShr) (h : Hole) (ρ_in : HLLCEnv)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = S.Ω.findSharedLoanVal? ℓ) :
    ∃ ρ', RefreshHoleRootEnv Ω₂ h ρ_in ρ' := by
  cases hr : h.rootIdent? with
  | none => exact ⟨ρ_in, .noneRoot hr⟩
  | some id_r =>
    obtain ⟨ρ', href⟩ := RefreshIdentEnv.exists Ω₂ id_r ρ_in fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ fun ℓ hc => by
        have hb₂ : Ω₂.containsBorrowShrRes ℓ := .inl ⟨id_r, w, hw, hc⟩
        obtain ⟨z, hf₂⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (huniq₂ ℓ)
          (hWF₂.borrowShrResHasLoan ℓ hb₂)
        obtain ⟨_, hev₁⟩ := hS.evalVal_of_findSharedLoanVal? ((hfind ℓ hb₂).symm.trans hf₂)
        obtain ⟨hv₂?, hev₂⟩ := hev₁.exists_any_ρ
          (fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h) hfind ρ_in
        exact ⟨z, hv₂?, hf₂, hev₂⟩
    exact ⟨ρ', .someRoot hr href⟩

theorem EvalHoleOrVal.exists_of_wf {S : EnvState} (hS : S.WF) (h : Hole) {v : Val}
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv?, EvalHoleOrVal S.Ω S.ρ h v hv? := by
  refine EvalHoleOrVal.exists S.ρ h v fun ℓ hc => ?_
  obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
    (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ hc))
  obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
  exact ⟨w, some hv, some hv, hf, hev, EvalValDefault.of_evalVal_some hev⟩

theorem ApplyReorgEndMutEnv.exists_of_wf {S : EnvState} (hS : S.WF) (Ω' : State)
    (h_loan : Hole) {h_borrow : Hole} {ℓ : Loan} (τ : Ty) {v : Val}
    (hbor : S.lookup h_borrow = some (.borrowMut ℓ v)) :
    ∃ ρ', ApplyReorgEndMutEnv S.Ω Ω' h_loan h_borrow ℓ τ v S.ρ ρ' := by
  obtain ⟨hv?, heval⟩ := EvalHoleOrVal.exists_of_wf hS h_borrow fun ℓ' hc =>
    containsBorrowShrRes_of_lookup hbor (by simpa [Val.containsBorrowShrRes] using hc)
  cases hr : h_loan.root with
  | id i =>
    exact ⟨_, .envRoot (fun _ _ hc => by rw [hr] at hc; cases hc) heval⟩
  | abs absId idx =>
    cases hA : S.Ω.findAbs? absId with
    | none => exact ⟨_, .absNone hr (.inl hA)⟩
    | some A =>
      cases hA' : Ω'.findAbs? absId with
      | none => exact ⟨_, .absNone hr (.inr hA')⟩
      | some A' =>
        obtain ⟨_, htr⟩ := heval.toHoleOrValToExprHLLC
        exact ⟨_, .absSome hr hA hA' heval htr⟩

theorem Val.containsLoan_false_of_isAnonClearable {v : Val}
    (hclear : v.isAnonClearable = Bool.true) (ℓ : Loan) : v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih => exact ih hclear
  | pair a b iha ihb =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    simp [Val.containsLoan, iha hclear.1, ihb hclear.2]
  | _ => cases hclear

theorem Val.containsBorrowShrRes_false_of_isAnonClearable {v : Val}
    (hclear : v.isAnonClearable = Bool.true) (ℓ : Loan) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih => exact ih hclear
  | pair a b iha ihb =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    simp [Val.containsBorrowShrRes, iha hclear.1, ihb hclear.2]
  | _ => cases hclear

theorem EvalValDefault.exists_of_isAnonClearable (Ω : State) (ρ : HLLCEnv) {v : Val}
    (hclear : v.isAnonClearable = Bool.true) :
    ∃ hv?, EvalValDefault Ω ρ v hv? :=
  EvalValDefault.exists ρ v fun ℓ hc => by
    rw [Val.containsBorrowShrRes_false_of_isAnonClearable hclear ℓ] at hc; cases hc

theorem ToAbsSourceExpr.exists_of_wf {S : EnvState} (hS : S.WF) {u : Unnamed} {v : Val}
    (hlook : S (.unnamed u) = some v) :
    ∃ e_src, ToAbsSourceExpr S.Ω S.ρ u v e_src := by
  cases hb : v.isBot with
  | false =>
    obtain ⟨hv, hρ, _⟩ := hS.val_coherent (.unnamed u) v hlook hb
    exact ⟨.val hv, .bound hρ⟩
  | true =>
    cases hρ : S.ρ.lookup? (anonVar u) with
    | some hv => exact ⟨.val hv, .bound hρ⟩
    | none => exact ⟨.val (defaultHLLCVal v.ty), .unbound hb hρ⟩

@[simp]
theorem HLLC.Expr.substMany_val (w : HLLC.Val) (ρ : HLLCEnv) :
    (HLLC.Expr.val w).substMany ρ = .val w := by
  induction ρ with
  | nil => rfl
  | cons p tl ih => exact ih

theorem HLLC.Expr.substMany_var (y : Var) (ρ : HLLCEnv) :
    (HLLC.Expr.var y).substMany ρ =
      match ρ.lookup? y with | some v => .val v | none => .var y := by
  induction ρ with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨x, v⟩
    simp only [HLLC.Expr.substMany, List.foldl_cons, HLLC.Expr.subst, HLLCEnv.lookup?]
    by_cases h : x = y
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact HLLC.Expr.substMany_val v tl
    · have hyx : (y == x) = Bool.false := beq_false_of_ne (Ne.symm h)
      simp only [h, hyx, ↓reduceIte]; exact ih

@[simp]
theorem HLLC.Expr.substMany_app (ef ea : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.app ef ea).substMany ρ = .app (ef.substMany ρ) (ea.substMany ρ) := by
  induction ρ generalizing ef ea with
  | nil => rfl
  | cons p tl ih => exact ih (ef.subst p.1 p.2) (ea.subst p.1 p.2)

theorem StateRelMEnv.of_set_bot {S : EnvState} {Ω : State} {u : Unnamed} {τ : Ty}
    (hΩ : S.Ω = Ω.set (.unnamed u) (.bot τ)) (hfresh : Ω (.unnamed u) = none) :
    StateRelMEnv 0 S (S.stepTo Ω (S.ρ.erase (anonVar u))) := by
  have hlook : S (.unnamed u) = some (.bot τ) := by
    change S.Ω (.unnamed u) = some (.bot τ); rw [hΩ]; exact Ω.set_self (.unnamed u) (.bot τ)
  have hsrc : ∃ e_src, ToAbsSourceExpr S.Ω S.ρ u (.bot τ) e_src := by
    cases hρ : S.ρ.lookup? (anonVar u) with
    | some hv => exact ⟨.val hv, .bound hρ⟩
    | none => exact ⟨.val (defaultHLLCVal (Val.bot τ).ty), .unbound rfl hρ⟩
  obtain ⟨e_src, hsrc⟩ := hsrc
  have hstep := StateRelMEnv.toAbs hlook hsrc (.empty rfl) (by simp) (by rintro _ ⟨⟩)
  have hEq : (S.Ω.erase (.unnamed u)).pushAbsList [] = Ω := by
    rw [hΩ, State.erase_set_of_none hfresh]; simp [State.pushAbsList]
  rwa [hEq] at hstep

theorem StateRelMEnv.rename_unnamed {S : EnvState} {Ω : State} {u₁ u₂ : Unnamed} {v : Val}
    (hS : S.WF) (hΩ : S.Ω = Ω.set (.unnamed u₁) v)
    (hu₁ : Ω (.unnamed u₁) = none) (hu₂ : Ω (.unnamed u₂) = none)
    (hnoOuter : v.hasOuterLoan = Bool.false) :
    ∃ ρ', StateRelMEnv 0 S (S.stepTo (Ω.set (.unnamed u₂) v) ρ') ∧
      (∀ σ, ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ'.lookup? (backVar a) = S.ρ.lookup? (backVar a)) := by
  by_cases heq : u₁ = u₂
  · subst heq
    refine ⟨S.ρ, ?_, fun _ => rfl, fun _ => rfl⟩
    rcases S with ⟨_, ρ⟩; dsimp only [EnvState.stepTo] at hΩ ⊢; subst hΩ; exact .refl _
  · have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun h => heq (Ident.unnamed.inj h)
    cases hb : v.isBot with
    | true =>
      cases v <;> simp [Val.isBot] at hb
      rename_i τ
      have h₁ := StateRelMEnv.of_set_bot hΩ hu₁
      have h₂ : StateRelMEnv 0 (S.stepTo Ω (S.ρ.erase (anonVar u₁)))
          (S.stepTo (Ω.set (.unnamed u₂) (.bot τ))
            ((S.ρ.erase (anonVar u₁)).set (anonVar u₂) (defaultHLLCVal τ))) :=
        StateRelMEnv.anonValue hu₂ rfl (.bot τ)
      refine ⟨_, h₁.trans_zero_right h₂, fun σ => ?_, fun a => ?_⟩
      · simp [(anonVar_ne_symVar u₂ σ).symm, (anonVar_ne_symVar u₁ σ).symm]
      · simp [(anonVar_ne_backVar u₂ a).symm, (anonVar_ne_backVar u₁ a).symm]
    | false =>
      have hlook₁ : S.lookup (.id (.unnamed u₁)) = some v := by
        change S.Ω (.unnamed u₁) = some v; rw [hΩ]; exact Ω.set_self (.unnamed u₁) v
      obtain ⟨hv?, heval⟩ := EvalHoleOrVal.exists_of_wf hS (.id (.unnamed u₁))
        fun ℓ hc => containsBorrowShrRes_of_lookup hlook₁ hc
      have hupd₁ : S.Ω.update (.id (.unnamed u₁)) (.bot v.ty) = some (Ω.set (.unnamed u₁) (.bot v.ty)) := by
        rw [hΩ]; simp [State.update, State.set_set_self]
      have hfresh₂ : (Ω.set (.unnamed u₁) (.bot v.ty)) (.unnamed u₂) = none := by
        rw [State.set_ne _ _ hne.symm, hu₂]
      have href : RefreshHoleRootEnv ((Ω.set (.unnamed u₁) (.bot v.ty)).set (.unnamed u₂) v)
          (.id (.unnamed u₁)) (S.ρ.setOpt (anonVar u₂) hv?) (S.ρ.setOpt (anonVar u₂) hv?) :=
        .someRoot rfl (.inactive (.inr ⟨.bot v.ty, by rw [State.set_ne _ _ hne, State.set_self], rfl⟩))
      have hstep₁ : StateRelMEnv 0 S
          (S.stepTo ((Ω.set (.unnamed u₁) (.bot v.ty)).set (.unnamed u₂) v) (S.ρ.setOpt (anonVar u₂) hv?)) :=
        .moveValue hlook₁ hnoOuter rfl rfl hupd₁ hfresh₂ heval href
          (Val.sizeof_ty v).symm hb (eqUpToRegions_stateValTy_iff.mpr (.refl _))
      have hcomm : (Ω.set (.unnamed u₁) (.bot v.ty)).set (.unnamed u₂) v =
          (Ω.set (.unnamed u₂) v).set (.unnamed u₁) (.bot v.ty) :=
        State.set_set_comm Ω (.bot v.ty) v hne
      have hfresh₁' : (Ω.set (.unnamed u₂) v) (.unnamed u₁) = none := by
        rw [State.set_ne _ _ hne, hu₁]
      have hstep₂ := StateRelMEnv.of_set_bot
        (S := S.stepTo ((Ω.set (.unnamed u₁) (.bot v.ty)).set (.unnamed u₂) v) (S.ρ.setOpt (anonVar u₂) hv?))
        hcomm hfresh₁'
      refine ⟨_, hstep₁.trans_zero_right hstep₂, fun σ => ?_, fun a => ?_⟩
      · simp [(anonVar_ne_symVar u₁ σ).symm, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₂ σ).symm]
      · simp [(anonVar_ne_backVar u₁ a).symm, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₂ a).symm]

theorem StateRelMEnv.rename_mutBorrow_sym {S : EnvState} {Ω : State}
    {u : Unnamed} {ℓ : Loan} {σ₁ σ₂ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hΩ : S.Ω = Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ)))
    (hfresh : S.FreshSym σ₂) (hlook_σ₁ : S.ρ.lookup? (symVar σ₁) = some hv) :
    StateRelMEnv 0 S
      (S.stepTo (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₂ τ))) (S.ρ.set (symVar σ₂) hv)) := by
  have hlook : S.lookup (.step (.id (.unnamed u)) .borrowMut) = some (.sym σ₁ τ) := by
    change S.Ω.lookup _ = _; rw [hΩ]; simp [State.lookup]
  have hupd : S.Ω.update (.step (.id (.unnamed u)) .borrowMut) (.sym σ₂ τ) =
      some (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₂ τ))) := by
    rw [hΩ]; simp [State.update, State.lookup, State.set_set_self]
  have huniq : (Hole.step (.id (.unnamed u)) .borrowMut).UniqueAbsIn S.Ω := trivial
  exact .toSymbolic hlook rfl hfresh hupd (hlook_σ₁ ▸ .sym σ₁ τ) rfl rfl huniq

/-! ### Value Predicate Lemmas under `Val.lookup` and `Val.update` -/

namespace Val

theorem isPlainVal_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isPlainVal = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [isPlainVal] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [isPlainVal] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [isPlainVal] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [isPlainVal] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := ih hbor; simp [isPlainVal] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := ih hloan; simp [isPlainVal] at hp

theorem isPlainVal_update {v w v' : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hw : w.isPlainVal = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.isPlainVal = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := isPlainVal_of_lookup hv hpair
      simp [isPlainVal] at hp
      exact ih (by simp [isPlainVal, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := isPlainVal_of_lookup hv hpair
      simp [isPlainVal] at hp
      exact ih (by simp [isPlainVal, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isPlainVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isPlainVal, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := isPlainVal_of_lookup hv hbor
      simp [isPlainVal] at hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := isPlainVal_of_lookup hv hloan
      simp [isPlainVal] at hp

theorem hasNoLoansOrBorrows_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (hlook : v.lookup vh = some u) :
    u.hasNoLoansOrBorrows = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [hasNoLoansOrBorrows] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [hasNoLoansOrBorrows] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [hasNoLoansOrBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [hasNoLoansOrBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := ih hbor; simp [hasNoLoansOrBorrows] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := ih hloan; simp [hasNoLoansOrBorrows] at hp

theorem hasNoLoansOrBorrows_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (hw : w.hasNoLoansOrBorrows = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.hasNoLoansOrBorrows = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := hasNoLoansOrBorrows_of_lookup hv hpair
      simp [hasNoLoansOrBorrows] at hp
      exact ih (by simp [hasNoLoansOrBorrows, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := hasNoLoansOrBorrows_of_lookup hv hpair
      simp [hasNoLoansOrBorrows] at hp
      exact ih (by simp [hasNoLoansOrBorrows, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [hasNoLoansOrBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [hasNoLoansOrBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := hasNoLoansOrBorrows_of_lookup hv hbor
      simp [hasNoLoansOrBorrows] at hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := hasNoLoansOrBorrows_of_lookup hv hloan
      simp [hasNoLoansOrBorrows] at hp

theorem canEndMutBor_update {v w v' : Val} {vh : ValHole}
    (hv : v.canEndMutBor = Bool.true) (hw : w.canEndMutBor = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.canEndMutBor = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := canEndMutBor_of_lookup hv hpair
      simp [canEndMutBor] at hp
      exact ih (by simp [canEndMutBor, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := canEndMutBor_of_lookup hv hpair
      simp [canEndMutBor] at hp
      exact ih (by simp [canEndMutBor, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := canEndMutBor_of_lookup hv hloan
      simp [canEndMutBor] at hp

theorem hasOuterLoan_false_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasOuterLoan = Bool.false) (hw : w.hasOuterLoan = Bool.false)
    (hupd : v.update vh w = some v') :
    v'.hasOuterLoan = Bool.false := by
  induction v generalizing vh v' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd; cases δ₀ <;> simp at hupd
  | loanShr _ _ =>
    simp [hasOuterLoan] at hv
  | borrowMut ℓ v₀ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      obtain ⟨v₀', _, rfl⟩ := hupd
      rfl
  | left v₀ τ₁ ih =>
    simp [hasOuterLoan] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simp [hasOuterLoan, ih hv hupd₀]
  | right v₀ τ₀ ih =>
    simp [hasOuterLoan] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simp [hasOuterLoan, ih hv hupd₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [hasOuterLoan, Bool.or_eq_false_iff] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        simp [hasOuterLoan, ih₀ hv.1 hupd₀, hv.2]
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        simp [hasOuterLoan, hv.1, ih₁ hv.2 hupd₁]

theorem containsSym_of_lookup {v u : Val} {vh : ValHole} {σ : SymId}
    (hlook : v.lookup vh = some u) (hcon : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsSym, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsSym, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan hcon

theorem containsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan hcon

theorem containsLoan_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hcon : v'.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true ∨ w.containsLoan ℓ = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact Or.inr hcon
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [containsLoan, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hv₀ | hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [containsLoan, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hbor
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hbor (by simp [containsLoan, hℓ₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hloan
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hloan (by simp [containsLoan, hℓ₀]))
        · exact Or.inr hw

theorem containsSym_of_update {v w v' : Val} {vh : ValHole} {σ : SymId}
    (hupd : v.update vh w = some v') (hcon : v'.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact Or.inr hcon
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsSym, Bool.or_eq_true] at hw
        rcases hw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [containsSym, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsSym, Bool.or_eq_true] at hw
        rcases hw with hv₀ | hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [containsSym, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon

theorem containsBorrowShrRes_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hcon : v'.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true ∨ w.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact Or.inr hcon
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsBorrowShrRes, Bool.or_eq_true] at hw
        rcases hw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [containsBorrowShrRes, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsBorrowShrRes, Bool.or_eq_true] at hw
        rcases hw with hv₀ | hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [containsBorrowShrRes, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon

theorem containsBorrowShrRes_of_lookup_false_update {v u w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsBorrowShrRes ℓ = Bool.false)
    (hv : v.containsBorrowShrRes ℓ = Bool.true) :
    v'.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup] at hlook
    subst hlook
    rw [hu] at hv
    contradiction
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₁ : v₁.containsBorrowShrRes ℓ = Bool.true
      · have hcon : (Val.pair w v₁).containsBorrowShrRes ℓ = Bool.true := by
          simp [containsBorrowShrRes, hv₁]
        exact containsBorrowShrRes_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₁
        exact ih hpair hupd (by simp [containsBorrowShrRes, hu, hv₁])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₀ : v₀.containsBorrowShrRes ℓ = Bool.true
      · have hcon : (Val.pair v₀ w).containsBorrowShrRes ℓ = Bool.true := by
          simp [containsBorrowShrRes, hv₀]
        exact containsBorrowShrRes_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₀
        exact ih hpair hupd (by simp [containsBorrowShrRes, hv₀, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook; rw [hleft] at hupd
      exact ih hleft hupd (by simp [containsBorrowShrRes, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook; rw [hright] at hupd
      exact ih hright hupd (by simp [containsBorrowShrRes, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook; rw [hbor] at hupd
      exact ih hbor hupd (by simp [containsBorrowShrRes, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook; rw [hloan] at hupd
      exact ih hloan hupd (by simp [containsBorrowShrRes, hu])

theorem containsLoan_of_lookup_false_update {v u w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsLoan ℓ = Bool.false)
    (hv : v.containsLoan ℓ = Bool.true) :
    v'.containsLoan ℓ = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup] at hlook
    subst hlook
    rw [hu] at hv
    contradiction
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₁ : v₁.containsLoan ℓ = Bool.true
      · have hcon : (Val.pair w v₁).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hv₁]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₁
        exact ih hpair hupd (by simp [containsLoan, hu, hv₁])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₀ : v₀.containsLoan ℓ = Bool.true
      · have hcon : (Val.pair v₀ w).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hv₀]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₀
        exact ih hpair hupd (by simp [containsLoan, hv₀, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook; rw [hleft] at hupd
      exact ih hleft hupd (by simp [containsLoan, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook; rw [hright] at hupd
      exact ih hright hupd (by simp [containsLoan, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook; rw [hbor] at hupd
      by_cases hℓ₀ : (ℓ == ℓ₀) = Bool.true
      · have hcon : (Val.borrowMut ℓ₀ w).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hℓ₀]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hℓ₀
        exact ih hbor hupd (by simp [containsLoan, hℓ₀, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook; rw [hloan] at hupd
      by_cases hℓ₀ : (ℓ == ℓ₀) = Bool.true
      · have hcon : (Val.loanShr ℓ₀ w).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hℓ₀]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hℓ₀
        exact ih hloan hupd (by simp [containsLoan, hℓ₀, hu])

theorem containsSym_of_lookup_false_update {v u w v' : Val} {vh : ValHole} {σ : SymId}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsSym σ = Bool.false)
    (hv : v.containsSym σ = Bool.true) :
    v'.containsSym σ = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup] at hlook
    subst hlook
    rw [hu] at hv
    contradiction
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₁ : v₁.containsSym σ = Bool.true
      · have hcon : (Val.pair w v₁).containsSym σ = Bool.true := by
          simp [containsSym, hv₁]
        exact containsSym_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₁
        exact ih hpair hupd (by simp [containsSym, hu, hv₁])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₀ : v₀.containsSym σ = Bool.true
      · have hcon : (Val.pair v₀ w).containsSym σ = Bool.true := by
          simp [containsSym, hv₀]
        exact containsSym_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₀
        exact ih hpair hupd (by simp [containsSym, hv₀, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook; rw [hleft] at hupd
      exact ih hleft hupd (by simp [containsSym, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook; rw [hright] at hupd
      exact ih hright hupd (by simp [containsSym, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook; rw [hbor] at hupd
      exact ih hbor hupd (by simp [containsSym, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook; rw [hloan] at hupd
      exact ih hloan hupd (by simp [containsSym, hu])

end Val

/-! ### State-Level Lookup/Update Lemmas for `FreshLoan`, `FreshSym`, `FreshAbsId`, and `containsBorrowShrRes` -/

namespace State

theorem containsSym_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hcon : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [lookup_append hlook₀] at hlook
    have hcon₀ := Val.containsSym_of_lookup hlook hcon
    cases hr : h.root with
    | id id =>
      rw [hr] at hlook₀
      exact Or.inl ⟨id, v₀, hlook₀, hcon₀⟩
    | abs absId idx =>
      rw [hr] at hlook₀
      simp only [Hole.ofRoot, lookup] at hlook₀
      cases hA : Ω.findAbs? absId with
      | none => simp [hA] at hlook₀
      | some A =>
        simp only [hA] at hlook₀
        have hmem_v₀ : v₀ ∈ A.vals := List.mem_of_getElem? hlook₀
        have ⟨hmem_A, _⟩ := mem_abs_of_findAbs? hA
        exact Or.inr ⟨A, hmem_A, List.any_eq_true.mpr ⟨v₀, hmem_v₀, hcon₀⟩⟩

theorem containsBorrowShrRes_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [lookup_append hlook₀] at hlook
    have hcon₀ := Val.containsBorrowShrRes_of_lookup hlook hcon
    cases hr : h.root with
    | id id =>
      rw [hr] at hlook₀
      exact Or.inl ⟨id, v₀, hlook₀, hcon₀⟩
    | abs absId idx =>
      rw [hr] at hlook₀
      simp only [Hole.ofRoot, lookup] at hlook₀
      cases hA : Ω.findAbs? absId with
      | none => simp [hA] at hlook₀
      | some A =>
        simp only [hA] at hlook₀
        have hmem_v₀ : v₀ ∈ A.vals := List.mem_of_getElem? hlook₀
        have ⟨hmem_A, _⟩ := mem_abs_of_findAbs? hA
        exact Or.inr ⟨A, hmem_A, List.any_eq_true.mpr ⟨v₀, hmem_v₀, hcon₀⟩⟩

theorem FreshSym.containsSym_false_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some u) :
    u.containsSym σ = Bool.false := by
  cases hcon : u.containsSym σ
  · rfl
  · exact False.elim (hfresh (containsSym_of_lookup hlook hcon))

theorem not_containsBorrowShrRes_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (hlook : Ω.lookup h = some u) :
    u.containsBorrowShrRes ℓ = Bool.false := by
  cases hcon : u.containsBorrowShrRes ℓ
  · rfl
  · exact False.elim (hno (containsBorrowShrRes_of_lookup hlook hcon))

theorem mem_of_mem_set {α : Type _} {l : List α} {idx : Nat} {w x : α}
    (h : x ∈ l.set idx w) : x = w ∨ x ∈ l := by
  induction l generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.set] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem hd htl)
    | succ i =>
      simp only [List.set] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inr (.head tl)
      · rcases ih htl with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem hd hmem)

theorem containsLoan_of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hcon : Ω'.containsLoan ℓ) :
    Ω.containsLoan ℓ ∨ w.containsLoan ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨A, hA, hcon'⟩
    · simp only [set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; exact Or.inr hcon'
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon'⟩)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hcon'⟩
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
      · simp only [updateAbsVals, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        split at hcon'
        · simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon'
          obtain ⟨v', hv', hcon_v'⟩ := hcon'
          rcases mem_of_mem_set hv' with rfl | hmem_A
          · exact Or.inr hcon_v'
          · have ⟨hA_mem, _⟩ := mem_abs_of_findAbs? hfind
            exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v', hmem_A, hcon_v'⟩⟩)
        · exact Or.inl (Or.inr ⟨B₀, hB₀, hcon'⟩)
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [Val.containsLoan, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [Val.containsLoan, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [Val.containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hbor
      rcases ih hupd hcon with hΩ | hbor_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hbor_con
        rcases hbor_con with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hbor (by simp [Val.containsLoan, hℓ₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hloan
      rcases ih hupd hcon with hΩ | hloan_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hloan_con
        rcases hloan_con with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hloan (by simp [Val.containsLoan, hℓ₀]))
        · exact Or.inr hw

theorem containsSym_of_update {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hupd : Ω.update h w = some Ω') (hcon : Ω'.containsSym σ) :
    Ω.containsSym σ ∨ w.containsSym σ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨A, hA, hcon'⟩
    · simp only [set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; exact Or.inr hcon'
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon'⟩)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hcon'⟩
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
      · simp only [updateAbsVals, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        split at hcon'
        · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon'
          obtain ⟨v', hv', hcon_v'⟩ := hcon'
          rcases mem_of_mem_set hv' with rfl | hmem_A
          · exact Or.inr hcon_v'
          · have ⟨hA_mem, _⟩ := mem_abs_of_findAbs? hfind
            exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v', hmem_A, hcon_v'⟩⟩)
        · exact Or.inl (Or.inr ⟨B₀, hB₀, hcon'⟩)
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [Val.containsSym, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [Val.containsSym, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon

theorem containsBorrowShrRes_of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hcon : Ω'.containsBorrowShrRes ℓ) :
    Ω.containsBorrowShrRes ℓ ∨ w.containsBorrowShrRes ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨A, hA, hcon'⟩
    · simp only [set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; exact Or.inr hcon'
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon'⟩)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hcon'⟩
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
      · simp only [updateAbsVals, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        split at hcon'
        · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon'
          obtain ⟨v', hv', hcon_v'⟩ := hcon'
          rcases mem_of_mem_set hv' with rfl | hmem_A
          · exact Or.inr hcon_v'
          · have ⟨hA_mem, _⟩ := mem_abs_of_findAbs? hfind
            exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v', hmem_A, hcon_v'⟩⟩)
        · exact Or.inl (Or.inr ⟨B₀, hB₀, hcon'⟩)
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon

theorem FreshLoan.of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsLoan ℓ = Bool.false) :
    Ω'.FreshLoan ℓ := by
  intro hcon
  rcases containsLoan_of_update hupd hcon with hΩ | hw'
  · exact hfresh hΩ
  · rw [hw] at hw'; contradiction

theorem FreshSym.of_update {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsSym σ = Bool.false) :
    Ω'.FreshSym σ := by
  intro hcon
  rcases containsSym_of_update hupd hcon with hΩ | hw'
  · exact hfresh hΩ
  · rw [hw] at hw'; contradiction

theorem not_containsBorrowShrRes_of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  intro hcon
  rcases containsBorrowShrRes_of_update hupd hcon with hΩ | hw'
  · exact hno hΩ
  · rw [hw] at hw'; contradiction

end State

/-! ## Section 2: `ToAbs` and `MergeAbs` Structural Lemmas -/

theorem Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv
    simp [Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv


theorem ToAbs.containsLoan_imp {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) {A : RegionAbs} (hA : A ∈ As) {ℓ : Loan}
    (hcon : A.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction h generalizing A with
  | empty _ => nomatch hA
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA
    subst hA
    simpa [RegionAbs.containsLoan] using hcon
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsLoan] using ih hA hcon
  | pair _ _ _ ih_l ih_r =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [Val.containsLoan, ih_l hl hcon]
    · simp [Val.containsLoan, ih_r hr hcon]
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA
    subst hA
    simp only [RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true] at hcon
    rcases hcon with hhead | htail
    · simp only [Val.containsLoan, Bool.or_false] at hhead
      simp [Val.containsLoan, hhead]
    · simp only [List.any_eq_true, List.mem_flatMap] at htail
      obtain ⟨w, ⟨B, hB, hw⟩, hcon_w⟩ := htail
      have hB_con : B.containsLoan ℓ = Bool.true :=
        List.any_eq_true.mpr ⟨w, hw, hcon_w⟩
      simp [Val.containsLoan, ih hB hB_con]

theorem ToAbs.containsSym_imp {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) {A : RegionAbs} (hA : A ∈ As) {σ : SymId}
    (hcon : A.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction h generalizing A with
  | empty _ => nomatch hA
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA
    subst hA
    simpa [RegionAbs.containsSym] using hcon
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsSym] using ih hA hcon
  | pair _ _ _ ih_l ih_r =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [Val.containsSym, ih_l hl hcon]
    · simp [Val.containsSym, ih_r hr hcon]
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA
    subst hA
    simp only [RegionAbs.containsSym, List.any_cons, Bool.or_eq_true] at hcon
    rcases hcon with hhead | htail
    · simp [Val.containsSym] at hhead
    · simp only [List.any_eq_true, List.mem_flatMap] at htail
      obtain ⟨w, ⟨B, hB, hw⟩, hcon_w⟩ := htail
      have hB_con : B.containsSym σ = Bool.true :=
        List.any_eq_true.mpr ⟨w, hw, hcon_w⟩
      simpa [Val.containsSym] using ih hB hB_con

theorem ToAbs.containsBorrowShrRes_iff {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (ℓ : Loan) :
    (∃ A ∈ As, A.containsBorrowShrRes ℓ = Bool.true) ↔ v.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | empty hplain =>
    simp [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain ℓ]
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ ih_l ih_r =>
    simp only [List.mem_append, Val.containsBorrowShrRes, Bool.or_eq_true, ← ih_l, ← ih_r]
    constructor
    · rintro ⟨A, hl | hr, hcon⟩
      · exact Or.inl ⟨A, hl, hcon⟩
      · exact Or.inr ⟨A, hr, hcon⟩
    · rintro (⟨A, hl, hcon⟩ | ⟨A, hr, hcon⟩)
      · exact ⟨A, Or.inl hl, hcon⟩
      · exact ⟨A, Or.inr hr, hcon⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton, exists_eq_left, RegionAbs.containsBorrowShrRes,
      List.any_cons, Val.containsBorrowShrRes, Bool.false_or, ← ih]
    simp only [List.any_eq_true, List.mem_flatMap]
    constructor
    · rintro ⟨w, ⟨B, hB, hw⟩, hcon⟩
      exact ⟨B, hB, w, hw, hcon⟩
    · rintro ⟨B, hB, w, hw, hcon_w⟩
      exact ⟨w, ⟨B, hB, hw⟩, hcon_w⟩

theorem MergeAbs.regions {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) :
    A.regions = A₀.regions ++ A₁.regions := by
  induction h with
  | union _ _ _ => rfl
  | mutCancel _ _ _ ih => exact ih
  | sharedCancel _ _ _ ih => exact ih

theorem MergeAbs.containsLoan_imp {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A.containsLoan ℓ = Bool.true) :
    A₀.containsLoan ℓ = Bool.true ∨ A₁.containsLoan ℓ = Bool.true := by
  obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
  rcases h.vals_subset hw with h₀ | h₁
  · exact Or.inl (List.any_eq_true.mpr ⟨w, h₀, hcon_w⟩)
  · exact Or.inr (List.any_eq_true.mpr ⟨w, h₁, hcon_w⟩)

theorem MergeAbs.containsSym_imp {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {σ : SymId} (hcon : A.containsSym σ = Bool.true) :
    A₀.containsSym σ = Bool.true ∨ A₁.containsSym σ = Bool.true := by
  obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
  rcases h.vals_subset hw with h₀ | h₁
  · exact Or.inl (List.any_eq_true.mpr ⟨w, h₀, hcon_w⟩)
  · exact Or.inr (List.any_eq_true.mpr ⟨w, h₁, hcon_w⟩)

theorem MergeAbs.containsBorrowShrRes_imp {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A.containsBorrowShrRes ℓ = Bool.true) :
    A₀.containsBorrowShrRes ℓ = Bool.true ∨ A₁.containsBorrowShrRes ℓ = Bool.true := by
  obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
  rcases h.vals_subset hw with h₀ | h₁
  · exact Or.inl (List.any_eq_true.mpr ⟨w, h₀, hcon_w⟩)
  · exact Or.inr (List.any_eq_true.mpr ⟨w, h₁, hcon_w⟩)

theorem MergeAbs.loanShr_mem_left {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} {v : Val} (hmem : .loanShr ℓ v ∈ A₀.vals) :
    .loanShr ℓ v ∈ A.vals := by
  induction h with
  | union A₀ A₁ _ =>
    exact List.mem_append_left _ hmem
  | @mutCancel A₀ A₁ A ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ _ _ ih =>
    apply ih
    rw [hvals₀] at hmem
    rcases List.mem_append.mp hmem with hpre_mid | hsuf
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · exact List.mem_append_left _ hpre
      · simp at hmid
    · exact List.mem_append_right _ hsuf
  | sharedCancel _ _ _ ih =>
    exact ih hmem

theorem MergeAbs.containsBorrowShrRes_of_left {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A₀.containsBorrowShrRes ℓ = Bool.true) :
    A.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | union A₀ A₁ _ =>
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hw, hcon_w⟩
  | @mutCancel A₀ A₁ A ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ _ _ ih =>
    apply ih
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    rw [hvals₀] at hw
    rcases List.mem_append.mp hw with hpre_mid | hsuf
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hpre, hcon_w⟩
      · simp only [List.mem_singleton] at hmid
        subst hmid; simp [Val.containsBorrowShrRes] at hcon_w
    · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hsuf, hcon_w⟩
  | sharedCancel _ _ _ ih =>
    exact ih hcon

theorem MergeAbs.containsBorrowShrRes_of_right {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A₁.containsBorrowShrRes ℓ = Bool.true) :
    A.containsBorrowShrRes ℓ = Bool.true ∨ ∃ v, .loanShr ℓ v ∈ A₀.vals := by
  induction h with
  | union A₀ A₁ _ =>
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    exact Or.inl (List.any_eq_true.mpr ⟨w, List.mem_append_right _ hw, hcon_w⟩)
  | @mutCancel A₀ A₁ A ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hcon' : ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
      obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
      rw [hvals₁] at hw
      rcases List.mem_append.mp hw with hpre_mid | hsuf
      · rcases List.mem_append.mp hpre_mid with hpre | hmid
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hpre, hcon_w⟩
        · simp only [List.mem_singleton] at hmid
          subst hmid; simp [Val.containsBorrowShrRes] at hcon_w
      · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hsuf, hcon_w⟩
    rcases ih hcon' with hA | ⟨v, hv⟩
    · exact Or.inl hA
    · right
      refine ⟨v, ?_⟩
      rw [hvals₀]
      rcases List.mem_append.mp hv with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
  | @sharedCancel A₀ A₁ A ℓ' τ v₀ pre₁ suf₁ hloan hvals₁ _ ih =>
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    rw [hvals₁] at hw
    rcases List.mem_append.mp hw with hpre_mid | hsuf
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · exact ih (List.any_eq_true.mpr ⟨w, List.mem_append_left _ hpre, hcon_w⟩)
      · simp only [List.mem_singleton] at hmid
        subst hmid
        simp only [Val.containsBorrowShrRes] at hcon_w
        have hEq : ℓ = ℓ' := eq_of_beq hcon_w
        subst hEq
        exact Or.inr ⟨v₀, hloan⟩
    · exact ih (List.any_eq_true.mpr ⟨w, List.mem_append_right _ hsuf, hcon_w⟩)

/-! ## Section 3: `ReleaseAbsValsMin` and `ReleaseAbsValsHLLC` Commutation Lemmas -/

/-- Bounded version of `ReleaseAbsValsHLLC` where all chosen anonymous variable IDs `u`
    and symbolic value IDs `σ` satisfy `bound < u` and `bound < σ`. -/
inductive ReleaseAbsValsMin (bound : Nat) :
    State → List Val → State → List (Unnamed × SymId × Ty) → List (Unnamed × Loan × Ty) → Prop where
  | nil (Ω : State) :
      ReleaseAbsValsMin bound Ω [] Ω [] []
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) :
      ReleaseAbsValsMin bound Ω (v :: vs) Ω' pairs shrPairs
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {τ : Ty} {vs : List Val} {u : Unnamed}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hgt : bound < u)
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsValsMin bound (Ω.set (.unnamed u) (.borrowShr ℓ τ)) vs Ω' pairs shrPairs) :
      ReleaseAbsValsMin bound Ω (.borrowShr ℓ τ :: vs) Ω' pairs ((u, ℓ, τ) :: shrPairs)
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hgtAnon : bound < u)
      (hgtSym : bound < σ)
      (hfreshAnon : Ω (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsValsMin bound (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω' pairs shrPairs)
      (hsize : v'.sizeof = τ.sizeof := by rfl)
      (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.isPlainOrIgnored = Bool.true := by rfl) :
      ReleaseAbsValsMin bound Ω (.borrowMut ℓ v' :: vs) Ω' ((u, σ, τ) :: pairs) shrPairs

theorem ReleaseAbsValsMin.to_releaseAbsValsHLLC {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) :
    ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs := by
  induction h with
  | nil Ω => exact .nil Ω
  | plain hplain _ ih => exact .plain hplain ih
  | sharedBorrow _ hfresh _ ih => exact .sharedBorrow hfresh ih
  | mutBorrow _ _ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    exact .mutBorrow hfreshAnon hfreshSym ih hsize hty hv'

theorem ReleaseAbsValsMin.mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin b₂ Ω vs Ω' pairs shrPairs) :
    ReleaseAbsValsMin b₁ Ω vs Ω' pairs shrPairs := by
  induction h with
  | nil Ω => exact .nil Ω
  | plain hplain _ ih => exact .plain hplain ih
  | sharedBorrow hgt hfresh _ ih =>
    exact .sharedBorrow (Nat.lt_of_le_of_lt hle hgt) hfresh ih
  | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    exact .mutBorrow (Nat.lt_of_le_of_lt hle hgtAnon) (Nat.lt_of_le_of_lt hle hgtSym)
      hfreshAnon hfreshSym ih hsize hty hv'

theorem ReleaseAbsValsMin.pairs_gt_bound {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    {u : Unnamed} {σ : SymId} {τ : Ty} (hmem : (u, σ, τ) ∈ pairs) :
    bound < u ∧ bound < σ := by
  induction h with
  | nil _ => cases hmem
  | plain _ _ ih | sharedBorrow _ _ _ ih => exact ih hmem
  | mutBorrow hgtAnon hgtSym _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl, rfl⟩ | htl
    · exact ⟨hgtAnon, hgtSym⟩
    · exact ih htl

/-- Extract the anonymous variable ID of an `Ident` (`0` for named variables). -/
def Ident.unnamedId : Ident → Nat
  | .var _ => 0
  | .unnamed u => u

/-- Extract the anonymous variable ID of a `HoleRoot` (`0` for named variables or abstractions). -/
def HoleRoot.unnamedId : HoleRoot → Nat
  | .id i => i.unnamedId
  | .abs _ _ => 0

theorem Ident.ne_unnamed_of_unnamedId_le {id : Ident} {bound : Nat} {u : Unnamed}
    (hid : id.unnamedId ≤ bound) (hgt : bound < u) :
    id ≠ .unnamed u := by
  intro hEq
  subst hEq
  exact Nat.not_lt.mpr hid hgt

theorem HoleRoot.ne_unnamed_of_unnamedId_le {r : HoleRoot} {bound : Nat} {u : Unnamed}
    (hr : r.unnamedId ≤ bound) (hgt : bound < u) :
    r ≠ .id (.unnamed u) := by
  intro hEq
  subst hEq
  exact Nat.not_lt.mpr hr hgt

theorem State.set_erase_of_eq {Ω : State} {id : Ident} {v : Val} (h : Ω id = some v) :
    (Ω.erase id).set id v = Ω := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.erase_apply]
    split
    · rename_i heq
      rw [eq_of_beq heq]
      exact h.symm
    · rfl
  · rfl

theorem ReleaseAbsValsMin.apply_le_bound {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {id : Ident}
    (hid : id.unnamedId ≤ bound) :
    Ω' id = Ω id := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ Ω₁ ℓ τ _ u _ _ hgt _ _ ih =>
    have hne : id ≠ .unnamed u := Ident.ne_unnamed_of_unnamedId_le hid hgt
    rw [ih, State.set_ne Ω₀ _ hne]
  | @mutBorrow Ω₀ Ω₁ ℓ v' _ u σ τ _ _ hgtAnon _ _ _ _ _ _ _ ih =>
    have hne : id ≠ .unnamed u := Ident.ne_unnamed_of_unnamedId_le hid hgtAnon
    rw [ih, State.set_ne Ω₀ _ hne]

theorem ReleaseAbsValsMin.abs_eq {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) :
    Ω'.abs = Ω.abs :=
  h.to_releaseAbsValsHLLC.abs_eq

theorem ReleaseAbsValsMin.uniqueAbsAt_iff {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) (a : AbsId) :
    Ω'.UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp [State.UniqueAbsAt, h.abs_eq]

theorem ReleaseAbsValsMin.uniqueAbsIn_iff {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) (h₀ : Hole) :
    h₀.UniqueAbsIn Ω' ↔ h₀.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h₀.absId? with
  | none => exact Iff.rfl
  | some a => exact h.uniqueAbsAt_iff a

theorem ReleaseAbsValsMin.containsSym_false_le_bound {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {σ₀ : SymId} (hσ₀ : σ₀ ≤ bound)
    (hfresh : Ω.FreshSym σ₀) :
    Ω'.FreshSym σ₀ := by
  induction h with
  | nil _ => exact hfresh
  | plain _ _ ih => exact ih hfresh
  | sharedBorrow _ _ _ ih =>
    exact ih (State.FreshSym.of_update (h := .id _) hfresh rfl rfl)
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ _ hgtSym _ _ _ _ _ _ ih =>
    have hne : (σ₀ == σ) = Bool.false :=
      beq_false_of_ne (fun hEq => by subst hEq; exact Nat.not_lt.mpr hσ₀ hgtSym)
    exact ih (State.FreshSym.of_update (h := .id _) hfresh rfl (by simp [Val.containsSym, hne]))

theorem ReleaseAbsValsMin.set_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {id : Ident} {v₀ : Val}
    (hid : id.unnamedId ≤ bound)
    (hsym : v₀.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.set id v₀) vs (Ω'.set id v₀) pairs shrPairs := by
  induction h with
  | nil Ω => exact .nil (Ω.set id v₀)
  | plain hplain _ ih => exact .plain hplain ih
  | @sharedBorrow Ω₀ Ω₁ ℓ τ vs u _ _ hgt hfresh _ ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgt).symm
    have hfresh' : (Ω₀.set id v₀) (.unnamed u) = none := by
      rw [State.set_ne Ω₀ v₀ hne, hfresh]
    exact .sharedBorrow hgt hfresh'
      (by simpa [State.set_set_comm Ω₀ v₀ (.borrowShr ℓ τ) hne.symm] using ih)
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgtAnon).symm
    have hfreshAnon' : (Ω₀.set id v₀) (.unnamed u) = none := by
      rw [State.set_ne Ω₀ v₀ hne, hfreshAnon]
    have hcon_false : v₀.containsSym σ = Bool.false :=
      Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt hsym hgtSym)
    have hfreshSym' : (Ω₀.set id v₀).FreshSym σ :=
      State.FreshSym.of_update (h := .id id) hfreshSym rfl hcon_false
    exact .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym'
      (by simpa [State.set_set_comm Ω₀ v₀ (.borrowMut ℓ (.sym σ τ)) hne.symm] using ih) hsize hty hv'

theorem ReleaseAbsValsMin.erase_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {id : Ident}
    (hid : id.unnamedId ≤ bound) :
    ReleaseAbsValsMin bound (Ω.erase id) vs (Ω'.erase id) pairs shrPairs := by
  induction h with
  | nil Ω => exact .nil (Ω.erase id)
  | plain hplain _ ih => exact .plain hplain ih
  | @sharedBorrow Ω₀ Ω₁ ℓ τ vs u _ _ hgt hfresh _ ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgt).symm
    have hfresh' : (Ω₀.erase id) (.unnamed u) = none := by
      rw [State.erase_ne Ω₀ hne, hfresh]
    exact .sharedBorrow hgt hfresh'
      (by simpa [State.erase_set_ne Ω₀ (.borrowShr ℓ τ) hne] using ih)
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgtAnon).symm
    have hfreshAnon' : (Ω₀.erase id) (.unnamed u) = none := by
      rw [State.erase_ne Ω₀ hne, hfreshAnon]
    have hfreshSym' : (Ω₀.erase id).FreshSym σ := by
      rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
      · simp only [State.erase_apply] at hlook
        split at hlook
        · contradiction
        · exact hfreshSym (Or.inl ⟨id', w, hlook, hcon⟩)
      · exact hfreshSym (Or.inr ⟨A, hA, hcon⟩)
    exact .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym'
      (by simpa [State.erase_set_ne Ω₀ (.borrowMut ℓ (.sym σ τ)) hne] using ih) hsize hty hv'

theorem ReleaseAbsValsMin.lookup_eq {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {h : Hole}
    (hroot : h.root.unnamedId ≤ bound) :
    Ω'.lookup h = Ω.lookup h := by
  induction hrel with
  | nil _ => rfl
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ hgt _ _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgt
    rw [ih, State.lookup_set_ne_root Ω₀ (.borrowShr ℓ τ) hne]
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ hgtAnon _ _ _ _ _ _ _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgtAnon
    rw [ih, State.lookup_set_ne_root Ω₀ (.borrowMut ℓ (.sym σ τ)) hne]

theorem ReleaseAbsValsMin.update_comm {bound : Nat} {Ω Ω' Ω₁ : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω₁)
    (hroot : h.root.unnamedId ≤ bound)
    (hsym : w.maxSym ≤ bound) :
    ∃ Ω'₁, Ω'.update h w = some Ω'₁ ∧ ReleaseAbsValsMin bound Ω₁ vs Ω'₁ pairs shrPairs := by
  induction hrel generalizing Ω₁ with
  | nil _ => exact ⟨Ω₁, hupd, .nil Ω₁⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'₁, hupd', hrel'⟩ := ih hupd
    exact ⟨Ω'₁, hupd', .plain hplain hrel'⟩
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ hgt hfresh _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgt
    have hupd_set : (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)).update h w =
        some (Ω₁.set (.unnamed u) (.borrowShr ℓ τ)) := by
      rw [State.update_set_ne_root Ω₀ (.borrowShr ℓ τ) w hne, hupd]; rfl
    obtain ⟨Ω'₁, hupd', hrel'⟩ := ih hupd_set
    have hfresh' : Ω₁ (.unnamed u) = none := by
      rw [State.update_apply_ne_root hupd hne, hfresh]
    exact ⟨Ω'₁, hupd', .sharedBorrow hgt hfresh' hrel'⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgtAnon
    have hupd_set : (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).update h w =
        some (Ω₁.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) := by
      rw [State.update_set_ne_root Ω₀ (.borrowMut ℓ (.sym σ τ)) w hne, hupd]; rfl
    obtain ⟨Ω'₁, hupd', hrel'⟩ := ih hupd_set
    have hfreshAnon' : Ω₁ (.unnamed u) = none := by
      rw [State.update_apply_ne_root hupd hne, hfreshAnon]
    have hcon_false : w.containsSym σ = Bool.false :=
      Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt hsym hgtSym)
    have hfreshSym' : Ω₁.FreshSym σ :=
      State.FreshSym.of_update hfreshSym hupd hcon_false
    exact ⟨Ω'₁, hupd', .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym' hrel' hsize hty hv'⟩

theorem ReleaseAbsValsMin.updateAll_comm {bound : Nat} {Ω Ω' Ω₁ : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {hs : List Hole} {w : Val}
    (hupds : Ω.updateAll hs w = some Ω₁)
    (hroots : ∀ h ∈ hs, h.root.unnamedId ≤ bound)
    (hsym : w.maxSym ≤ bound) :
    ∃ Ω'₁, Ω'.updateAll hs w = some Ω'₁ ∧ ReleaseAbsValsMin bound Ω₁ vs Ω'₁ pairs shrPairs := by
  induction hs generalizing Ω Ω' with
  | nil =>
    simp only [State.updateAll, Option.some.injEq] at hupds
    subst hupds
    exact ⟨Ω', rfl, hrel⟩
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd : Ω.update h w with
    | none => simp [hupd] at hupds
    | some Ω_mid =>
      simp only [hupd] at hupds
      obtain ⟨Ω'_mid, hupd', hrel_mid⟩ :=
        hrel.update_comm hupd (hroots h (.head hs)) hsym
      rw [hupd']
      exact ih hrel_mid hupds (fun h' hh' => hroots h' (.tail h hh'))

theorem ReleaseAbsValsMin.with_abs {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {abs' : List RegionAbs}
    (habs : ∀ σ, bound < σ →
      (∃ A ∈ abs', A.containsSym σ = Bool.true) →
      (∃ A ∈ Ω.abs, A.containsSym σ = Bool.true)) :
    ReleaseAbsValsMin bound { Ω with abs := abs' } vs { Ω' with abs := abs' } pairs shrPairs := by
  induction hrel with
  | nil Ω₀ => exact .nil { Ω₀ with abs := abs' }
  | plain hplain _ ih => exact .plain hplain (ih habs)
  | sharedBorrow hgt hfresh _ ih =>
    exact .sharedBorrow hgt hfresh (ih habs)
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshSym' : ({ Ω₀ with abs := abs' } : State).FreshSym σ := by
      rintro (⟨id, w, hlook, hcon⟩ | hA)
      · exact hfreshSym (Or.inl ⟨id, w, hlook, hcon⟩)
      · exact hfreshSym (Or.inr (habs σ hgtSym hA))
    exact .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym' (ih habs) hsize hty hv'

theorem EvalVal.exists_of_find_eq {Ω₁ Ω₂ : State} {ρ₁ : HLLCEnv} {w : Val} {hv₁? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ w hv₁?)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (ρ₂ : HLLCEnv) :
    ∃ hv₂?, EvalVal Ω₂ ρ₂ w hv₂? := by
  induction hev with
  | lit l => exact ⟨_, .lit l⟩
  | sym σ τ => exact ⟨_, .sym σ τ⟩
  | pair _ _ ih₀ ih₁ => obtain ⟨_, g₀⟩ := ih₀; obtain ⟨_, g₁⟩ := ih₁; exact ⟨_, .pair g₀ g₁⟩
  | left τ _ ih => obtain ⟨_, g⟩ := ih; exact ⟨_, .left τ g⟩
  | right τ _ ih => obtain ⟨_, g⟩ := ih; exact ⟨_, .right τ g⟩
  | borrowMut ℓ _ ih => obtain ⟨_, g⟩ := ih; exact ⟨_, .borrowMut ℓ g⟩
  | loanShr ℓ _ ih => obtain ⟨_, g⟩ := ih; exact ⟨_, .loanShr ℓ g⟩
  | borrowShr τ hf _ ih => obtain ⟨_, g⟩ := ih; exact ⟨_, .borrowShr τ ((hfind _).trans hf) g⟩
  | borrowRes τ hf _ ih => obtain ⟨_, g⟩ := ih; exact ⟨_, .borrowRes τ ((hfind _).trans hf) g⟩
  | bot τ => exact ⟨_, .bot τ⟩
  | loanMut ℓ τ => exact ⟨_, .loanMut ℓ τ⟩
  | ignored τ => exact ⟨_, .ignored τ⟩

theorem ApplyReleaseAbsValsEnv.exists_of_wf {S : EnvState} {Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS : S.WF) (hA : S.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs) :
    ∃ ρ', ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs ρ' := by
  obtain ⟨hv_out?, heval_cl⟩ :=
    EvalPureHLLC.exists ((HLLC.Expr.app (.var (backVar A.absId)) (.val (.lit .unit))).substMany S.ρ)
  have hf_rem : ∀ ℓ, (S.Ω.removeAbs A.absId).findSharedLoanVal? ℓ = S.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_removeAbs_no_loanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hA
      (fun z hz => hrel.vals_countLoanShr_zero hz ℓ)
  suffices ∀ (sp : List (Unnamed × Loan × Ty))
      (_ : ∀ p ∈ sp, Val.borrowShr p.2.1 p.2.2 ∈ A.vals) (ρ_in : HLLCEnv),
      ∃ ρ_out, BindShrReleasesEnv (S.Ω.removeAbs A.absId) sp ρ_in ρ_out by
    obtain ⟨ρ_out, hshr⟩ := this shrPairs hrel.inv.2.2.2.2.1
      (bindReleaseTupleEnv (S.ρ.erase (backVar A.absId)) pairs hv_out?)
    exact ⟨ρ_out, .mk heval_cl hshr⟩
  intro sp hsp
  induction sp with
  | nil => intro ρ_in; exact ⟨ρ_in, .nil ρ_in⟩
  | cons p rest ih =>
    rcases p with ⟨u, ℓ, τ⟩
    intro ρ_in
    have hbsr : S.Ω.containsBorrowShrRes ℓ := .inr ⟨A, List.mem_of_find?_eq_some hA,
      List.any_eq_true.mpr ⟨.borrowShr ℓ τ, hsp (u, ℓ, τ) (.head _), by simp [Val.containsBorrowShrRes]⟩⟩
    obtain ⟨w_ℓ, hf_ℓ⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr
      (hS.uniqueLoanShr ℓ) (hS.wf_Ω.borrowShrResHasLoan ℓ hbsr)
    obtain ⟨_, hev_ℓ⟩ := hS.evalVal_of_findSharedLoanVal? hf_ℓ
    obtain ⟨hv?, hev_rem⟩ := hev_ℓ.exists_of_find_eq hf_rem ρ_in
    obtain ⟨ρ_out, hrest⟩ := ih (fun q hq => hsp q (.tail _ hq)) (ρ_in.setOpt (anonVar u) hv?)
    exact ⟨ρ_out, .cons (.borrowShr τ ((hf_rem ℓ).trans hf_ℓ) hev_rem) hrest⟩

theorem lookup?_symVar_bindReleaseTupleEnv_of_not_mem (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) {σ : SymId}
    (hnot : ∀ u τ, (u, σ, τ) ∉ pairs) :
    (bindReleaseTupleEnv ρ pairs hv?).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction pairs generalizing ρ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    have hne : symVar σ ≠ symVar σ₀ :=
      mt symVar_inj.mp fun he => hnot u₀ τ₀ (he ▸ .head _)
    have hstep (w : HLLC.Val) :
        (((ρ.set (symVar σ₀) w).set (anonVar u₀) w).lookup? (symVar σ)) = ρ.lookup? (symVar σ) := by
      simp [(anonVar_ne_symVar u₀ σ).symm, hne]
    have hnot' : ∀ u τ, (u, σ, τ) ∉ rest := fun u τ hm => hnot u τ (.tail _ hm)
    cases rest with
    | nil => exact hstep _
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact (ih _ (some v_rest) hnot').trans (hstep v₀)
        | _ => exact (ih _ none hnot').trans (hstep _)
      | none => exact (ih _ none hnot').trans (hstep _)

theorem lookup?_symVar_bindReleaseTupleEnv_congr {ρ₁ ρ₂ : HLLCEnv}
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) {σ : SymId}
    (heq : ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    (bindReleaseTupleEnv ρ₁ pairs hv?).lookup? (symVar σ) =
    (bindReleaseTupleEnv ρ₂ pairs hv?).lookup? (symVar σ) := by
  induction pairs generalizing ρ₁ ρ₂ hv? with
  | nil => exact heq
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    have hstep (w : HLLC.Val) :
        (((ρ₁.set (symVar σ₀) w).set (anonVar u₀) w).lookup? (symVar σ)) =
        (((ρ₂.set (symVar σ₀) w).set (anonVar u₀) w).lookup? (symVar σ)) := by
      by_cases h : symVar σ = symVar σ₀ <;> simp [(anonVar_ne_symVar u₀ σ).symm, h, heq]
    cases rest with
    | nil => exact hstep _
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact ih (some v_rest) (hstep v₀)
        | _ => exact ih none (hstep _)
      | none => exact ih none (hstep _)

private theorem bindReleaseTupleEnv_cons_ne_nil (ρ : HLLCEnv) (u₀ : Unnamed) (σ₀ : SymId) (τ₀ : Ty)
    (rest : List (Unnamed × SymId × Ty)) (hne : rest ≠ []) (hv? : Option HLLC.Val) :
    bindReleaseTupleEnv ρ ((u₀, σ₀, τ₀) :: rest) hv? =
      match hv? with
      | some (.pair v₀ v_rest) =>
        bindReleaseTupleEnv ((ρ.set (symVar σ₀) v₀).set (anonVar u₀) v₀) rest (some v_rest)
      | _ =>
        let d := defaultHLLCVal τ₀
        bindReleaseTupleEnv ((ρ.set (symVar σ₀) d).set (anonVar u₀) d) rest none := by
  cases rest with
  | nil => exact False.elim (hne rfl)
  | cons _ _ =>
    cases hv? with
    | none => rfl
    | some hv => cases hv <;> rfl

theorem bindReleaseTupleEnv_replace_one (ρ : HLLCEnv)
    (pre suf : List (Unnamed × SymId × Ty))
    (u₁ u₂ : Unnamed) (σ₁ σ₂ : SymId) (τ : Ty) (hv? : Option HLLC.Val)
    (h₁_suf : ∀ u τ', (u, σ₁, τ') ∉ suf)
    (h₂_suf : ∀ u τ', (u, σ₂, τ') ∉ suf) :
    ∃ hv_mid,
      (bindReleaseTupleEnv ρ (pre ++ (u₁, σ₁, τ) :: suf) hv?).lookup? (symVar σ₁) = some hv_mid ∧
      (bindReleaseTupleEnv ρ (pre ++ (u₂, σ₂, τ) :: suf) hv?).lookup? (symVar σ₂) = some hv_mid ∧
      (∀ σ₀, σ₀ ≠ σ₁ → σ₀ ≠ σ₂ →
        (bindReleaseTupleEnv ρ (pre ++ (u₁, σ₁, τ) :: suf) hv?).lookup? (symVar σ₀) =
        (bindReleaseTupleEnv ρ (pre ++ (u₂, σ₂, τ) :: suf) hv?).lookup? (symVar σ₀)) := by
  induction pre generalizing ρ hv? with
  | nil =>
    simp only [List.nil_append]
    have hbase (w : HLLC.Val) (hv_next? : Option HLLC.Val) :
        (bindReleaseTupleEnv ((ρ.set (symVar σ₁) w).set (anonVar u₁) w) suf hv_next?).lookup? (symVar σ₁) = some w ∧
        (bindReleaseTupleEnv ((ρ.set (symVar σ₂) w).set (anonVar u₂) w) suf hv_next?).lookup? (symVar σ₂) = some w ∧
        (∀ σ₀, σ₀ ≠ σ₁ → σ₀ ≠ σ₂ →
          (bindReleaseTupleEnv ((ρ.set (symVar σ₁) w).set (anonVar u₁) w) suf hv_next?).lookup? (symVar σ₀) =
          (bindReleaseTupleEnv ((ρ.set (symVar σ₂) w).set (anonVar u₂) w) suf hv_next?).lookup? (symVar σ₀)) := by
      refine ⟨?_, ?_, fun σ₀ hne₁ hne₂ => ?_⟩
      · rw [lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ h₁_suf]
        simp [(anonVar_ne_symVar u₁ σ₁).symm]
      · rw [lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ h₂_suf]
        simp [(anonVar_ne_symVar u₂ σ₂).symm]
      · exact lookup?_symVar_bindReleaseTupleEnv_congr suf hv_next?
          (by simp [(anonVar_ne_symVar u₁ σ₀).symm, (anonVar_ne_symVar u₂ σ₀).symm,
                    mt symVar_inj.mp hne₁, mt symVar_inj.mp hne₂])
    cases suf with
    | nil => exact ⟨hv?.getD (defaultHLLCVal τ), hbase (hv?.getD (defaultHLLCVal τ)) none⟩
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact ⟨v₀, hbase v₀ (some v_rest)⟩
        | _ => exact ⟨defaultHLLCVal τ, hbase (defaultHLLCVal τ) none⟩
      | none => exact ⟨defaultHLLCVal τ, hbase (defaultHLLCVal τ) none⟩
  | cons p pre_tl ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    simp only [List.cons_append]
    rw [bindReleaseTupleEnv_cons_ne_nil _ _ _ _ _ (by simp),
        bindReleaseTupleEnv_cons_ne_nil _ _ _ _ _ (by simp)]
    split <;> exact ih _ _

theorem ReleaseAbsValsHLLC.swap_head {Ω Ω' : State} {x y : Val} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsHLLC Ω (y :: x :: vs) Ω' pairs shrPairs) :
    ∃ pairs' shrPairs', pairs'.Perm pairs ∧ shrPairs'.Perm shrPairs ∧
      ReleaseAbsValsHLLC Ω (x :: y :: vs) Ω' pairs' shrPairs' := by
  cases h with
  | plain hy hrest =>
    cases hrest with
    | plain hx hrest' => exact ⟨_, _, .refl _, .refl _, .plain hx (.plain hy hrest')⟩
    | sharedBorrow hfresh hrest' => exact ⟨_, _, .refl _, .refl _, .sharedBorrow hfresh (.plain hy hrest')⟩
    | mutBorrow hfreshAnon hfreshSym hrest' hsize hty hv' =>
      exact ⟨_, _, .refl _, .refl _, .mutBorrow hfreshAnon hfreshSym (.plain hy hrest') hsize hty hv'⟩
  | @sharedBorrow _ _ ℓ₁ τ₁' _ u₁ _ _ hfresh₁ hrest =>
    cases hrest with
    | plain hx hrest' => exact ⟨_, _, .refl _, .refl _, .plain hx (.sharedBorrow hfresh₁ hrest')⟩
    | @sharedBorrow _ _ ℓ₂ τ₂' _ u₂ _ _ hfresh₂ hrest' =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun hEq => by
        rw [← hEq, State.set_self] at hfresh₂; contradiction
      have hfresh₂' : Ω (.unnamed u₂) = none := by rwa [State.set_ne Ω _ hne.symm] at hfresh₂
      have hfresh₁' : (Ω.set (.unnamed u₂) (.borrowShr ℓ₂ τ₂')) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfresh₁]
      rw [State.set_set_comm Ω (.borrowShr ℓ₁ τ₁') (.borrowShr ℓ₂ τ₂') hne] at hrest'
      exact ⟨_, _, .refl _, .swap _ _ _, .sharedBorrow hfresh₂' (.sharedBorrow hfresh₁' hrest')⟩
    | @mutBorrow _ _ ℓ₂ v₂ _ u₂ σ₂ τ₂ _ _ hfreshAnon₂ hfreshSym₂ hrest' hsize₂ hty₂ hv₂ =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun hEq => by
        rw [← hEq, State.set_self] at hfreshAnon₂; contradiction
      have hfreshAnon₂' : Ω (.unnamed u₂) = none := by rwa [State.set_ne Ω _ hne.symm] at hfreshAnon₂
      have hfreshSym₂' : Ω.FreshSym σ₂ := by
        rintro (⟨id, w, hlook, hcon_w⟩ | hA)
        · by_cases hid : id = .unnamed u₁
          · subst hid; rw [hfresh₁] at hlook; contradiction
          · exact hfreshSym₂ (Or.inl ⟨id, w, by rw [State.set_ne Ω _ hid, hlook], hcon_w⟩)
        · exact hfreshSym₂ (Or.inr hA)
      have hfresh₁' : (Ω.set (.unnamed u₂) (.borrowMut ℓ₂ (.sym σ₂ τ₂))) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfresh₁]
      rw [State.set_set_comm Ω (.borrowShr ℓ₁ τ₁') (.borrowMut ℓ₂ (.sym σ₂ τ₂)) hne] at hrest'
      exact ⟨_, _, .refl _, .refl _, .mutBorrow hfreshAnon₂' hfreshSym₂' (.sharedBorrow hfresh₁' hrest') hsize₂ hty₂ hv₂⟩
  | @mutBorrow _ _ ℓ₁ v₁ _ u₁ σ₁ τ₁ _ _ hfreshAnon₁ hfreshSym₁ hrest hsize₁ hty₁ hv₁ =>
    cases hrest with
    | plain hx hrest' =>
      exact ⟨_, _, .refl _, .refl _, .plain hx (.mutBorrow hfreshAnon₁ hfreshSym₁ hrest' hsize₁ hty₁ hv₁)⟩
    | @sharedBorrow _ _ ℓ₂ τ₂' _ u₂ _ _ hfresh₂ hrest' =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun hEq => by
        rw [← hEq, State.set_self] at hfresh₂; contradiction
      have hfresh₂' : Ω (.unnamed u₂) = none := by rwa [State.set_ne Ω _ hne.symm] at hfresh₂
      have hfreshAnon₁' : (Ω.set (.unnamed u₂) (.borrowShr ℓ₂ τ₂')) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfreshAnon₁]
      have hfreshSym₁' : (Ω.set (.unnamed u₂) (.borrowShr ℓ₂ τ₂')).FreshSym σ₁ :=
        State.FreshSym.of_update (h := .id (.unnamed u₂)) hfreshSym₁ rfl rfl
      rw [State.set_set_comm Ω (.borrowMut ℓ₁ (.sym σ₁ τ₁)) (.borrowShr ℓ₂ τ₂') hne] at hrest'
      exact ⟨_, _, .refl _, .refl _, .sharedBorrow hfresh₂' (.mutBorrow hfreshAnon₁' hfreshSym₁' hrest' hsize₁ hty₁ hv₁)⟩
    | @mutBorrow _ _ ℓ₂ v₂ _ u₂ σ₂ τ₂ _ _ hfreshAnon₂ hfreshSym₂ hrest' hsize₂ hty₂ hv₂ =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun hEq => by
        rw [← hEq, State.set_self] at hfreshAnon₂; contradiction
      have hfreshAnon₂' : Ω (.unnamed u₂) = none := by rwa [State.set_ne Ω _ hne.symm] at hfreshAnon₂
      have hne_σ : σ₁ ≠ σ₂ := fun hEq => by
        subst hEq
        exact hfreshSym₂ (Or.inl ⟨.unnamed u₁, .borrowMut ℓ₁ (.sym σ₁ τ₁),
          State.set_self Ω (.unnamed u₁) _, by simp [Val.containsSym]⟩)
      have hfreshSym₂' : Ω.FreshSym σ₂ := by
        rintro (⟨id, w, hlook, hcon_w⟩ | hA)
        · by_cases hid : id = .unnamed u₁
          · subst hid; rw [hfreshAnon₁] at hlook; contradiction
          · exact hfreshSym₂ (Or.inl ⟨id, w, by rw [State.set_ne Ω _ hid, hlook], hcon_w⟩)
        · exact hfreshSym₂ (Or.inr hA)
      have hfreshAnon₁' : (Ω.set (.unnamed u₂) (.borrowMut ℓ₂ (.sym σ₂ τ₂))) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfreshAnon₁]
      have hfreshSym₁' : (Ω.set (.unnamed u₂) (.borrowMut ℓ₂ (.sym σ₂ τ₂))).FreshSym σ₁ :=
        State.FreshSym.of_update (h := .id (.unnamed u₂)) hfreshSym₁ rfl
          (by simp [Val.containsSym, beq_false_of_ne hne_σ])
      rw [State.set_set_comm Ω (.borrowMut ℓ₁ (.sym σ₁ τ₁)) (.borrowMut ℓ₂ (.sym σ₂ τ₂)) hne] at hrest'
      exact ⟨_, _, .swap _ _ _, .refl _,
        .mutBorrow hfreshAnon₂' hfreshSym₂' (.mutBorrow hfreshAnon₁' hfreshSym₁' hrest' hsize₁ hty₁ hv₁) hsize₂ hty₂ hv₂⟩

theorem ReleaseAbsValsHLLC.of_perm {Ω Ω' : State} {vs₁ vs₂ : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hperm : vs₁.Perm vs₂) (hrel : ReleaseAbsValsHLLC Ω vs₂ Ω' pairs shrPairs) :
    ∃ pairs' shrPairs', pairs'.Perm pairs ∧ shrPairs'.Perm shrPairs ∧
      ReleaseAbsValsHLLC Ω vs₁ Ω' pairs' shrPairs' := by
  induction hperm generalizing Ω pairs shrPairs with
  | nil => exact ⟨_, _, .refl _, .refl _, hrel⟩
  | cons x _ ih =>
    cases hrel with
    | plain hplain hrest =>
      obtain ⟨p', sp', hp, hsp, hr⟩ := ih hrest
      exact ⟨p', sp', hp, hsp, .plain hplain hr⟩
    | sharedBorrow hfresh hrest =>
      obtain ⟨p', sp', hp, hsp, hr⟩ := ih hrest
      exact ⟨p', _, hp, .cons _ hsp, .sharedBorrow hfresh hr⟩
    | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
      obtain ⟨p', sp', hp, hsp, hr⟩ := ih hrest
      exact ⟨_, sp', .cons _ hp, hsp, .mutBorrow hfreshAnon hfreshSym hr hsize hty hv'⟩
  | swap x y l => exact hrel.swap_head
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨p₂, sp₂, hp₂, hsp₂, hr₂⟩ := ih₂ hrel
    obtain ⟨p₁, sp₁, hp₁, hsp₁, hr₁⟩ := ih₁ hr₂
    exact ⟨p₁, sp₁, hp₁.trans hp₂, hsp₁.trans hsp₂, hr₁⟩

theorem ReleaseAbsValsHLLC.mem_cases {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {w : Val} (hw : w ∈ vs) :
    w.hasNoLoansOrBorrows = Bool.true ∨
    (∃ ℓ τ, w = .borrowShr ℓ τ) ∨
    (∃ ℓ v', w = .borrowMut ℓ v') := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  obtain ⟨_, _, _, _, hrel'⟩ := hrel.of_perm hperm
  cases hrel' with
  | plain hplain _ => exact Or.inl hplain
  | sharedBorrow _ _ => exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  | mutBorrow _ _ _ _ _ _ => exact Or.inr (Or.inr ⟨_, _, rfl⟩)

theorem ReleaseAbsValsHLLC.not_loanShr_mem {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan} {v : Val} :
    Val.loanShr ℓ v ∉ vs := by
  intro hmem
  rcases hrel.mem_cases hmem with hplain | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
  · simp [Val.hasNoLoansOrBorrows] at hplain
  · cases hEq
  · cases hEq

theorem ReleaseAbsValsHLLC.not_loanMut_mem {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan} {τ : Ty} :
    Val.loanMut ℓ τ ∉ vs := by
  intro hmem
  rcases hrel.mem_cases hmem with hplain | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
  · simp [Val.hasNoLoansOrBorrows] at hplain
  · cases hEq
  · cases hEq

theorem ReleaseAbsValsHLLC.insert_plain_iff {Ω Ω' : State} {pre suf : List Val} {v : Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    ReleaseAbsValsHLLC Ω (pre ++ [v] ++ suf) Ω' pairs shrPairs ↔
    ReleaseAbsValsHLLC Ω (pre ++ suf) Ω' pairs shrPairs := by
  induction pre generalizing Ω pairs shrPairs with
  | nil =>
    simp only [List.nil_append, List.singleton_append]
    refine ⟨fun h => ?_, .plain hplain⟩
    cases h with
    | plain _ hrest => exact hrest
    | sharedBorrow _ _ => simp [Val.hasNoLoansOrBorrows] at hplain
    | mutBorrow _ _ _ _ _ _ => simp [Val.hasNoLoansOrBorrows] at hplain
  | cons w pre ih =>
    simp only [List.cons_append]
    constructor
    · intro h; cases h with
      | plain hw hrest => exact .plain hw (ih.mp hrest)
      | sharedBorrow hfresh hrest => exact .sharedBorrow hfresh (ih.mp hrest)
      | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih.mp hrest) hsize hty hv'
    · intro h; cases h with
      | plain hw hrest => exact .plain hw (ih.mpr hrest)
      | sharedBorrow hfresh hrest => exact .sharedBorrow hfresh (ih.mpr hrest)
      | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih.mpr hrest) hsize hty hv'

theorem ReleaseAbsValsHLLC.append_iff {Ω Ω' : State} {vs₁ vs₂ : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} :
    ReleaseAbsValsHLLC Ω (vs₁ ++ vs₂) Ω' pairs shrPairs ↔
    ∃ Ω_mid pairs₁ pairs₂ shrPairs₁ shrPairs₂,
      pairs = pairs₁ ++ pairs₂ ∧ shrPairs = shrPairs₁ ++ shrPairs₂ ∧
      ReleaseAbsValsHLLC Ω vs₁ Ω_mid pairs₁ shrPairs₁ ∧
      ReleaseAbsValsHLLC Ω_mid vs₂ Ω' pairs₂ shrPairs₂ := by
  induction vs₁ generalizing Ω pairs shrPairs with
  | nil =>
    simp only [List.nil_append]
    refine ⟨fun h => ⟨Ω, [], pairs, [], shrPairs, rfl, rfl, .nil Ω, h⟩, ?_⟩
    rintro ⟨_, _, _, _, _, rfl, rfl, h₁, h₂⟩; cases h₁; exact h₂
  | cons v vs₁ ih =>
    simp only [List.cons_append]
    constructor
    · intro h; cases h with
      | plain hplain hrest =>
        obtain ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, .plain hplain h₁, h₂⟩
      | sharedBorrow hfresh hrest =>
        obtain ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, p₁, p₂, _ :: s₁, s₂, rfl, rfl, .sharedBorrow hfresh h₁, h₂⟩
      | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, _ :: p₁, p₂, s₁, s₂, rfl, rfl, .mutBorrow hfreshAnon hfreshSym h₁ hsize hty hv', h₂⟩
    · rintro ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩
      cases h₁ with
      | plain hplain hrest =>
        exact .plain hplain (ih.mpr ⟨Ω_mid, _, p₂, _, s₂, rfl, rfl, hrest, h₂⟩)
      | sharedBorrow hfresh hrest =>
        exact .sharedBorrow hfresh (ih.mpr ⟨Ω_mid, _, p₂, _, s₂, rfl, rfl, hrest, h₂⟩)
      | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih.mpr ⟨Ω_mid, _, p₂, _, s₂, rfl, rfl, hrest, h₂⟩) hsize hty hv'

theorem ReleaseAbsValsMin.append_iff {bound : Nat} {Ω Ω' : State} {vs₁ vs₂ : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} :
    ReleaseAbsValsMin bound Ω (vs₁ ++ vs₂) Ω' pairs shrPairs ↔
    ∃ Ω_mid pairs₁ pairs₂ shrPairs₁ shrPairs₂,
      pairs = pairs₁ ++ pairs₂ ∧ shrPairs = shrPairs₁ ++ shrPairs₂ ∧
      ReleaseAbsValsMin bound Ω vs₁ Ω_mid pairs₁ shrPairs₁ ∧
      ReleaseAbsValsMin bound Ω_mid vs₂ Ω' pairs₂ shrPairs₂ := by
  induction vs₁ generalizing Ω pairs shrPairs with
  | nil =>
    simp only [List.nil_append]
    refine ⟨fun h => ⟨Ω, [], pairs, [], shrPairs, rfl, rfl, .nil Ω, h⟩, ?_⟩
    rintro ⟨_, _, _, _, _, rfl, rfl, h₁, h₂⟩; cases h₁; exact h₂
  | cons v vs₁ ih =>
    simp only [List.cons_append]
    constructor
    · intro h; cases h with
      | plain hplain hrest =>
        obtain ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, .plain hplain h₁, h₂⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, p₁, p₂, _ :: s₁, s₂, rfl, rfl, .sharedBorrow hgt hfresh h₁, h₂⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, _ :: p₁, p₂, s₁, s₂, rfl, rfl,
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym h₁ hsize hty hv', h₂⟩
    · rintro ⟨Ω_mid, p₁, p₂, s₁, s₂, rfl, rfl, h₁, h₂⟩
      cases h₁ with
      | plain hplain hrest =>
        exact .plain hplain (ih.mpr ⟨Ω_mid, _, p₂, _, s₂, rfl, rfl, hrest, h₂⟩)
      | sharedBorrow hgt hfresh hrest =>
        exact .sharedBorrow hgt hfresh (ih.mpr ⟨Ω_mid, _, p₂, _, s₂, rfl, rfl, hrest, h₂⟩)
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        exact .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym
          (ih.mpr ⟨Ω_mid, _, p₂, _, s₂, rfl, rfl, hrest, h₂⟩) hsize hty hv'

theorem ApplyReleaseAbsValsEnv.sym_back_of_same_pairs {Ω_rem : State} {absId : AbsId} {ρ : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₁ shrPairs₂ : List (Unnamed × Loan × Ty)}
    {ρ₁ ρ₂ : HLLCEnv}
    (h₁ : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs₁ ρ₁)
    (h₂ : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs₂ ρ₂) :
    (∀ σ, ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) ∧
    (∀ a, ρ₁.lookup? (backVar a) = ρ₂.lookup? (backVar a)) := by
  cases h₁ with
  | mk hev₁ hshr₁ =>
    cases h₂ with
    | mk hev₂ hshr₂ =>
      cases hev₁.det hev₂
      exact ⟨fun σ => (hshr₁.lookup?_symVar σ).trans (hshr₂.lookup?_symVar σ).symm,
             fun a => (hshr₁.lookup?_backVar a).trans (hshr₂.lookup?_backVar a).symm⟩

theorem ApplyReleaseAbsValsEnv.replace_one_pair {Ω_rem : State} {absId : AbsId} {ρ : HLLCEnv}
    {pre suf : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {u₁ u₂ : Unnamed} {σ₁ σ₂ : SymId} {τ : Ty} {ρ₁ ρ₂ : HLLCEnv}
    (h₁ : ApplyReleaseAbsValsEnv Ω_rem absId ρ (pre ++ (u₁, σ₁, τ) :: suf) shrPairs ρ₁)
    (h₂ : ApplyReleaseAbsValsEnv Ω_rem absId ρ (pre ++ (u₂, σ₂, τ) :: suf) shrPairs ρ₂)
    (h₁_suf : ∀ u τ', (u, σ₁, τ') ∉ suf)
    (h₂_suf : ∀ u τ', (u, σ₂, τ') ∉ suf) :
    ∃ hv_mid,
      ρ₁.lookup? (symVar σ₁) = some hv_mid ∧
      ρ₂.lookup? (symVar σ₂) = some hv_mid ∧
      (∀ σ₀, σ₀ ≠ σ₁ → σ₀ ≠ σ₂ → ρ₁.lookup? (symVar σ₀) = ρ₂.lookup? (symVar σ₀)) ∧
      (∀ a, ρ₁.lookup? (backVar a) = ρ₂.lookup? (backVar a)) := by
  cases h₁ with
  | mk hev₁ hshr₁ =>
    cases h₂ with
    | mk hev₂ hshr₂ =>
      cases hev₁.det hev₂
      obtain ⟨hv_mid, hm₁, hm₂, hcong⟩ :=
        bindReleaseTupleEnv_replace_one (ρ.erase (backVar absId)) pre suf u₁ u₂ σ₁ σ₂ τ _ h₁_suf h₂_suf
      refine ⟨hv_mid, (hshr₁.lookup?_symVar σ₁).trans hm₁, (hshr₂.lookup?_symVar σ₂).trans hm₂,
        fun σ₀ hne₁ hne₂ => (hshr₁.lookup?_symVar σ₀).trans ((hcong σ₀ hne₁ hne₂).trans (hshr₂.lookup?_symVar σ₀).symm),
        fun a => (hshr₁.lookup?_backVar a).trans ?_⟩
      rw [lookup?_backVar_bindReleaseTupleEnv, ← lookup?_backVar_bindReleaseTupleEnv _ (pre ++ (u₂, σ₂, τ) :: suf)]
      exact (hshr₂.lookup?_backVar a).symm

private theorem exists_min_rel_shared_step {S : EnvState} {A : RegionAbs}
    {Ω_base Ω'_min₀ : State} {u' u : Unnamed} {ℓ : Loan} {τ : Ty}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₁ shrPairs₂ : List (Unnamed × Loan × Ty)}
    {ρ'_min ρ'_min₀ : HLLCEnv}
    (hS : S.WF) (hA : S.findAbs? A.absId = some A) (huniq : S.UniqueAbsAt A.absId)
    (hrel₁ : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) pairs shrPairs₁)
    (hrel₂ : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω'_min₀ pairs shrPairs₂)
    (hbase_u' : Ω_base (.unnamed u') = none) (hbase_u : Ω_base (.unnamed u) = none)
    (hset_eq : Ω_base.set (.unnamed u) (.borrowShr ℓ τ) = Ω'_min₀)
    (happly₁ : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs₁ ρ'_min)
    (happly₂ : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs₂ ρ'_min₀) :
    StateRelMEnv 0 (S.stepTo (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) ρ'_min) (S.stepTo Ω'_min₀ ρ'_min₀) := by
  have hwf₁ : (S.stepTo (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) ρ'_min).WF :=
    ReorgEnv.preserves_wf hS (.endAbstraction (.inl rfl) hA hrel₁ happly₁ huniq)
  have hwf₂ : (S.stepTo Ω'_min₀ ρ'_min₀).WF :=
    ReorgEnv.preserves_wf hS (.endAbstraction (.inl rfl) hA hrel₂ happly₂ huniq)
  obtain ⟨ρ_mid, hstep_u, hsym_mid, habs_mid⟩ :=
    StateRelMEnv.rename_unnamed hwf₁ rfl hbase_u' hbase_u rfl
  rw [hset_eq] at hstep_u
  obtain ⟨hsym_eq, habs_eq⟩ := happly₁.sym_back_of_same_pairs happly₂
  have hwf_mid : (S.stepTo Ω'_min₀ ρ_mid).WF := hstep_u.preserves_wf hwf₁
  have heq_step : StateRelMEnv 0 (S.stepTo Ω'_min₀ ρ_mid) (S.stepTo Ω'_min₀ ρ'_min₀) :=
    StateRelMEnv.of_wf_sym_abs rfl hwf_mid hwf₂
      (fun σ _ => (hsym_mid σ).trans (hsym_eq σ))
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        have h := ((habs_mid B.absId).trans (habs_eq B.absId))
        dsimp [EnvState.stepTo] at hf₀ hf₁
        rw [hf₀, hf₁] at h; injection h with hEq; subst hEq; exact .refl _)
  exact hstep_u.trans_zero_right heq_step

private theorem exists_min_rel_mut_step {S : EnvState} {A : RegionAbs}
    {Ω_base Ω'_min₀ : State} {u' u : Unnamed} {σ' σ : SymId} {ℓ : Loan} {τ : Ty}
    {pre suf : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ρ'_min ρ'_min₀ : HLLCEnv}
    (hS : S.WF) (hA : S.findAbs? A.absId = some A) (huniq : S.UniqueAbsAt A.absId)
    (hrel₁ : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals
      (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) (pre ++ (u', σ', τ) :: suf) shrPairs)
    (hrel₂ : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals
      Ω'_min₀ (pre ++ (u, σ, τ) :: suf) shrPairs)
    (hbase_u' : Ω_base (.unnamed u') = none) (hbase_u : Ω_base (.unnamed u) = none)
    (hset_eq : Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ τ)) = Ω'_min₀)
    (hfresh_σ_set : (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))).FreshSym σ)
    (hfresh_σ'_min₀ : Ω'_min₀.FreshSym σ')
    (h₁_suf : ∀ u₀ τ₀, (u₀, σ', τ₀) ∉ suf)
    (h₂_suf : ∀ u₀ τ₀, (u₀, σ, τ₀) ∉ suf)
    (happly₁ : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ
      (pre ++ (u', σ', τ) :: suf) shrPairs ρ'_min)
    (happly₂ : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ
      (pre ++ (u, σ, τ) :: suf) shrPairs ρ'_min₀) :
    StateRelMEnv 0 (S.stepTo (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) ρ'_min)
      (S.stepTo Ω'_min₀ ρ'_min₀) := by
  have hwf₁ : (S.stepTo (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) ρ'_min).WF :=
    ReorgEnv.preserves_wf hS (.endAbstraction (.inl rfl) hA hrel₁ happly₁ huniq)
  have hwf₂ : (S.stepTo Ω'_min₀ ρ'_min₀).WF :=
    ReorgEnv.preserves_wf hS (.endAbstraction (.inl rfl) hA hrel₂ happly₂ huniq)
  obtain ⟨ρ_mid, hstep_u, hsym_mid, habs_mid⟩ :=
    StateRelMEnv.rename_unnamed hwf₁ rfl hbase_u' hbase_u rfl
  obtain ⟨hv_mid, hl_σ', hl_σ, hsym_cong, habs_eq⟩ :=
    happly₁.replace_one_pair happly₂ h₁_suf h₂_suf
  have hl_mid_σ' : ρ_mid.lookup? (symVar σ') = some hv_mid := (hsym_mid σ').trans hl_σ'
  have hstep_σ := StateRelMEnv.rename_mutBorrow_sym
    (S := S.stepTo (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))) ρ_mid)
    rfl hfresh_σ_set hl_mid_σ'
  rw [hset_eq] at hstep_σ
  have hstep_uσ := hstep_u.trans_zero_right hstep_σ
  have hwf_mid₂ : (S.stepTo Ω'_min₀ (ρ_mid.set (symVar σ) hv_mid)).WF :=
    hstep_uσ.preserves_wf hwf₁
  have heq_step : StateRelMEnv 0 (S.stepTo Ω'_min₀ (ρ_mid.set (symVar σ) hv_mid)) (S.stepTo Ω'_min₀ ρ'_min₀) :=
    StateRelMEnv.of_wf_sym_abs rfl hwf_mid₂ hwf₂
      (fun σ₀ hnot => by
        have hne_σ' : σ₀ ≠ σ' := fun he => hnot (he ▸ hfresh_σ'_min₀)
        by_cases he : σ₀ = σ
        · subst he; dsimp [EnvState.stepTo]; simp [hl_σ]
        · dsimp [EnvState.stepTo]
          simp [mt symVar_inj.mp he, hsym_mid σ₀, hsym_cong σ₀ hne_σ' he])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁
        simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ B.absId).symm, ↓reduceIte, habs_mid B.absId] at hf₀
        dsimp [EnvState.stepTo] at hf₀
        rw [habs_eq B.absId, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact hstep_uσ.trans_zero_right heq_step

private theorem exists_min_rel_aux {S : EnvState} {A : RegionAbs}
    (hS : S.WF) (hA : S.findAbs? A.absId = some A) (huniq : S.UniqueAbsAt A.absId)
    {vs_pre vs_suf : List Val} {Ω₀ Ω' : State}
    {pairs_pre pairs_suf : List (Unnamed × SymId × Ty)}
    {shrPairs_pre shrPairs_suf : List (Unnamed × Loan × Ty)}
    (hsuf : ReleaseAbsValsHLLC Ω₀ vs_suf Ω' pairs_suf shrPairs_suf)
    (hvals : A.vals = vs_pre ++ vs_suf)
    (hpre : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) vs_pre Ω₀ pairs_pre shrPairs_pre)
    (bound : Nat) :
    ∃ Ω'_min pairs_min shrPairs_min,
      ReleaseAbsValsMin bound Ω₀ vs_suf Ω'_min pairs_min shrPairs_min ∧
      ∀ ρ'_min ρ'_full,
        ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ
          (pairs_pre ++ pairs_min) (shrPairs_pre ++ shrPairs_min) ρ'_min →
        ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ
          (pairs_pre ++ pairs_suf) (shrPairs_pre ++ shrPairs_suf) ρ'_full →
        StateRelMEnv 0 (S.stepTo Ω'_min ρ'_min) (S.stepTo Ω' ρ'_full) := by
  induction hsuf generalizing vs_pre pairs_pre shrPairs_pre bound with
  | nil Ω_cur =>
    refine ⟨Ω_cur, [], [], .nil Ω_cur, fun ρ₁ ρ₂ ha₁ ha₂ => ?_⟩
    cases ha₁.det ha₂; exact .refl _
  | @plain Ω_cur _ v vs ps sps hplain _ ih =>
    have hpre' : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) (vs_pre ++ [v]) Ω_cur
        (pairs_pre ++ []) (shrPairs_pre ++ []) :=
      ReleaseAbsValsHLLC.append_iff.mpr ⟨Ω_cur, pairs_pre, [], shrPairs_pre, [], rfl, rfl, hpre, .plain hplain (.nil _)⟩
    simp only [List.append_nil] at hpre'
    obtain ⟨Ω'_min, p_min, s_min, hmin, hstep⟩ :=
      ih (by simp [hvals, List.append_assoc]) hpre' bound
    exact ⟨Ω'_min, p_min, s_min, .plain hplain hmin, hstep⟩
  | @sharedBorrow Ω_cur _ ℓ τ vs u ps sps hfresh _ ih =>
    obtain ⟨u', hu', hfresh_u'⟩ := Ω_cur.exists_fresh_unnamed_gt (max bound u)
    have hbound_lt_u' : bound < u' := Nat.lt_of_le_of_lt (Nat.le_max_left bound u) hu'
    have hu_lt_u' : u < u' := Nat.lt_of_le_of_lt (Nat.le_max_right bound u) hu'
    have hne_u : Ident.unnamed u' ≠ .unnamed u := fun hEq => by
      injection hEq with hEq'; exact Nat.ne_of_gt hu_lt_u' hEq'
    have hpre' : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) (vs_pre ++ [.borrowShr ℓ τ])
        (Ω_cur.set (.unnamed u) (.borrowShr ℓ τ)) pairs_pre (shrPairs_pre ++ [(u, ℓ, τ)]) :=
      ReleaseAbsValsHLLC.append_iff.mpr
        ⟨Ω_cur, pairs_pre, [], shrPairs_pre, [(u, ℓ, τ)], by simp, rfl, hpre, .sharedBorrow hfresh (.nil _)⟩
    obtain ⟨Ω'_min₀, p_min₀, s_min₀, hmin₀, hrel₀⟩ :=
      ih (by simp [hvals, List.append_assoc]) hpre' u'
    let Ω_base := Ω'_min₀.erase (.unnamed u)
    have hmin_erased : ReleaseAbsValsMin u' Ω_cur vs Ω_base p_min₀ s_min₀ := by
      have h := hmin₀.erase_comm (id := .unnamed u) (Nat.le_of_lt hu_lt_u')
      rwa [State.erase_set_of_none hfresh] at h
    have hmin_set : ReleaseAbsValsMin u' (Ω_cur.set (.unnamed u') (.borrowShr ℓ τ)) vs
        (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) p_min₀ s_min₀ :=
      hmin_erased.set_comm (id := .unnamed u') (v₀ := .borrowShr ℓ τ) (Nat.le_refl u') (Nat.zero_le u')
    have hmin_step : ReleaseAbsValsMin bound Ω_cur (.borrowShr ℓ τ :: vs)
        (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) p_min₀ ((u', ℓ, τ) :: s_min₀) :=
      .sharedBorrow hbound_lt_u' hfresh_u' (hmin_set.mono (Nat.le_of_lt hbound_lt_u'))
    have hbase_u : Ω_base (.unnamed u) = none := Ω'_min₀.erase_self (.unnamed u)
    have hbase_u' : Ω_base (.unnamed u') = none := by
      rw [State.erase_ne Ω'_min₀ hne_u, hmin₀.apply_le_bound (id := .unnamed u') (Nat.le_refl u'),
          State.set_ne Ω_cur _ hne_u, hfresh_u']
    have hset_base_u : Ω_base.set (.unnamed u) (.borrowShr ℓ τ) = Ω'_min₀ :=
      State.set_erase_of_eq (by
        rw [hmin₀.apply_le_bound (id := .unnamed u) (Nat.le_of_lt hu_lt_u'), State.set_self])
    refine ⟨Ω_base.set (.unnamed u') (.borrowShr ℓ τ), p_min₀, (u', ℓ, τ) :: s_min₀, hmin_step,
      fun ρ'_min ρ'_full ha_min ha_full => ?_⟩
    have hfull_min : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals
        (Ω_base.set (.unnamed u') (.borrowShr ℓ τ)) (pairs_pre ++ p_min₀) (shrPairs_pre ++ (u', ℓ, τ) :: s_min₀) :=
      hvals ▸ ReleaseAbsValsHLLC.append_iff.mpr ⟨_, _, _, _, _, rfl, rfl, hpre, hmin_step.to_releaseAbsValsHLLC⟩
    have hfull_min₀ : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals
        Ω'_min₀ (pairs_pre ++ p_min₀) ((shrPairs_pre ++ [(u, ℓ, τ)]) ++ s_min₀) :=
      (by simp [hvals, List.append_assoc] : A.vals = (vs_pre ++ [.borrowShr ℓ τ]) ++ vs) ▸
        ReleaseAbsValsHLLC.append_iff.mpr ⟨_, _, _, _, _, rfl, rfl, hpre', hmin₀.to_releaseAbsValsHLLC⟩
    obtain ⟨ρ'_min₀, ha_min₀⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS hA hfull_min₀
    exact (exists_min_rel_shared_step hS hA huniq hfull_min hfull_min₀ hbase_u' hbase_u hset_base_u ha_min ha_min₀).trans_zero_right
      (hrel₀ ρ'_min₀ ρ'_full ha_min₀ (by simpa [List.append_assoc] using ha_full))
  | @mutBorrow Ω_cur _ ℓ v' vs u σ τ ps sps hfreshAnon hfreshSym _ hsize hty hv' ih =>
    obtain ⟨u', hu', hfresh_u'⟩ := Ω_cur.exists_fresh_unnamed_gt (max bound u)
    obtain ⟨σ', hσ', hfresh_σ'⟩ := Ω_cur.exists_fresh_sym_gt (max bound σ)
    let b₁ := max u' σ'
    have hbound_lt_u' : bound < u' := Nat.lt_of_le_of_lt (Nat.le_max_left bound u) hu'
    have hu_lt_u' : u < u' := Nat.lt_of_le_of_lt (Nat.le_max_right bound u) hu'
    have hbound_lt_σ' : bound < σ' := Nat.lt_of_le_of_lt (Nat.le_max_left bound σ) hσ'
    have hσ_lt_σ' : σ < σ' := Nat.lt_of_le_of_lt (Nat.le_max_right bound σ) hσ'
    have hu'_le_b₁ : u' ≤ b₁ := Nat.le_max_left u' σ'
    have hσ'_le_b₁ : σ' ≤ b₁ := Nat.le_max_right u' σ'
    have hu_le_b₁ : u ≤ b₁ := Nat.le_trans (Nat.le_of_lt hu_lt_u') hu'_le_b₁
    have hσ_le_b₁ : σ ≤ b₁ := Nat.le_trans (Nat.le_of_lt hσ_lt_σ') hσ'_le_b₁
    have hbound_le_b₁ : bound ≤ b₁ := Nat.le_trans (Nat.le_of_lt hbound_lt_u') hu'_le_b₁
    have hne_u : Ident.unnamed u' ≠ .unnamed u := fun hEq => by
      injection hEq with hEq'; exact Nat.ne_of_gt hu_lt_u' hEq'
    have hpre' : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) (vs_pre ++ [.borrowMut ℓ v'])
        (Ω_cur.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) (pairs_pre ++ [(u, σ, τ)]) shrPairs_pre :=
      ReleaseAbsValsHLLC.append_iff.mpr
        ⟨Ω_cur, pairs_pre, [(u, σ, τ)], shrPairs_pre, [], rfl, by simp, hpre,
          .mutBorrow hfreshAnon hfreshSym (.nil _) hsize hty hv'⟩
    obtain ⟨Ω'_min₀, p_min₀, s_min₀, hmin₀, hrel₀⟩ :=
      ih (by simp [hvals, List.append_assoc]) hpre' b₁
    let Ω_base := Ω'_min₀.erase (.unnamed u)
    have hmin_erased : ReleaseAbsValsMin b₁ Ω_cur vs Ω_base p_min₀ s_min₀ := by
      have h := hmin₀.erase_comm (id := .unnamed u) hu_le_b₁
      rwa [State.erase_set_of_none hfreshAnon] at h
    have hmin_set : ReleaseAbsValsMin b₁ (Ω_cur.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) vs
        (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) p_min₀ s_min₀ :=
      hmin_erased.set_comm (id := .unnamed u') (v₀ := .borrowMut ℓ (.sym σ' τ)) hu'_le_b₁ hσ'_le_b₁
    have hmin_step : ReleaseAbsValsMin bound Ω_cur (.borrowMut ℓ v' :: vs)
        (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) ((u', σ', τ) :: p_min₀) s_min₀ :=
      .mutBorrow hbound_lt_u' hbound_lt_σ' hfresh_u' hfresh_σ'
        (hmin_set.mono hbound_le_b₁) hsize hty hv'
    have hbase_u : Ω_base (.unnamed u) = none := Ω'_min₀.erase_self (.unnamed u)
    have hbase_u' : Ω_base (.unnamed u') = none := by
      rw [State.erase_ne Ω'_min₀ hne_u, hmin₀.apply_le_bound (id := .unnamed u') hu'_le_b₁,
          State.set_ne Ω_cur _ hne_u, hfresh_u']
    have hset_base_u : Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ τ)) = Ω'_min₀ :=
      State.set_erase_of_eq (by rw [hmin₀.apply_le_bound (id := .unnamed u) hu_le_b₁, State.set_self])
    have hfresh_σ_set : (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))).FreshSym σ :=
      State.FreshSym.of_update (h := .id (.unnamed u)) (hmin_erased.containsSym_false_le_bound hσ_le_b₁ hfreshSym) rfl
        (by simp [Val.containsSym, beq_false_of_ne (Nat.ne_of_lt hσ_lt_σ')])
    have hfresh_σ'_min₀ : Ω'_min₀.FreshSym σ' := by
      rw [← hset_base_u]
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hmin_erased.containsSym_false_le_bound hσ'_le_b₁ hfresh_σ') rfl
        (by simp [Val.containsSym, beq_false_of_ne (Nat.ne_of_gt hσ_lt_σ')])
    refine ⟨Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ)), (u', σ', τ) :: p_min₀, s_min₀, hmin_step,
      fun ρ'_min ρ'_full ha_min ha_full => ?_⟩
    have hfull_min : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals
        (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) (pairs_pre ++ (u', σ', τ) :: p_min₀) (shrPairs_pre ++ s_min₀) :=
      hvals ▸ ReleaseAbsValsHLLC.append_iff.mpr ⟨_, _, _, _, _, rfl, rfl, hpre, hmin_step.to_releaseAbsValsHLLC⟩
    have hfull_min₀ : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals
        Ω'_min₀ (pairs_pre ++ (u, σ, τ) :: p_min₀) (shrPairs_pre ++ s_min₀) := by
      have htmp := ReleaseAbsValsHLLC.append_iff.mpr ⟨_, _, _, _, _, rfl, rfl, hpre', hmin₀.to_releaseAbsValsHLLC⟩
      simpa [hvals, List.append_assoc] using htmp
    obtain ⟨ρ'_min₀, ha_min₀⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS hA hfull_min₀
    have h₁_suf : ∀ u₀ τ₀, (u₀, σ', τ₀) ∉ p_min₀ := fun _ _ hm => Nat.not_lt.mpr hσ'_le_b₁ (hmin₀.pairs_gt_bound hm).2
    have h₂_suf : ∀ u₀ τ₀, (u₀, σ, τ₀) ∉ p_min₀ := fun _ _ hm => Nat.not_lt.mpr hσ_le_b₁ (hmin₀.pairs_gt_bound hm).2
    exact (exists_min_rel_mut_step hS hA huniq hfull_min hfull_min₀ hbase_u' hbase_u hset_base_u
      hfresh_σ_set hfresh_σ'_min₀ h₁_suf h₂_suf ha_min ha_min₀).trans_zero_right
      (hrel₀ ρ'_min₀ ρ'_full (by simpa [List.append_assoc] using ha_min₀) (by simpa [List.append_assoc] using ha_full))

/-- Any `ReleaseAbsValsHLLC` at `S` (`S.WF`) can be shifted to `ReleaseAbsValsMin bound`
    for an arbitrary `bound : Nat`, preserving `StateRelMEnv 0`. -/
theorem ReleaseAbsValsHLLC.exists_min_rel {S : EnvState} {Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv}
    (hS : S.WF) (hA : S.findAbs? A.absId = some A) (huniq : S.UniqueAbsAt A.absId)
    (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs ρ')
    (bound : Nat) :
    ∃ Ω'_min pairs_min shrPairs_min ρ'_min,
      ReleaseAbsValsMin bound (S.Ω.removeAbs A.absId) A.vals Ω'_min pairs_min shrPairs_min ∧
      ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs_min shrPairs_min ρ'_min ∧
      StateRelMEnv 0 (S.stepTo Ω'_min ρ'_min) (S.stepTo Ω' ρ') := by
  obtain ⟨Ω'_min, p_min, s_min, hmin, hstep⟩ :=
    exists_min_rel_aux hS hA huniq hrel rfl (.nil _) bound
  obtain ⟨ρ'_min, ha_min⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS hA hmin.to_releaseAbsValsHLLC
  exact ⟨Ω'_min, p_min, s_min, ρ'_min, hmin, ha_min, hstep ρ'_min ρ' ha_min happly⟩

@[simp]
theorem Val.hasNoLoansOrBorrows_substLoan (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).hasNoLoansOrBorrows = v.hasNoLoansOrBorrows := by
  induction v <;> simp_all [Val.substLoan, Val.hasNoLoansOrBorrows]

theorem Val.isPlainVal_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp_all [Val.substLoan, Val.isPlainVal]

@[simp]
theorem Val.isPlainOrIgnored_substLoan (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).isPlainOrIgnored = v.isPlainOrIgnored := by
  have h := Val.isPlainVal_substLoan ℓ₁ ℓ₀ v
  cases v <;> simp only [Val.substLoan] at h ⊢ <;> simp only [Val.isPlainOrIgnored] <;>
    first | rfl | exact h

@[simp]
theorem Val.containsSym_substLoan (ℓ₁ ℓ₀ : Loan) (v : Val) (σ : SymId) :
    (v.substLoan ℓ₁ ℓ₀).containsSym σ = v.containsSym σ := by
  induction v <;> simp_all [Val.substLoan, Val.containsSym]

@[simp]
theorem RegionAbs.containsSym_substLoan (ℓ₁ ℓ₀ : Loan) (A : RegionAbs) (σ : SymId) :
    (A.substLoan ℓ₁ ℓ₀).containsSym σ = A.containsSym σ := by
  simp [RegionAbs.substLoan, RegionAbs.containsSym, Function.comp_def]

theorem State.containsSym_substLoan_iff {Ω : State} {ℓ₁ ℓ₀ : Loan} {σ : SymId} :
    (Ω.substLoan ℓ₁ ℓ₀).containsSym σ ↔ Ω.containsSym σ := by
  constructor
  · rintro (⟨id, w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook
      obtain ⟨v, hv, rfl⟩ := hlook
      rw [Val.containsSym_substLoan] at hcon
      exact Or.inl ⟨id, v, hv, hcon⟩
    · simp only [State.substLoan, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsSym_substLoan] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hv, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨id, v.substLoan ℓ₁ ℓ₀, ?_, ?_⟩
      · simp [hv]
      · rwa [Val.containsSym_substLoan]
    · refine Or.inr ⟨A.substLoan ℓ₁ ℓ₀, ?_, ?_⟩
      · simp only [State.substLoan, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsSym_substLoan]

theorem State.FreshSym.substLoan_iff {Ω : State} {ℓ₁ ℓ₀ : Loan} {σ : SymId} :
    (Ω.substLoan ℓ₁ ℓ₀).FreshSym σ ↔ Ω.FreshSym σ :=
  not_congr State.containsSym_substLoan_iff

theorem State.substLoan_set (Ω : State) (ℓ₁ ℓ₀ : Loan) (id : Ident) (w : Val) :
    (Ω.set id w).substLoan ℓ₁ ℓ₀ = (Ω.substLoan ℓ₁ ℓ₀).set id (w.substLoan ℓ₁ ℓ₀) := by
  apply State.ext
  · intro id'
    simp only [State.substLoan_apply, State.set_apply]
    split <;> rfl
  · rfl

theorem ReleaseAbsValsMin.of_substLoan {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ₁ ℓ₀ : Loan}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound (Ω.substLoan ℓ₁ ℓ₀) (vs.map (Val.substLoan ℓ₁ ℓ₀)) Ω' pairs shrPairs) :
    ∃ Ω₁ shrPairs₁, ReleaseAbsValsMin bound Ω vs Ω₁ pairs shrPairs₁ ∧ Ω' = Ω₁.substLoan ℓ₁ ℓ₀ := by
  induction vs generalizing Ω pairs shrPairs with
  | nil =>
    cases h with
    | nil _ => exact ⟨Ω, [], .nil Ω, rfl⟩
  | cons v vs ih =>
    simp only [List.map_cons] at h
    cases v with
    | borrowShr ℓ τ =>
      simp only [Val.substLoan] at h
      cases h with
      | plain hplain _ => simp [Val.hasNoLoansOrBorrows] at hplain
      | @sharedBorrow _ _ _ _ _ u _ _ hgt hfresh hrest =>
        have hfresh' : Ω (.unnamed u) = none :=
          (Ω.substLoan_eq_none_iff (.unnamed u) ℓ₁ ℓ₀).mp hfresh
        have hset_eq : (Ω.substLoan ℓ₁ ℓ₀).set (.unnamed u) (.borrowShr (if ℓ == ℓ₀ then ℓ₁ else ℓ) τ) =
            (Ω.set (.unnamed u) (.borrowShr ℓ τ)).substLoan ℓ₁ ℓ₀ := by
          rw [State.substLoan_set]; rfl
        rw [hset_eq] at hrest
        obtain ⟨Ω₁, sp₁, hrel₁, hEq⟩ := ih hrest
        exact ⟨Ω₁, _, .sharedBorrow hgt hfresh' hrel₁, hEq⟩
    | borrowMut ℓ v' =>
      simp only [Val.substLoan] at h
      cases h with
      | plain hplain _ => simp [Val.hasNoLoansOrBorrows] at hplain
      | @mutBorrow _ _ _ _ _ u σ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        have hfreshAnon' : Ω (.unnamed u) = none :=
          (Ω.substLoan_eq_none_iff (.unnamed u) ℓ₁ ℓ₀).mp hfreshAnon
        have hfreshSym' : Ω.FreshSym σ := State.FreshSym.substLoan_iff.mp hfreshSym
        have hsize' : v'.sizeof = τ.sizeof := by rwa [Val.sizeof_substLoan] at hsize
        have hty' : v'.ty = τ := by rwa [Val.ty_substLoan] at hty
        have hv'' : v'.isPlainOrIgnored = Bool.true := by rwa [Val.isPlainOrIgnored_substLoan] at hv'
        have hset_eq : (Ω.substLoan ℓ₁ ℓ₀).set (.unnamed u)
              (.borrowMut (if ℓ == ℓ₀ then ℓ₁ else ℓ) (.sym σ τ)) =
            (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).substLoan ℓ₁ ℓ₀ := by
          rw [State.substLoan_set]; rfl
        rw [hset_eq] at hrest
        obtain ⟨Ω₁, sp₁, hrel₁, hEq⟩ := ih hrest
        exact ⟨Ω₁, sp₁, .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym' hrel₁ hsize' hty' hv'', hEq⟩
    | lit _ | left _ _ | right _ _ | pair _ _ | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
      cases h with
      | plain hplain hrest =>
        rw [Val.hasNoLoansOrBorrows_substLoan] at hplain
        obtain ⟨Ω₁, sp₁, hrel₁, hEq⟩ := ih hrest
        exact ⟨Ω₁, sp₁, .plain hplain hrel₁, hEq⟩

theorem ReleaseAbsValsMin.freshLoan {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {ℓ₀ : Loan}
    (hvs : ∀ w ∈ vs, w.containsLoan ℓ₀ = Bool.false)
    (hfresh : Ω.FreshLoan ℓ₀) :
    Ω'.FreshLoan ℓ₀ := by
  induction hrel with
  | nil _ => exact hfresh
  | plain _ _ ih => exact ih (fun w hw => hvs w (.tail _ hw)) hfresh
  | @sharedBorrow _ _ ℓ τ _ u _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    exact State.FreshLoan.of_update (h := .id (.unnamed u)) hfresh rfl (hvs (.borrowShr ℓ τ) (.head _))
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    have hcon₀ : (Val.borrowMut ℓ v').containsLoan ℓ₀ = Bool.false := hvs (.borrowMut ℓ v') (.head _)
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hcon₀
    exact State.FreshLoan.of_update (h := .id (.unnamed u)) hfresh rfl (by simp [Val.containsLoan, hcon₀.1])

theorem ReleaseAbsValsMin.not_containsBorrowShrRes {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {ℓ₀ : Loan}
    (hvs : ∀ w ∈ vs, w.containsBorrowShrRes ℓ₀ = Bool.false)
    (hno : ¬ Ω.containsBorrowShrRes ℓ₀) :
    ¬ Ω'.containsBorrowShrRes ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih => exact ih (fun w hw => hvs w (.tail _ hw)) hno
  | @sharedBorrow _ _ ℓ τ _ u _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    exact State.not_containsBorrowShrRes_of_update (h := .id (.unnamed u)) hno rfl (hvs (.borrowShr ℓ τ) (.head _))
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    exact State.not_containsBorrowShrRes_of_update (h := .id (.unnamed u)) hno rfl rfl

theorem State.lookup_with_abs_of_not_insideAbs (Ω : State) (abs' : List RegionAbs)
    {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    ({ Ω with abs := abs' } : State).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp [State.lookup, ih hnotAbs]

theorem State.update_with_abs_of_not_insideAbs {Ω Ω' : State} (abs' : List RegionAbs)
    {h : Hole} {w : Val} (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω') :
    ({ Ω with abs := abs' } : State).update h w = some { Ω' with abs := abs' } := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    have hlook_eq := State.lookup_with_abs_of_not_insideAbs Ω abs' hnotAbs
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd

theorem Hole.uniqueAbsIn_iff_countP {h : Hole} {Ω : State} :
    h.UniqueAbsIn Ω ↔
      (∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1) := by
  unfold Hole.UniqueAbsIn State.UniqueAbsAt
  rw [Hole.absId?_eq_root_absId?]
  cases h.root.absId? with
  | none => simp
  | some a =>
    constructor
    · intro hcnt absId hEq; injection hEq with hEq'; subst hEq'; exact hcnt
    · intro hall; exact hall a rfl

theorem Hole.absId?_append (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

theorem Hole.uniqueAbsIn_append_iff (h : Hole) (vh : ValHole) (Ω : State) :
    (h.append vh).UniqueAbsIn Ω ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  rw [Hole.absId?_append]

theorem State.uniqueAbsAt_of_update_inv {Ω Ω' : State} {h : Hole} {w : Val} {a : AbsId}
    (hupd : Ω.update h w = some Ω') (huniq : Ω'.UniqueAbsAt a) :
    Ω.UniqueAbsAt a := by
  induction h generalizing Ω w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; exact huniq
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> simp only [Option.some.injEq, reduceCtorEq] at hupd
      subst hupd
      exact (State.uniqueAbsAt_updateAbsVals Ω absId _ a).mp huniq
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    all_goals
      split at hupd <;> try contradiction
      exact ih ‹_› huniq

theorem State.uniqueAbsAt_of_pushAbsList {Ω : State} {As : List RegionAbs} {a : AbsId}
    (huniq : (Ω.pushAbsList As).UniqueAbsAt a) :
    Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.pushAbsList, List.countP_append] at huniq ⊢
  omega

theorem State.uniqueAbsAt_of_removeAbs_ne {Ω : State} {a b : AbsId}
    (hne : a ≠ b) (huniq : (Ω.removeAbs b).UniqueAbsAt a) :
    Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.removeAbs] at huniq ⊢
  have hEq : (Ω.abs.filter (fun B => B.absId != b)).countP (fun B => B.absId == a) =
      Ω.abs.countP (fun B => B.absId == a) := by
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      by_cases hb : B.absId = b
      · simp [hb, hne.symm, ih]
      · simp [List.countP_cons, hb, ih]
  omega

@[simp]
theorem State.removeAbs_set (Ω : State) (id : Ident) (w : Val) (absId : AbsId) :
    (Ω.set id w).removeAbs absId = (Ω.removeAbs absId).set id w := rfl

@[simp]
theorem State.removeAbs_erase (Ω : State) (id : Ident) (absId : AbsId) :
    (Ω.erase id).removeAbs absId = (Ω.removeAbs absId).erase id := rfl

theorem State.removeAbs_comm (Ω : State) (absId₁ absId₂ : AbsId) :
    (Ω.removeAbs absId₁).removeAbs absId₂ = (Ω.removeAbs absId₂).removeAbs absId₁ := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.mk.injEq, true_and]
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext A
    exact Bool.and_comm _ _


theorem State.findAbs?_pushAbs_self {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).findAbs? A.absId = some A := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.findAbs?]
    induction abs with
    | nil => simp
    | cons B Bs ih =>
      have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hfresh ⟨B, .head Bs, hEq⟩)
      have hfresh' : ({ env := env, abs := Bs } : State).FreshAbsId A.absId :=
        fun ⟨C, hC, hEq⟩ => hfresh ⟨C, .tail B hC, hEq⟩
      simp [hne, ih hfresh']

theorem State.removeAbs_pushAbs_self {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).removeAbs A.absId = Ω := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.removeAbs, List.filter_append, List.filter_cons,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil,
      State.mk.injEq, true_and]
    rw [List.filter_eq_self]
    intro B hB
    simp only [bne_iff_ne]
    exact fun hEq => hfresh ⟨B, hB, hEq⟩

theorem State.removeAbs_pushAbs_ne (Ω : State) {A : RegionAbs} {absId : AbsId}
    (hne : A.absId ≠ absId) :
    (Ω.pushAbs A).removeAbs absId = (Ω.removeAbs absId).pushAbs A := by
  cases Ω with
  | mk env abs =>
    have htrue : (A.absId != absId) = Bool.true := bne_iff_ne.mpr hne
    simp [State.pushAbs, State.removeAbs, List.filter_append, htrue]

theorem State.removeAbs_pushAbsList_of_not_mem (Ω : State) {As : List RegionAbs} {absId : AbsId}
    (hnot : ∀ B ∈ As, B.absId ≠ absId) :
    (Ω.pushAbsList As).removeAbs absId = (Ω.removeAbs absId).pushAbsList As := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbsList, State.removeAbs, List.filter_append, State.mk.injEq, true_and]
    congr 1
    rw [List.filter_eq_self]
    intro B hB
    exact bne_iff_ne.mpr (hnot B hB)

theorem State.removeAbs_pushAbsList_of_fresh {Ω : State} {As : List RegionAbs} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.pushAbsList As).removeAbs absId = Ω.pushAbsList (As.filter (·.absId != absId)) := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbsList, State.removeAbs, List.filter_append, State.mk.injEq, true_and]
    congr 1
    rw [List.filter_eq_self]
    intro B hB
    exact bne_iff_ne.mpr (fun hEq => hfresh ⟨B, hB, hEq⟩)

theorem State.removeAbs_updateAbsVals_self (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').removeAbs absId = Ω.removeAbs absId := by
  cases Ω with
  | mk env abs =>
    simp only [State.updateAbsVals, State.removeAbs, State.mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : B.absId == absId
      · have hfalse : (B.absId != absId) = Bool.false := by
          simpa [bne] using h
        simp only [h, hfalse, ↓reduceIte, Bool.false_eq_true, ih]
      · have hne : (B.absId != absId) = Bool.true := by
          simpa [bne] using h
        simp only [h, hne, Bool.false_eq_true, ↓reduceIte, ih]

theorem State.removeAbs_updateAbsVals_ne (Ω : State) {absId₁ absId₂ : AbsId}
    (hne : absId₁ ≠ absId₂) (vals' : List Val) :
    (Ω.updateAbsVals absId₁ vals').removeAbs absId₂ =
      (Ω.removeAbs absId₂).updateAbsVals absId₁ vals' := by
  cases Ω with
  | mk env abs =>
    simp only [State.updateAbsVals, State.removeAbs, State.mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h₁ : B.absId == absId₁
      · have hEq : B.absId = absId₁ := eq_of_beq h₁
        have h₂ : (B.absId != absId₂) = Bool.true := bne_iff_ne.mpr (hEq ▸ hne)
        simp only [h₁, h₂, ↓reduceIte, List.map_cons, ih]
      · by_cases h₂ : B.absId != absId₂ <;>
          simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

theorem State.removeAbs_substLoan (Ω : State) (ℓ₁ ℓ₀ : Loan) (absId : AbsId) :
    (Ω.substLoan ℓ₁ ℓ₀).removeAbs absId = (Ω.removeAbs absId).substLoan ℓ₁ ℓ₀ := by
  cases Ω with
  | mk env abs =>
    simp only [State.substLoan, State.removeAbs, State.mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have habs : (B.substLoan ℓ₁ ℓ₀).absId = B.absId := rfl
      simp only [List.map_cons, List.filter_cons, habs]
      split <;> simp [ih]

theorem State.findAbs?_substLoan (Ω : State) (ℓ₁ ℓ₀ : Loan) (absId : AbsId) :
    (Ω.substLoan ℓ₁ ℓ₀).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substLoan ℓ₁ ℓ₀) := by
  cases Ω with
  | mk env abs =>
    simp only [State.substLoan, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have habs : (B.substLoan ℓ₁ ℓ₀).absId = B.absId := rfl
      simp only [List.map_cons, List.find?_cons, habs]
      split <;> simp [ih]

theorem State.lookup_removeAbs_ne_root (Ω : State) {h : Hole} {absId : AbsId}
    (hne : h.root.absId? ≠ some absId) :
    (Ω.removeAbs absId).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs absId₁ idx =>
    have hne_id : absId₁ ≠ absId := fun hEq => hne (by simp [Hole.root, HoleRoot.absId?, hEq])
    simp [State.lookup, State.findAbs?_removeAbs_ne Ω hne_id]
  | step h₀ δ ih =>
    cases δ <;> simp [State.lookup, ih hne]
theorem State.update_removeAbs_ne_root {Ω Ω₁ : State} {h : Hole} {w : Val} {absId : AbsId}
    (hne : h.root.absId? ≠ some absId)
    (hupd : Ω.update h w = some Ω₁) :
    (Ω.removeAbs absId).update h w = some (Ω₁.removeAbs absId) := by
  induction h generalizing w Ω₁ with
  | id _ =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId₁ idx =>
    have hne_id : absId₁ ≠ absId := fun hEq => hne (by simp [Hole.root, HoleRoot.absId?, hEq])
    simp only [State.update, State.findAbs?_removeAbs_ne Ω hne_id] at hupd ⊢
    cases hfind : Ω.findAbs? absId₁ with
    | none => simp [hfind] at hupd
    | some A₁ =>
      by_cases hlt : idx < A₁.vals.length
      · simp only [hfind, hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        exact (State.removeAbs_updateAbsVals_ne Ω hne_id _).symm
      · simp [hfind, hlt] at hupd
  | step h₀ δ ih =>
    have hlook_eq := State.lookup_removeAbs_ne_root Ω (h := h₀) hne
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd

theorem State.updateAll_removeAbs_ne_root {Ω Ω₁ : State} {hs : List Hole} {w : Val} {absId : AbsId}
    (hne : ∀ h ∈ hs, h.root.absId? ≠ some absId)
    (hupds : Ω.updateAll hs w = some Ω₁) :
    (Ω.removeAbs absId).updateAll hs w = some (Ω₁.removeAbs absId) := by
  induction hs generalizing Ω with
  | nil =>
    simp only [State.updateAll, Option.some.injEq] at hupds
    subst hupds
    rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd : Ω.update h w with
    | none => simp [hupd] at hupds
    | some Ω_mid =>
      simp only [hupd] at hupds
      rw [State.update_removeAbs_ne_root (hne h (.head hs)) hupd]
      exact ih (fun h' hh' => hne h' (.tail h hh')) hupds

theorem ReleaseAbsValsMin.removeAbs_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) (absId : AbsId) :
    ReleaseAbsValsMin bound (Ω.removeAbs absId) vs (Ω'.removeAbs absId) pairs shrPairs := by
  simp only [State.removeAbs, hrel.abs_eq]
  apply hrel.with_abs
  intro σ _ ⟨B, hB, hcon⟩
  exact ⟨B, (List.mem_filter.mp hB).1, hcon⟩

theorem ReleaseAbsValsMin.pushAbs_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {A : RegionAbs}
    (hsym : ∀ v ∈ A.vals, v.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.pushAbs A) vs (Ω'.pushAbs A) pairs shrPairs := by
  simp only [State.pushAbs, hrel.abs_eq]
  apply hrel.with_abs
  intro σ hgt ⟨B, hB, hcon⟩
  rcases List.mem_append.mp hB with hB_old | hB_new
  · exact ⟨B, hB_old, hcon⟩
  · simp only [List.mem_singleton] at hB_new; subst hB_new
    simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    rw [Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt (hsym v hv) hgt)] at hcon_v
    contradiction

theorem ReleaseAbsValsMin.pushAbsList_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {As : List RegionAbs}
    (hsym : ∀ A ∈ As, ∀ v ∈ A.vals, v.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.pushAbsList As) vs (Ω'.pushAbsList As) pairs shrPairs := by
  simp only [State.pushAbsList, hrel.abs_eq]
  apply hrel.with_abs
  intro σ hgt ⟨B, hB, hcon⟩
  rcases List.mem_append.mp hB with hB_old | hB_new
  · exact ⟨B, hB_old, hcon⟩
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    rw [Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt (hsym B hB_new v hv) hgt)] at hcon_v
    contradiction

theorem ReleaseAbsValsMin.updateAbsVals_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {absId : AbsId} {vals' : List Val}
    (hsym : ∀ v ∈ vals', v.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.updateAbsVals absId vals') vs (Ω'.updateAbsVals absId vals') pairs shrPairs := by
  simp only [State.updateAbsVals, hrel.abs_eq]
  apply hrel.with_abs
  intro σ hgt ⟨B', hB', hcon⟩
  simp only [List.mem_map] at hB'
  obtain ⟨B, hB, hB'_eq⟩ := hB'
  by_cases h : B.absId == absId
  · simp only [h, ↓reduceIte] at hB'_eq; subst hB'_eq
    simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    rw [Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt (hsym v hv) hgt)] at hcon_v
    contradiction
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq; subst hB'_eq
    exact ⟨B, hB, hcon⟩

/-- Mode conversion: any `ReorgEnv m S S'` holds in `.llbcPlus`. -/
theorem ReorgEnv.to_llbcPlus {m : SymMode} {S S' : EnvState}
    (h : ReorgEnv m S S') : ReorgEnv .llbcPlus S S' :=
  h.mono_mode (fun _ => Or.inl rfl)

theorem Hole.root_absId?_eq_none_of_not_insideAbs {h : Hole}
    (hnot : h.insideAbs = Bool.false) :
    h.root.absId? = Option.none := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnot
  | step h₀ _ ih => exact ih hnot

theorem Hole.root_absId?_ne_some_of_not_insideAbs {h : Hole}
    (hnot : h.insideAbs = Bool.false) (absId : AbsId) :
    h.root.absId? ≠ some absId := by
  rw [Hole.root_absId?_eq_none_of_not_insideAbs hnot]
  intro hc; cases hc

theorem State.findAbs?_of_update_ne_root_absId {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hne : h.root.absId? ≠ some absId)
    (hupd : Ω.update h w = some Ω') :
    Ω'.findAbs? absId = Ω.findAbs? absId := by
  induction h generalizing w Ω' with
  | id _ =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs absId₁ idx =>
    have hne_id : absId₁ ≠ absId := fun hEq => hne (by simp [Hole.root, HoleRoot.absId?, hEq])
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId₁ with
    | none => simp [hfind] at hupd
    | some A₁ =>
      by_cases hlt : idx < A₁.vals.length
      · simp only [hfind, hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        exact State.findAbs?_updateAbsVals_ne Ω hne_id.symm _
      · simp [hfind, hlt] at hupd
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hne hupd

theorem State.findAbs?_of_updateAll_ne_root_absId {Ω Ω' : State} {hs : List Hole} {w : Val} {absId : AbsId}
    (hne : ∀ h ∈ hs, h.root.absId? ≠ some absId)
    (hupds : Ω.updateAll hs w = some Ω') :
    Ω'.findAbs? absId = Ω.findAbs? absId := by
  induction hs generalizing Ω with
  | nil =>
    simp only [State.updateAll, Option.some.injEq] at hupds
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd : Ω.update h w with
    | none => simp [hupd] at hupds
    | some Ω_mid =>
      simp only [hupd] at hupds
      rw [ih (fun h' hh' => hne h' (.tail h hh')) hupds]
      exact State.findAbs?_of_update_ne_root_absId (hne h (.head hs)) hupd

theorem State.FreshAbsId.of_removeAbs {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (absId' : AbsId) :
    (Ω.removeAbs absId').FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  exact hfresh ⟨B, (List.mem_filter.mp hB).1, hEq⟩

theorem ReleaseAbsValsMin.freshAbsId {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    Ω'.FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  rw [hrel.abs_eq] at hB
  exact hfresh ⟨B, hB, hEq⟩

theorem ReleaseAbsValsMin.freshSym_of_le_bound {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {σ : SymId}
    (hle : σ ≤ bound) (hfresh : Ω.FreshSym σ) :
    Ω'.FreshSym σ := by
  induction hrel with
  | nil _ => exact hfresh
  | plain _ _ ih => exact ih hfresh
  | @sharedBorrow _ _ ℓ τ _ u _ _ _ _ _ ih =>
    exact ih (State.FreshSym.of_update (h := .id (.unnamed u)) hfresh rfl rfl)
  | @mutBorrow _ _ ℓ v' _ u σ' τ _ _ _ hgt _ _ _ _ _ _ ih =>
    have hne : σ ≠ σ' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hgt)
    exact ih (State.FreshSym.of_update (h := .id (.unnamed u)) hfresh rfl (by simp [Val.containsSym, hne]))

theorem State.FreshLoan.of_removeAbs {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (absId : AbsId) :
    (Ω.removeAbs absId).FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)

theorem State.FreshSym.of_removeAbs {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (absId : AbsId) :
    (Ω.removeAbs absId).FreshSym σ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)

theorem State.not_containsBorrowShrRes_of_removeAbs {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (absId : AbsId) :
    ¬ (Ω.removeAbs absId).containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)



/-! ## Section 4: Constructive Commutation Lemmas for `ReorgEnv.endAbstraction` -/

theorem ReleaseAbsValsMin.pullback_set {bound : Nat} {Ω_l Ω'_r : State} {id : Ident} {v₀ : Val}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound (Ω_l.set id v₀) vs Ω'_r pairs shrPairs)
    (hnone : Ω_l id = none)
    (hid : id.unnamedId ≤ bound) :
    ∃ Ω'_l, ReleaseAbsValsMin bound Ω_l vs Ω'_l pairs shrPairs ∧ Ω'_r = Ω'_l.set id v₀ := by
  have herase : ReleaseAbsValsMin bound Ω_l vs (Ω'_r.erase id) pairs shrPairs := by
    have h := hrel.erase_comm hid
    rwa [State.erase_set_of_none hnone] at h
  have hget : Ω'_r id = some v₀ := by rw [hrel.apply_le_bound hid, State.set_self]
  exact ⟨Ω'_r.erase id, herase, (State.set_erase_of_eq hget).symm⟩

theorem ReleaseAbsValsMin.pullback_update {bound : Nat} {Ω_l Ω_r Ω'_r : State} {h : Hole} {w : Val}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hupd : Ω_l.update h w = some Ω_r)
    (hroot : h.root.unnamedId ≤ bound)
    (hfresh_imp : ∀ σ, bound < σ → Ω_r.FreshSym σ → Ω_l.FreshSym σ)
    (hrel : ReleaseAbsValsMin bound Ω_r vs Ω'_r pairs shrPairs) :
    ∃ Ω'_l, ReleaseAbsValsMin bound Ω_l vs Ω'_l pairs shrPairs ∧ Ω'_l.update h w = some Ω'_r := by
  induction hrel generalizing Ω_l with
  | nil _ => exact ⟨Ω_l, .nil Ω_l, hupd⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'_l, hrel_l, hupd_l⟩ := ih hupd hfresh_imp
    exact ⟨Ω'_l, .plain hplain hrel_l, hupd_l⟩
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ hgt hfresh _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgt
    have hfresh_l : Ω_l (.unnamed u) = none := by rw [← State.update_apply_ne_root hupd hne, hfresh]
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).update h w =
        some (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)) := by
      rw [State.update_set_ne_root Ω_l (.borrowShr ℓ τ) w hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).FreshSym σ := fun σ hσ hfr_set => by
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfresh] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl rfl
    obtain ⟨Ω'_l, hrel_l, hupd_l⟩ := ih hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .sharedBorrow hgt hfresh_l hrel_l, hupd_l⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ₀ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgtAnon
    have hfreshAnon_l : Ω_l (.unnamed u) = none := by rw [← State.update_apply_ne_root hupd hne, hfreshAnon]
    have hfreshSym_l : Ω_l.FreshSym σ₀ := hfresh_imp σ₀ hgtSym hfreshSym
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).update h w =
        some (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))) := by
      rw [State.update_set_ne_root Ω_l (.borrowMut ℓ (.sym σ₀ τ)) w hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ := fun σ hσ hfr_set => by
      have hne_σ : σ ≠ σ₀ := fun hEq => by
        subst hEq
        exact hfr_set (Or.inl ⟨.unnamed u, .borrowMut ℓ (.sym σ τ), State.set_self Ω₀ (.unnamed u) _, by simp [Val.containsSym]⟩)
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v'', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfreshAnon] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v'', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl (by simp [Val.containsSym, hne_σ])
    obtain ⟨Ω'_l, hrel_l, hupd_l⟩ := ih hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .mutBorrow hgtAnon hgtSym hfreshAnon_l hfreshSym_l hrel_l hsize hty hv', hupd_l⟩

theorem ReleaseAbsValsMin.shrPairs_gt_bound {bound : Nat} {Ω : State} {vs : List Val} {Ω' : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) :
    ∀ {u ℓ τ}, (u, ℓ, τ) ∈ shrPairs → bound < u := by
  induction hrel with
  | nil _ => intro _ _ _ h; cases h
  | plain _ _ ih => exact ih
  | sharedBorrow hgt _ _ ih =>
    intro u ℓ τ hm
    rcases List.mem_cons.mp hm with hEq | hm'
    · cases hEq; exact hgt
    · exact ih hm'
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih

theorem lookup?_symVar_bindReleaseTupleEnv_of_mem (ρ₁ ρ₂ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) {σ : SymId}
    (hmem : ∃ u τ, (u, σ, τ) ∈ pairs) :
    (bindReleaseTupleEnv ρ₁ pairs hv?).lookup? (symVar σ) =
    (bindReleaseTupleEnv ρ₂ pairs hv?).lookup? (symVar σ) := by
  induction pairs generalizing ρ₁ ρ₂ hv? with
  | nil => rcases hmem with ⟨_, _, h⟩; cases h
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    have hstep (w : HLLC.Val) (hv_next? : Option HLLC.Val) :
        (bindReleaseTupleEnv ((ρ₁.set (symVar σ₀) w).set (anonVar u₀) w) rest hv_next?).lookup? (symVar σ) =
        (bindReleaseTupleEnv ((ρ₂.set (symVar σ₀) w).set (anonVar u₀) w) rest hv_next?).lookup? (symVar σ) := by
      by_cases hrest : ∃ u τ, (u, σ, τ) ∈ rest
      · exact ih _ _ hv_next? hrest
      · rcases hmem with ⟨u, τ, hm⟩
        rcases List.mem_cons.mp hm with hEq | hm'
        · cases hEq
          exact lookup?_symVar_bindReleaseTupleEnv_congr rest hv_next? (by simp)
        · exact False.elim (hrest ⟨u, τ, hm'⟩)
    cases rest with
    | nil => exact hstep _ none
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact hstep v₀ (some v_rest)
        | _ => exact hstep _ none
      | none => exact hstep _ none

theorem lookup?_anonVar_bindReleaseTupleEnv_of_not_mem (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) {u : Unnamed}
    (hnot : ∀ σ τ, (u, σ, τ) ∉ pairs) :
    (bindReleaseTupleEnv ρ pairs hv?).lookup? (anonVar u) = ρ.lookup? (anonVar u) := by
  induction pairs generalizing ρ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    have hne : anonVar u ≠ anonVar u₀ := mt anonVar_inj.mp fun he => hnot σ₀ τ₀ (he ▸ .head _)
    have hstep (w : HLLC.Val) :
        (((ρ.set (symVar σ₀) w).set (anonVar u₀) w).lookup? (anonVar u)) = ρ.lookup? (anonVar u) := by
      simp [hne, anonVar_ne_symVar u σ₀]
    have hnot' : ∀ σ τ, (u, σ, τ) ∉ rest := fun σ τ hm => hnot σ τ (.tail _ hm)
    cases rest with
    | nil => exact hstep _
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact (ih _ (some v_rest) hnot').trans (hstep v₀)
        | _ => exact (ih _ none hnot').trans (hstep _)
      | none => exact (ih _ none hnot').trans (hstep _)

theorem BindShrReleasesEnv.lookup?_anonVar_of_not_mem {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (h : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out) {u : Unnamed}
    (hnot : ∀ ℓ τ, (u, ℓ, τ) ∉ shrPairs) :
    ρ_out.lookup? (anonVar u) = ρ.lookup? (anonVar u) := by
  induction h with
  | nil _ => rfl
  | @cons u₀ ℓ₀ τ₀ rest _ _ hv? _ _ ih =>
    have hne : anonVar u ≠ anonVar u₀ := mt anonVar_inj.mp fun he => hnot ℓ₀ τ₀ (he ▸ .head _)
    exact (ih fun ℓ τ hm => hnot ℓ τ (.tail _ hm)).trans (HLLCEnv.lookup?_setOpt_of_ne _ hne hv?)

theorem ApplyReleaseAbsValsEnv.lookup?_anonVar_of_not_mem {Ω_rem : State} {absId : AbsId}
    {ρ ρ' : HLLCEnv} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ') {u : Unnamed}
    (hp : ∀ σ τ, (u, σ, τ) ∉ pairs) (hs : ∀ ℓ τ, (u, ℓ, τ) ∉ shrPairs) :
    ρ'.lookup? (anonVar u) = ρ.lookup? (anonVar u) := by
  cases h with
  | mk _ hshr =>
    rw [hshr.lookup?_anonVar_of_not_mem hs, lookup?_anonVar_bindReleaseTupleEnv_of_not_mem _ _ _ hp]
    simp [anonVar_ne_backVar u absId]

theorem ApplyReleaseAbsValsEnv.sym_back_eq_of_backVar_eq {Ω_rem₁ Ω_rem₂ : State} {a : AbsId}
    {ρ₁ ρ₂ ρ'₁ ρ'₂ : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h₁ : ApplyReleaseAbsValsEnv Ω_rem₁ a ρ₁ pairs shrPairs ρ'₁)
    (h₂ : ApplyReleaseAbsValsEnv Ω_rem₂ a ρ₂ pairs shrPairs ρ'₂)
    (hback : ∃ x₀ b₀, ρ₁.lookup? (backVar a) = some (.lam x₀ b₀) ∧
                      ρ₂.lookup? (backVar a) = some (.lam x₀ b₀)) :
    (∀ b, ρ'₁.lookup? (backVar b) = (ρ₁.erase (backVar a)).lookup? (backVar b) ∧
          ρ'₂.lookup? (backVar b) = (ρ₂.erase (backVar a)).lookup? (backVar b)) ∧
    (∀ σ₀, ((∃ u τ, (u, σ₀, τ) ∈ pairs) ∧ ρ'₁.lookup? (symVar σ₀) = ρ'₂.lookup? (symVar σ₀)) ∨
           ((∀ u τ, (u, σ₀, τ) ∉ pairs) ∧
            ρ'₁.lookup? (symVar σ₀) = ρ₁.lookup? (symVar σ₀) ∧
            ρ'₂.lookup? (symVar σ₀) = ρ₂.lookup? (symVar σ₀))) := by
  rcases hback with ⟨x₀, b₀, hb₁, hb₂⟩
  cases h₁ with
  | mk hev₁ hshr₁ =>
    cases h₂ with
    | mk hev₂ hshr₂ =>
      have he₁ : ((HLLC.Expr.app (.var (backVar a)) (.val (.lit .unit))).substMany ρ₁) =
          .app (.val (.lam x₀ b₀)) (.val (.lit .unit)) := by
        simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hb₁]
      have he₂ : ((HLLC.Expr.app (.var (backVar a)) (.val (.lit .unit))).substMany ρ₂) =
          .app (.val (.lam x₀ b₀)) (.val (.lit .unit)) := by
        simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hb₂]
      rw [he₁] at hev₁; rw [he₂] at hev₂
      cases hev₁.det hev₂
      refine ⟨fun b => ⟨(hshr₁.lookup?_backVar b).trans (lookup?_backVar_bindReleaseTupleEnv _ _ _ b),
                        (hshr₂.lookup?_backVar b).trans (lookup?_backVar_bindReleaseTupleEnv _ _ _ b)⟩,
              fun σ₀ => ?_⟩
      by_cases hm : ∃ u τ, (u, σ₀, τ) ∈ pairs
      · exact .inl ⟨hm, (hshr₁.lookup?_symVar σ₀).trans
          ((lookup?_symVar_bindReleaseTupleEnv_of_mem _ _ _ _ hm).trans (hshr₂.lookup?_symVar σ₀).symm)⟩
      · have hnot : ∀ u τ, (u, σ₀, τ) ∉ pairs := fun u τ h => hm ⟨u, τ, h⟩
        refine .inr ⟨hnot, ?_, ?_⟩
        · rw [hshr₁.lookup?_symVar, lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnot]
          simp [symVar_ne_backVar σ₀ a]
        · rw [hshr₂.lookup?_symVar, lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnot]
          simp [symVar_ne_backVar σ₀ a]

theorem EvalVal.of_isPlainVal {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val} {out : Option HLLC.Val}
    (hplain : v.isPlainVal = Bool.true) (hev : EvalVal Ω₁ ρ₁ v out)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ v out := by
  induction v generalizing out with
  | lit l => cases hev; exact .lit l
  | sym σ τ =>
    cases hev
    rw [← hsym σ (by simp [Val.containsSym])]; exact .sym σ τ
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    cases hev with
    | pair ha hb =>
      exact .pair (iha hplain.1 ha fun σ hc => hsym σ (by simp [Val.containsSym, hc]))
                  (ihb hplain.2 hb fun σ hc => hsym σ (by simp [Val.containsSym, hc]))
  | left a τ ih =>
    cases hev with | left _ ha => exact .left τ (ih hplain ha fun σ hc => hsym σ (by simpa [Val.containsSym] using hc))
  | right a τ ih =>
    cases hev with | right _ ha => exact .right τ (ih hplain ha fun σ hc => hsym σ (by simpa [Val.containsSym] using hc))
  | bot _ | ignored _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.isPlainVal] at hplain

@[simp] theorem HLLC.Expr.substMany_panic (ρ : HLLCEnv) :
    (HLLC.Expr.panic).substMany ρ = .panic := by
  induction ρ with | nil => rfl | cons _ _ ih => exact ih

@[simp] theorem HLLC.Expr.substMany_pair (e₀ e₁ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.pair e₀ e₁).substMany ρ = .pair (e₀.substMany ρ) (e₁.substMany ρ) := by
  induction ρ generalizing e₀ e₁ with | nil => rfl | cons p _ ih => exact ih (e₀.subst p.1 p.2) (e₁.subst p.1 p.2)

@[simp] theorem HLLC.Expr.substMany_fst (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.fst e).substMany ρ = .fst (e.substMany ρ) := by
  induction ρ generalizing e with | nil => rfl | cons p _ ih => exact ih (e.subst p.1 p.2)

@[simp] theorem HLLC.Expr.substMany_snd (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.snd e).substMany ρ = .snd (e.substMany ρ) := by
  induction ρ generalizing e with | nil => rfl | cons p _ ih => exact ih (e.subst p.1 p.2)

@[simp] theorem HLLC.Expr.substMany_inl (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.inl e).substMany ρ = .inl (e.substMany ρ) := by
  induction ρ generalizing e with | nil => rfl | cons p _ ih => exact ih (e.subst p.1 p.2)

@[simp] theorem HLLC.Expr.substMany_inr (e : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.inr e).substMany ρ = .inr (e.substMany ρ) := by
  induction ρ generalizing e with | nil => rfl | cons p _ ih => exact ih (e.subst p.1 p.2)

theorem HLLC.Expr.substMany_letIn (x : Var) (e₁ e₂ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.letIn x e₁ e₂).substMany ρ = .letIn x (e₁.substMany ρ) (e₂.substMany (ρ.erase x)) := by
  induction ρ generalizing e₁ e₂ with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLC.Expr.substMany, List.foldl_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases h : k = x
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact ih (e₁.subst k v) e₂
    · have hxk : (x == k) = Bool.false := beq_false_of_ne (Ne.symm h)
      simp only [h, hxk, ↓reduceIte]; exact ih (e₁.subst k v) (e₂.subst k v)

theorem HLLC.Expr.substMany_matchSum (e : HLLC.Expr) (x₁ : Var) (e₁ : HLLC.Expr) (x₂ : Var) (e₂ : HLLC.Expr) (ρ : HLLCEnv) :
    (HLLC.Expr.matchSum e x₁ e₁ x₂ e₂).substMany ρ =
      .matchSum (e.substMany ρ) x₁ (e₁.substMany (ρ.erase x₁)) x₂ (e₂.substMany (ρ.erase x₂)) := by
  induction ρ generalizing e e₁ e₂ with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLC.Expr.substMany, List.foldl_cons, HLLC.Expr.subst, HLLCEnv.erase]
    by_cases h₁ : k = x₁ <;> by_cases h₂ : k = x₂
    · subst h₁; subst h₂; simp only [beq_self_eq_true, ↓reduceIte]; exact ih (e.subst k v) e₁ e₂
    · subst h₁
      have hx₂ : (x₂ == k) = Bool.false := beq_false_of_ne (Ne.symm h₂)
      simp only [beq_self_eq_true, h₂, hx₂, ↓reduceIte]; exact ih (e.subst k v) e₁ (e₂.subst k v)
    · subst h₂
      have hx₁ : (x₁ == k) = Bool.false := beq_false_of_ne (Ne.symm h₁)
      simp only [beq_self_eq_true, h₁, hx₁, ↓reduceIte]; exact ih (e.subst k v) (e₁.subst k v) e₂
    · have hx₁ : (x₁ == k) = Bool.false := beq_false_of_ne (Ne.symm h₁)
      have hx₂ : (x₂ == k) = Bool.false := beq_false_of_ne (Ne.symm h₂)
      simp only [h₁, h₂, hx₁, hx₂, ↓reduceIte]; exact ih (e.subst k v) (e₁.subst k v) (e₂.subst k v)

def HLLC.Expr.SubstOn (P : Var → Prop) (e : HLLC.Expr) : Prop :=
  ∀ ρ₁ ρ₂ : HLLCEnv, (∀ y, P y → ρ₁.lookup? y = ρ₂.lookup? y) → e.substMany ρ₁ = e.substMany ρ₂

theorem HLLC.Expr.SubstOn.letIn {P : Var → Prop} (x : Var) {e₁ e₂ : HLLC.Expr}
    (h₁ : SubstOn P e₁) (h₂ : SubstOn P e₂) : SubstOn P (.letIn x e₁ e₂) := fun ρ₁ ρ₂ h => by
  rw [substMany_letIn, substMany_letIn, h₁ ρ₁ ρ₂ h,
      h₂ (ρ₁.erase x) (ρ₂.erase x) (fun y hy => by simp [h y hy])]

theorem HLLC.Expr.SubstOn.mkTupleExpr {P : Var → Prop} :
    ∀ {es : List HLLC.Expr}, (∀ e ∈ es, SubstOn P e) → SubstOn P (mkTupleExpr es)
  | [], _ => fun _ _ _ => by simp [_root_.LeanDev.LLBCSharp.mkTupleExpr]
  | [e], he => he e (.head _)
  | e :: e' :: es, he => fun ρ₁ ρ₂ h => by
    simp [_root_.LeanDev.LLBCSharp.mkTupleExpr, he e (.head _) ρ₁ ρ₂ h,
          SubstOn.mkTupleExpr (fun w hw => he w (.tail _ hw)) ρ₁ ρ₂ h]

theorem HLLC.Expr.SubstOn.letTuple {P : Var → Prop} (htmp : ∀ i, P (tmpVar i)) :
    ∀ {xs : List Var} {e_tup body : HLLC.Expr} (tmpBase : Nat),
      (∀ x ∈ xs, P x) → SubstOn P e_tup → SubstOn P body →
      SubstOn P (_root_.LeanDev.LLBCSharp.letTuple xs e_tup body tmpBase)
  | [], _, _, tmpBase, _, he, hb => SubstOn.letIn (tmpVar tmpBase) he hb
  | [x], _, _, _, _, he, hb => SubstOn.letIn x he hb
  | x :: x' :: rest, _, _, tmpBase, hxs, he, hb =>
    SubstOn.letIn (tmpVar tmpBase) he
      (SubstOn.letIn x
        (fun ρ₁ ρ₂ h => by simp [HLLC.Expr.substMany_var, h _ (htmp tmpBase)])
        (SubstOn.letTuple htmp (tmpBase + 1) (fun y hy => hxs y (.tail _ hy))
          (fun ρ₁ ρ₂ h => by simp [HLLC.Expr.substMany_var, h _ (htmp tmpBase)])
          hb))

theorem HLLC.Expr.SubstOn.lookupLoanExpr {P : Var → Prop} :
    ∀ {table : List ((Loan × HLLC.Ty) × HLLC.Expr)} (p : Loan × HLLC.Ty),
      (∀ q e, (q, e) ∈ table → SubstOn P e) →
      SubstOn P (_root_.LeanDev.LLBCSharp.lookupLoanExpr table p)
  | [], _, _ => fun _ _ _ => by simp [_root_.LeanDev.LLBCSharp.lookupLoanExpr]
  | (q, e) :: rest, p, ht => by
    unfold _root_.LeanDev.LLBCSharp.lookupLoanExpr
    simp only [List.findSome?_cons]
    by_cases hqp : q == p
    · simp only [hqp, ↓reduceIte]; exact ht q e (.head _)
    · simp only [hqp]
      exact SubstOn.lookupLoanExpr p (fun q' e' hm => ht q' e' (.tail _ hm))

theorem HLLC.Expr.SubstOn.lookupLoanVarExpr {P : Var → Prop}
    {table : List ((Loan × HLLC.Ty) × Var)} (p : Loan × HLLC.Ty)
    (ht : ∀ q x, (q, x) ∈ table → P x) :
    SubstOn P (_root_.LeanDev.LLBCSharp.lookupLoanVarExpr table p) :=
  SubstOn.lookupLoanExpr p fun _ _ hm => by
    obtain ⟨⟨q, x⟩, hqx, hEq⟩ := List.mem_map.mp hm
    injection hEq with _ hEq₂; subst hEq₂
    exact fun ρ₁ ρ₂ h => by simp [HLLC.Expr.substMany_var, h x (ht q x hqx)]

theorem applyAbsPermHLLC_lookup?_eq (A : RegionAbs) (vals' : List Val) {ρ₁ ρ₂ : HLLCEnv}
    (hno₁ : ρ₁.NoTmpVars) (hno₂ : ρ₂.NoTmpVars)
    (hback : ρ₁.lookup? (backVar A.absId) = ρ₂.lookup? (backVar A.absId)) (a : AbsId) :
    (applyAbsPermHLLC A vals' ρ₁).lookup? (backVar a) =
      if a = A.absId then (applyAbsPermHLLC A vals' ρ₂).lookup? (backVar A.absId)
      else ρ₁.lookup? (backVar a) := by
  by_cases ha : a = A.absId
  · subst ha
    let P : Var → Prop := fun y => y = backVar A.absId ∨ ∃ i, y = tmpVar i
    have htmp : ∀ i, P (tmpVar i) := fun i => .inr ⟨i, rfl⟩
    have hzip : ∀ (ls : List (Loan × HLLC.Ty)) (k : Nat) q x,
        (q, x) ∈ ls.zip ((List.range ls.length).map (fun i => tmpVar (k + i))) → P x := by
      intro ls k q x hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).2
      exact htmp _
    unfold applyAbsPermHLLC
    simp only [↓reduceIte, HLLCEnv.lookup?_set, Option.some.injEq, HLLC.Val.lam.injEq, true_and]
    refine HLLC.Expr.SubstOn.letTuple htmp _ (fun x hx => ?_)
      (fun ρa ρb h => by simp [HLLC.Expr.substMany_var, h _ (htmp 0)])
      (HLLC.Expr.SubstOn.letTuple htmp _ (fun x hx => ?_)
        (fun ρa ρb h => by
          simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inl rfl)]
          congr 1
          refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip _ _))
        (HLLC.Expr.SubstOn.mkTupleExpr (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip _ _)))) ρ₁ ρ₂ ?_
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _
    · rintro y (rfl | ⟨i, rfl⟩)
      · exact hback
      · exact (hno₁ i).trans (hno₂ i).symm
  · unfold applyAbsPermHLLC
    simp [ha, mt backVar_inj.mp ha]

private theorem substMany_project_closed {e : HLLC.Expr} (he : ∀ ρ : HLLCEnv, e.substMany ρ = e) (idx : Nat) :
    (∀ ρ, (projectFstExpr e).substMany ρ = projectFstExpr e) ∧
    (∀ ρ, (projectSndExpr e).substMany ρ = projectSndExpr e) ∧
    (∀ ρ, (projectSumLeftExpr e idx).substMany ρ = projectSumLeftExpr e idx) ∧
    (∀ ρ, (projectSumRightExpr e idx).substMany ρ = projectSumRightExpr e idx) := by
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun ρ => ?_, fun ρ => ?_⟩
  · cases e with
    | val hv => cases hv <;> simp [projectFstExpr]
    | pair e₀ e₁ => dsimp [projectFstExpr]; exact (HLLC.Expr.pair.inj (by simpa using he ρ)).1
    | _ => simp [projectFstExpr, he ρ]
  · cases e with
    | val hv => cases hv <;> simp [projectSndExpr]
    | pair e₀ e₁ => dsimp [projectSndExpr]; exact (HLLC.Expr.pair.inj (by simpa using he ρ)).2
    | _ => simp [projectSndExpr, he ρ]
  · cases e with
    | val hv =>
      cases hv with
      | inl w => dsimp [projectSumLeftExpr]; exact HLLC.Expr.substMany_val w ρ
      | _ => simp [projectSumLeftExpr, HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var]
    | inl e' => dsimp [projectSumLeftExpr]; exact HLLC.Expr.inl.inj (by simpa using he ρ)
    | _ => simp [projectSumLeftExpr, HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var, he ρ]
  · cases e with
    | val hv =>
      cases hv with
      | inr w => dsimp [projectSumRightExpr]; exact HLLC.Expr.substMany_val w ρ
      | _ => simp [projectSumRightExpr, HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var]
    | inr e' => dsimp [projectSumRightExpr]; exact HLLC.Expr.inr.inj (by simpa using he ρ)
    | _ => simp [projectSumRightExpr, HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var, he ρ]

theorem ToAbsEnv.reexec_closed {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ₁ ρ₁_out : HLLCEnv} {idx : Nat}
    (htoAbs : ToAbsEnv e_u v As ρ₁ idx ρ₁_out) (he : ∀ ρ : HLLCEnv, e_u.substMany ρ = e_u)
    (ρ₂ : HLLCEnv) :
    ∃ ρ₂_out, ToAbsEnv e_u v As ρ₂ idx ρ₂_out ∧
      (∀ σ, ρ₂_out.lookup? (symVar σ) = ρ₂.lookup? (symVar σ) ∧
            ρ₁_out.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) ∧
      (∀ b, (∀ B ∈ As, B.absId ≠ b) →
            ρ₂_out.lookup? (backVar b) = ρ₂.lookup? (backVar b) ∧
            ρ₁_out.lookup? (backVar b) = ρ₁.lookup? (backVar b)) ∧
      (∀ B ∈ As, ρ₂_out.lookup? (backVar B.absId) = ρ₁_out.lookup? (backVar B.absId)) := by
  induction htoAbs generalizing ρ₂ with
  | empty hp => exact ⟨ρ₂, .empty hp, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
  | plain a regs hp =>
    exact ⟨_, .plain a regs hp, fun σ => ⟨by simp [symVar_ne_backVar], by simp [symVar_ne_backVar]⟩,
      fun b hb => ⟨by simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))],
                   by simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))]⟩,
      fun B hB => by cases hB with | head => simp | tail _ h => cases h⟩
  | sharedBorrow a regs ℓ τ =>
    exact ⟨_, .sharedBorrow a regs ℓ τ, fun σ => ⟨by simp [symVar_ne_backVar], by simp [symVar_ne_backVar]⟩,
      fun b hb => ⟨by simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))],
                   by simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))]⟩,
      fun B hB => by cases hB with | head => simp | tail _ h => cases h⟩
  | mutLoan a regs ℓ τ =>
    exact ⟨_, .mutLoan a regs ℓ τ, fun σ => ⟨by simp [symVar_ne_backVar], by simp [symVar_ne_backVar]⟩,
      fun b hb => ⟨by simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))],
                   by simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))]⟩,
      fun B hB => by cases hB with | head => simp | tail _ h => cases h⟩
  | @sharedLoan e_cur a regs ℓ w ρ_cur idx₀ =>
    refine ⟨_, .sharedLoan a regs ℓ w,
      fun σ => ⟨by dsimp [applyToAbsSharedLoanEnv]; simp [symVar_ne_backVar],
                by dsimp [applyToAbsSharedLoanEnv]; simp [symVar_ne_backVar]⟩,
      fun b hb => ⟨by dsimp [applyToAbsSharedLoanEnv]; simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))],
                   by dsimp [applyToAbsSharedLoanEnv]; simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))]⟩,
      fun B hB => ?_⟩
    cases hB with
    | head => dsimp [applyToAbsSharedLoanEnv]; simp [he ρ₂, he ρ_cur]
    | tail _ h => cases h
  | @mutBorrow e_cur _ _ _ a regs _ ρ_cur idx₀ hnb hin hnm hsz hty =>
    refine ⟨_, .mutBorrow a regs hnb hin hnm hsz hty,
      fun σ => ⟨by dsimp [applyToAbsMutBorrowEnv]; simp [symVar_ne_backVar],
                by dsimp [applyToAbsMutBorrowEnv]; simp [symVar_ne_backVar]⟩,
      fun b hb => ⟨by dsimp [applyToAbsMutBorrowEnv]; simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))],
                   by dsimp [applyToAbsMutBorrowEnv]; simp [mt backVar_inj.mp (Ne.symm (hb _ (.head _)))]⟩,
      fun B hB => ?_⟩
    cases hB with
    | head => dsimp [applyToAbsMutBorrowEnv]; simp [he ρ₂, he ρ_cur]
    | tail _ h => cases h
  | @sumLeft e_cur _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ₂_out, hr, hp⟩ := ih (substMany_project_closed he idx₀).2.2.1 ρ₂
    exact ⟨ρ₂_out, .sumLeft hr, hp⟩
  | @sumRight e_cur _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ₂_out, hr, hp⟩ := ih (substMany_project_closed he idx₀).2.2.2 ρ₂
    exact ⟨ρ₂_out, .sumRight hr, hp⟩
  | @pair e_cur _ _ As_l As_r _ _ _ idx₀ _ _ hdisj ihl ihr =>
    obtain ⟨ρ₂_mid, hl₂, hs_l, hb_l, hm_l⟩ := ihl (substMany_project_closed he idx₀).1 ρ₂
    obtain ⟨ρ₂_out, hr₂, hs_r, hb_r, hm_r⟩ := ihr (substMany_project_closed he idx₀).2.1 ρ₂_mid
    refine ⟨ρ₂_out, .pair hl₂ hr₂ hdisj,
      fun σ => ⟨(hs_r σ).1.trans (hs_l σ).1, (hs_r σ).2.trans (hs_l σ).2⟩,
      fun b hb => ⟨(hb_r b (fun B hB => hb B (List.mem_append_right _ hB))).1.trans
                     (hb_l b (fun B hB => hb B (List.mem_append_left _ hB))).1,
                   (hb_r b (fun B hB => hb B (List.mem_append_right _ hB))).2.trans
                     (hb_l b (fun B hB => hb B (List.mem_append_left _ hB))).2⟩,
      fun B hB => ?_⟩
    rcases List.mem_append.mp hB with hBl | hBr
    · have hnot_r : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC hEq =>
        hdisj B.absId (List.mem_map_of_mem hBl) (hEq ▸ List.mem_map_of_mem hC)
      exact (hb_r B.absId hnot_r).1.trans ((hm_l B hBl).trans (hb_r B.absId hnot_r).2.symm)
    · exact hm_r B hBr

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.toSymbolic` when `h.root.absId? ≠ some A.absId`. -/
theorem ReorgEnv.endAbstraction_comm_toSymbolic_ne {S_l : EnvState} {Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {hv : HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : S_l.FreshSym σ)
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (heval : EvalVal S_l.Ω S_l.ρ v (some hv))
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (huniq_sym : h.UniqueAbsIn S_l.Ω)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId (S_l.ρ.set (symVar σ) hv) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)
  have hS_r : S_r.WF := (StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq_sym).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change Ω_r.findAbs? A.absId = some A at hA
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym (max σ h.root.unnamedId)
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h (.sym σ τ) = some (Ω_r.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  obtain ⟨Ω'_l, hrel_l_min, hupd_l'⟩ :=
    hmin.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hrel_l_min.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω'_l.FreshSym σ :=
    hrel_l_min.freshSym_of_le_bound
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (State.FreshSym.of_removeAbs hfresh A.absId)
  have huniq_sym' : h.UniqueAbsIn Ω'_l :=
    (hrel_l_min.uniqueAbsIn_iff h).mpr (huniq_sym.removeAbs A.absId)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hrel_l_min.to_releaseAbsValsHLLC
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .endAbstraction (Or.inl rfl) hA_l hrel_l_min.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; simp [(symVar_ne_backVar σ A.absId).symm, hA_ρ]⟩
  have hstep_sym : StateRelEnv (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.set (symVar σ) hv)) :=
    .toSymbolic hlook_l' hplain hfresh_l' hupd_l'
      (heval.of_isPlainVal hplain fun σ₀ hc => by
        have hcon := EnvState.containsSym_of_lookup hlook_rem hc
        rcases hsym_eq σ₀ with ⟨⟨u', τ', hm⟩, _⟩ | ⟨_, h₁, _⟩
        · exact False.elim (State.freshSym_of_maxSym_lt
            (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hmin.pairs_gt_bound hm).2) hcon)
        · exact h₁)
      hsize hty huniq_sym'
  have heq_mid : StateRelEnv ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.set (symVar σ) hv))
      (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelEnv.of_wf_sym_abs rfl (hstep_sym.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        by_cases he : σ₀ = σ
        · subst he
          have hnot_σ : ∀ u' τ', (u', σ₀, τ') ∉ pairs_min := fun _ _ hm =>
            Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (hmin.pairs_gt_bound hm).2
          rcases hsym_eq σ₀ with ⟨⟨u', τ', hm⟩, _⟩ | ⟨_, _, h₂⟩
          · exact False.elim (hnot_σ u' τ' hm)
          · rw [h₂]; dsimp [S_r, EnvState.stepTo]; simp
        · simp only [HLLCEnv.lookup?_set, mt symVar_inj.mp he, ↓reduceIte]
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · rw [h₁, h₂]; dsimp [S_r, EnvState.stepTo]; simp [mt symVar_inj.mp he])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        have h := (hback_eq B.absId).1.trans (by simp [(symVar_ne_backVar σ B.absId).symm] :
          (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
          ((S_l.ρ.set (symVar σ) hv).erase (backVar A.absId)).lookup? (backVar B.absId)) |>.trans (hback_eq B.absId).2.symm
        simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ B.absId).symm, ↓reduceIte] at hf₀
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep_sym.trans heq_mid).trans hrel_min.to_stateRelEnv⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.moveValue`. -/
theorem ReorgEnv.endAbstraction_comm_moveValue {S_l : EnvState} {Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {u : Unnamed} {τ : Ty} {hv? : Option HLLC.Val} {ρ_mv ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) v) h (S_l.ρ.setOpt (anonVar u) hv?) ρ_mv)
    (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hA : (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω₁.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω₁.set (.unnamed u) v).removeAbs A.absId) A.absId ρ_mv pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv
  have hS_r : S_r.WF :=
    (StateRelEnv.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_l
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_set] at hmin
  obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
    hmin.pullback_set hfresh (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h (.bot τ) = some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin₁.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
    rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]; exact hfresh
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
  obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h (fun _ hc => containsBorrowShrRes_of_lookup hlook_l' hc)
  obtain ⟨ρ'_mid, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find hS'_min hS'_min.wf_Ω hS'_min.uniqueLoanShr
    h (ρ'_l.setOpt (anonVar u) hv?') (fun _ _ => rfl)
  have hty_l' : EqUpToRegions (stateValTy Ω'_l v) τ := hty
  have hstep_mv : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
      ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) v) ρ'_mid) :=
    .moveValue hlook_l' hnoOuterLoan hnotInBor hnotInAbs hupd_l' hfresh_l' heval' href' hsize hnotBot hty_l'
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  have hmv_back (a : AbsId) : ρ_mv.lookup? (backVar a) = S_l.ρ.lookup? (backVar a) :=
    (href.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm hv?)
  have hmv_sym (σ₀ : SymId) : ρ_mv.lookup? (symVar σ₀) = S_l.ρ.lookup? (symVar σ₀) :=
    (href.lookup?_symVar σ₀).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm hv?)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, (hmv_back A.absId).trans hA_ρ⟩
  have heq_mid : StateRelEnv ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) v) ρ'_mid)
      (S_r.stepTo (Ω₁'_l.set (.unnamed u) v) ρ'_min) :=
    StateRelEnv.of_wf_sym_abs rfl (hstep_mv.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        rw [href'.lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · exact h₁.trans ((hmv_sym σ₀).symm.trans h₂.symm) |>.trans rfl)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        rw [href'.lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm,
            (hback_eq B.absId).1] at hf₀
        rw [(hback_eq B.absId).2] at hf₁
        dsimp [S_r, EnvState.stepTo] at hf₁
        have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
            (ρ_mv.erase (backVar A.absId)).lookup? (backVar B.absId) := by
          simp [HLLCEnv.lookup?_erase, hmv_back B.absId]
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep_mv.trans heq_mid).trans hrel_min.to_stateRelEnv⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.toAbs` when `∀ B ∈ As, B.absId ≠ A.absId`. -/
theorem ReorgEnv.endAbstraction_comm_toAbs_not_mem {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v : Val}
    {As : List RegionAbs} {e_src : HLLC.Expr} {ρ_out ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF)
    (hlook : S_l (.unnamed u) = some v)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
    (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, S_l.FreshAbsId B.absId)
    (hne : ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId)
      A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId)
      A.absId ρ_out pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out
  have hS_r : S_r.WF := (StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change ((S_l.Ω.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A at hA
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append] at hA
    cases hfind : S_l.Ω.findAbs? A.absId with
    | some B =>
      simp only [State.findAbs?] at hfind
      rw [hfind] at hA; simpa [State.findAbs?, hfind] using hA
    | none =>
      simp only [State.findAbs?] at hfind
      rw [hfind, Option.none_or] at hA
      exact False.elim (hne A (List.mem_of_find?_eq_some hA) rfl)
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_pushAbsList huniqA
  let bound := max u v.maxSym
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin
  rw [State.removeAbs_pushAbsList_of_not_mem _ hne, State.removeAbs_erase] at hmin
  let Ω_erased := (S_l.Ω.removeAbs A.absId).erase (.unnamed u)
  let Ω'_erased : State := { Ω'_min with abs := Ω_erased.abs }
  have hmin_erased : ReleaseAbsValsMin bound Ω_erased A.vals Ω'_erased pairs_min shrPairs_min :=
    hmin.with_abs (fun _ _ ⟨B, hB, hcon⟩ => ⟨B, List.mem_append_left As hB, hcon⟩)
  have hmin_set : ReleaseAbsValsMin bound (Ω_erased.set (.unnamed u) v) A.vals
      (Ω'_erased.set (.unnamed u) v) pairs_min shrPairs_min :=
    hmin_erased.set_comm (id := .unnamed u) (v₀ := v) (Nat.le_max_left u v.maxSym) (Nat.le_max_right u v.maxSym)
  have hlook_rem : (S_l.Ω.removeAbs A.absId) (.unnamed u) = some v := hlook
  rw [State.set_erase_of_eq hlook_rem] at hmin_set
  let Ω'_l := Ω'_erased.set (.unnamed u) v
  have hlook'_l : Ω'_l (.unnamed u) = some v := State.set_self _ _ _
  have herase'_l : Ω'_l.erase (.unnamed u) = Ω'_erased :=
    State.erase_set_of_none (by
      rw [hmin_erased.apply_le_bound (id := .unnamed u) (Nat.le_max_left u v.maxSym)]
      exact State.erase_self _ _) v
  have hpush_eq : (Ω'_l.erase (.unnamed u)).pushAbsList As = Ω'_min := by
    rw [herase'_l]
    refine State.ext (Ω₁ := Ω'_erased.pushAbsList As) (Ω₂ := Ω'_min) (fun _ => rfl) ?_
    simp only [State.pushAbsList, Ω'_erased, Ω_erased, State.erase_abs]; exact hmin.abs_eq.symm
  have hfresh'_l : ∀ B ∈ As, Ω'_l.FreshAbsId B.absId := fun B hB =>
    State.FreshAbsId.of_removeAbs (hfresh B hB) A.absId
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_set.to_releaseAbsValsHLLC
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .endAbstraction (Or.inl rfl) hA_l hmin_set.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
  have hu_eq : ρ'_l.lookup? (anonVar u) = S_l.ρ.lookup? (anonVar u) :=
    ha_l.lookup?_anonVar_of_not_mem
      (fun _ _ hm => Nat.not_lt.mpr (Nat.le_max_left u v.maxSym) (hmin.pairs_gt_bound hm).1)
      (fun _ _ hm => Nat.not_lt.mpr (Nat.le_max_left u v.maxSym) (hmin.shrPairs_gt_bound hm))
  have he_src : ∀ ρ : HLLCEnv, e_src.substMany ρ = e_src := by cases hsrc <;> intro _ <;> simp
  have hsrc' : ToAbsSourceExpr Ω'_l ρ'_l u v e_src := by
    cases hsrc with
    | bound hb => exact .bound (hu_eq.trans hb)
    | unbound hbot hu => exact .unbound hbot (hu_eq.trans hu)
  obtain ⟨ρ'_mid, htoAbs', hs_ta, hb_ta, hm_ta⟩ := htoAbs.reexec_closed he_src (ρ'_l.erase (anonVar u))
  have hstep_toAbs : StateRelEnv (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_mid) := by
    have h := StateRelEnv.toAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hlook'_l hsrc' htoAbs' hnodup hfresh'_l
    dsimp only [EnvState.stepTo] at h; rwa [hpush_eq] at h
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  have hA_out : ρ_out.lookup? (backVar A.absId) = S_l.ρ.lookup? (backVar A.absId) :=
    (hb_ta A.absId hne).2.trans (by simp [(anonVar_ne_backVar u A.absId).symm])
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_out.trans hA_ρ⟩
  dsimp [S_r, EnvState.stepTo] at hback_eq hsym_eq
  have heq_mid : StateRelEnv ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_mid) (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelEnv.of_wf_sym_abs rfl (hstep_toAbs.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        rw [(hs_ta σ₀).1]; simp only [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u σ₀).symm, ↓reduceIte]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · rw [h₁, h₂, (hs_ta σ₀).2]; simp [(anonVar_ne_symVar u σ₀).symm])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        by_cases hex : ∃ C ∈ As, C.absId = B.absId
        · obtain ⟨C, hC, hEq⟩ := hex
          have h := (hm_ta C hC).trans (by simp [mt backVar_inj.mp (hne C hC)] :
            ρ_out.lookup? (backVar C.absId) = (ρ_out.erase (backVar A.absId)).lookup? (backVar C.absId))
            |>.trans (hback_eq C.absId).2.symm
          rw [hEq] at h; rw [h, hf₁] at hf₀; injection hf₀ with hEq'; subst hEq'; exact .refl _
        · have hnotB : ∀ C ∈ As, C.absId ≠ B.absId := fun C hC hEq => hex ⟨C, hC, hEq⟩
          have h := (hb_ta B.absId hnotB).1.trans (by simp [(anonVar_ne_backVar u B.absId).symm]) |>.trans (hback_eq B.absId).1
            |>.trans (by simp [HLLCEnv.lookup?_erase, (hb_ta B.absId hnotB).2, (anonVar_ne_backVar u B.absId).symm] :
              (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
              (ρ_out.erase (backVar A.absId)).lookup? (backVar B.absId))
            |>.trans (hback_eq B.absId).2.symm
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep_toAbs.trans heq_mid).trans hrel_min.to_stateRelEnv⟩

theorem ReleaseAbsValsMin.with_abs_of_maxSym_le {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) {abs' : List RegionAbs}
    (hsym : ({ Ω with abs := abs' } : State).maxSym ≤ bound) :
    ReleaseAbsValsMin bound { Ω with abs := abs' } vs { Ω' with abs := abs' } pairs shrPairs := by
  apply hrel.with_abs
  intro σ hgt hA
  exact False.elim (State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt hsym hgt) (Or.inr hA))

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.clearAbs`. -/
theorem ReorgEnv.endAbstraction_comm_clearAbs {S_l : EnvState} {Ω'_r : State} {A_clear A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_clear : S_l.findAbs? A_clear.absId = some A_clear)
    (hempty : A_clear.vals = [])
    (huniq_clear : S_l.UniqueAbsAt A_clear.absId)
    (hA : (S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.removeAbs A_clear.absId).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.removeAbs A_clear.absId).removeAbs A.absId)
      A.absId (S_l.ρ.erase (backVar A_clear.absId)) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))
  have hS_r : S_r.WF := (StateRelEnv.clearAbs hA_clear hempty huniq_clear).preserves_wf hS_l
  have hne : A.absId ≠ A_clear.absId := fun hEq => by
    change (S_l.Ω.removeAbs A_clear.absId).findAbs? A.absId = some A at hA
    rw [hEq, State.findAbs?_removeAbs_self] at hA; contradiction
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change (S_l.Ω.removeAbs A_clear.absId).findAbs? A.absId = some A at hA
    rwa [State.findAbs?_removeAbs_ne S_l.Ω hne] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_removeAbs_ne hne huniqA
  let bound := (S_l.Ω.removeAbs A.absId).maxSym
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_comm] at hmin
  let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l pairs_min shrPairs_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
  have hA_clear' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_clear.absId = some A_clear := by
    change (S_l.Ω.removeAbs A.absId).findAbs? A_clear.absId = some A_clear
    rwa [State.findAbs?_removeAbs_ne S_l.Ω hne.symm]
  have hrem_eq : Ω'_l.removeAbs A_clear.absId = Ω'_min :=
    State.ext (fun _ => rfl) (by simp only [State.removeAbs, Ω'_l]; exact hmin.abs_eq.symm)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
  have hstep : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
      ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.erase (backVar A_clear.absId))) := by
    have h := StateRelEnv.clearAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hA_clear' hempty (huniq_clear.removeAbs A.absId)
    dsimp only [EnvState.stepTo] at h; rwa [hrem_eq] at h
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; simp [mt backVar_inj.mp hne, hA_ρ]⟩
  dsimp [S_r, EnvState.stepTo] at hback_eq hsym_eq
  have heq_mid : StateRelEnv ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.erase (backVar A_clear.absId)))
      (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]; simp only [HLLCEnv.lookup?_erase, symVar_ne_backVar, ↓reduceIte]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · rw [h₁, h₂]; simp [symVar_ne_backVar])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        have h : (ρ'_l.erase (backVar A_clear.absId)).lookup? (backVar B.absId) = ρ'_min.lookup? (backVar B.absId) := by
          simp only [HLLCEnv.lookup?_erase, (hback_eq B.absId).1, (hback_eq B.absId).2]
          by_cases h₁ : backVar B.absId = backVar A_clear.absId <;>
          by_cases h₂ : backVar B.absId = backVar A.absId <;> simp [h₁, h₂]
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans heq_mid).trans hrel_min.to_stateRelEnv⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.anonValue`. -/
theorem ReorgEnv.endAbstraction_comm_anonValue {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v : Val}
    {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (heval : EvalValDefault S_l.Ω S_l.ρ v hv?)
    (hA : (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.set (.unnamed u) v).removeAbs A.absId)
      A.absId (S_l.ρ.setOpt (anonVar u) hv?) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)
  have hS_r : S_r.WF := (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := huniqA
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly u
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_set] at hmin
  obtain ⟨Ω'_l, hmin_l, rfl⟩ := hmin.pullback_set hfreshAnon (Nat.le_refl u)
  have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]; exact hfreshAnon
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
  obtain ⟨hv?', heval'⟩ := EvalValDefault.exists_of_isAnonClearable Ω'_l ρ'_l hclear
  have hstep := StateRelEnv.anonValue (S_l := S_l.stepTo Ω'_l ρ'_l) hfresh'_l hclear heval'
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u A.absId).symm]; exact hA_ρ⟩
  dsimp [S_r, EnvState.stepTo] at hback_eq hsym_eq
  have heq_mid : StateRelEnv ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.set (.unnamed u) v) (ρ'_l.setOpt (anonVar u) hv?'))
      (S_r.stepTo (Ω'_l.set (.unnamed u) v) ρ'_min) :=
    StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · rw [h₁, h₂, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, (hback_eq B.absId).1] at hf₀
        rw [(hback_eq B.absId).2] at hf₁
        have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
            ((S_l.ρ.setOpt (anonVar u) hv?).erase (backVar A.absId)).lookup? (backVar B.absId) := by
          simp [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm]
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans heq_mid).trans hrel_min.to_stateRelEnv⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.absClearValue`. -/
theorem ReorgEnv.endAbstraction_comm_absClearValue {S_l : EnvState} {Ω'_r : State} {A_clear A : RegionAbs}
    {v : Val} {pre suf : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_clear : S_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : S_l.UniqueAbsAt A_clear.absId)
    (hA : (S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId)
      A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId)
      A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).stepTo Ω'_r ρ'_r) := by
  by_cases hEq_id : A.absId = A_clear.absId
  · have hA_eq : A = { A_clear with vals := pre ++ suf } := by
      change (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A at hA
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_clear] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId =
        S_l.Ω.removeAbs A_clear.absId := by
      rw [hEq_id]; exact State.removeAbs_updateAbsVals_self S_l.Ω A_clear.absId (pre ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    rw [hrem_eq, hEq_id] at happly
    have hrel_vals_l : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_clear.absId) A_clear.vals Ω'_r pairs shrPairs := by
      rw [hvals]; exact (ReleaseAbsValsHLLC.insert_plain_iff hplain).mpr hrel_vals
    exact ⟨S_l.stepTo Ω'_r ρ'_r, .endAbstraction (Or.inl rfl) hA_clear hrel_vals_l happly huniq_clear, .refl _⟩
  · let S_r := S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ
    have hS_r : S_r.WF := (StateRelEnv.absClearValue hA_clear hplain hvals huniq_clear).preserves_wf hS_l
    have hA_l : S_l.findAbs? A.absId = some A := by
      change S_l.Ω.findAbs? A.absId = some A
      change (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A at hA
      rwa [State.findAbs?_updateAbsVals_ne S_l.Ω hEq_id] at hA
    have huniqA_l : S_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals S_l.Ω A_clear.absId _ A.absId).mp huniqA
    let bound := (S_l.Ω.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    dsimp only [S_r, EnvState.stepTo] at hmin
    rw [State.removeAbs_updateAbsVals_ne S_l.Ω (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l pairs_min shrPairs_min :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_clear' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_clear.absId = some A_clear := by
      change (S_l.Ω.removeAbs A.absId).findAbs? A_clear.absId = some A_clear
      rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hEq_id)]
    have hupd_eq : Ω'_l.updateAbsVals A_clear.absId (pre ++ suf) = Ω'_min :=
      State.ext (fun _ => rfl) (by simp only [State.updateAbsVals, Ω'_l]; exact hmin.abs_eq.symm)
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
    have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
    have hstep : StateRelEnv (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) := by
      have h := StateRelEnv.absClearValue (S_l := S_l.stepTo Ω'_l ρ'_l) hA_clear' hplain hvals (huniq_clear.removeAbs A.absId)
      dsimp only [EnvState.stepTo] at h; rwa [hupd_eq] at h
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
    have heq_mid : StateRelEnv ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) (S_r.stepTo Ω'_min ρ'_min) :=
      StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => by
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · exact h₁.trans h₂.symm)
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          have h := (hback_eq B.absId).1.trans (hback_eq B.absId).2.symm
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
    exact ⟨_, hend_l, (hstep.trans heq_mid).trans hrel_min.to_stateRelEnv⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.absPerm` when `A.absId ≠ A_perm.absId`. -/
theorem ReorgEnv.endAbstraction_comm_absPerm_ne {S_l : EnvState} {Ω'_r : State} {A_perm A : RegionAbs}
    {vals' : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_perm : S_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : S_l.UniqueAbsAt A_perm.absId)
    (hne : A.absId ≠ A_perm.absId)
    (hA : (S_l.permAbsVals A_perm vals').findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.permAbsVals A_perm vals').Ω.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.permAbsVals A_perm vals').Ω.removeAbs A.absId)
      A.absId (S_l.permAbsVals A_perm vals').ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.permAbsVals A_perm vals').UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.permAbsVals A_perm vals').stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.permAbsVals A_perm vals'
  have hS_r : S_r.WF := (StateRelEnv.absPerm hA_perm hperm huniq_perm).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change (S_l.Ω.updateAbsVals A_perm.absId vals').findAbs? A.absId = some A at hA
    rwa [State.findAbs?_updateAbsVals_ne S_l.Ω hne] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId :=
    (State.uniqueAbsAt_updateAbsVals S_l.Ω A_perm.absId _ A.absId).mp huniqA
  let bound := (S_l.Ω.removeAbs A.absId).maxSym
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hmin
  rw [State.removeAbs_updateAbsVals_ne S_l.Ω (Ne.symm hne)] at hmin
  let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l pairs_min shrPairs_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
  have hA_perm' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_perm.absId = some A_perm := by
    change (S_l.Ω.removeAbs A.absId).findAbs? A_perm.absId = some A_perm
    rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hne)]
  have hupd_eq : Ω'_l.updateAbsVals A_perm.absId vals' = Ω'_min :=
    State.ext (fun _ => rfl) (by simp only [State.updateAbsVals, Ω'_l]; exact hmin.abs_eq.symm)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
  have hstep := StateRelEnv.absPerm (S_l := S_l.stepTo Ω'_l ρ'_l) hA_perm' hperm (huniq_perm.removeAbs A.absId)
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by
      dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
      simp [mt backVar_inj.mp hne, hA_ρ]⟩
  dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hback_eq hsym_eq
  have hperm_back_eq : ρ'_l.lookup? (backVar A_perm.absId) = S_l.ρ.lookup? (backVar A_perm.absId) :=
    (hback_eq A_perm.absId).1.trans (by simp [mt backVar_inj.mp hne.symm])
  have hno'_l : ρ'_l.NoTmpVars := hS'_l.no_tmp
  have heq_mid : StateRelEnv ((S_l.stepTo Ω'_l ρ'_l).permAbsVals A_perm vals') (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelEnv.of_wf_sym_abs (by dsimp [EnvState.permAbsVals, EnvState.stepTo]; exact hupd_eq)
      (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
        simp only [HLLCEnv.lookup?_set, symVar_ne_backVar, ↓reduceIte]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · rw [h₁, h₂]; dsimp [applyAbsPermHLLC]; simp only [HLLCEnv.lookup?_set, symVar_ne_backVar, ↓reduceIte])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hf₀ hf₁
        rw [applyAbsPermHLLC_lookup?_eq A_perm vals' hno'_l hS_l.no_tmp hperm_back_eq B.absId] at hf₀
        rw [(hback_eq B.absId).2] at hf₁
        by_cases hb : B.absId = A_perm.absId
        · simp only [hb, ↓reduceIte] at hf₀
          simp only [hb, HLLCEnv.lookup?_erase, mt backVar_inj.mp hne.symm, ↓reduceIte] at hf₁
          rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _
        · simp only [hb, ↓reduceIte, (hback_eq B.absId).1] at hf₀
          have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
              ((applyAbsPermHLLC A_perm vals' S_l.ρ).erase (backVar A.absId)).lookup? (backVar B.absId) := by
            dsimp [applyAbsPermHLLC]; simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hb]
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans heq_mid).trans hrel_min.to_stateRelEnv⟩

/-! ## Section 5: Constructive Commutation Lemmas for `endSharedLoan`, `endSharedReservedBorrow`, `activateReserved`, and `endMutBorrow` -/

theorem State.lookup_eq_of_env_eq_not_insideAbs {Ω₁ Ω₂ : State}
    (henv : Ω₁.env = Ω₂.env) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    Ω₁.lookup h = Ω₂.lookup h := by
  have h₁ := State.lookup_with_abs_of_not_insideAbs Ω₁ Ω₂.abs hnotAbs
  have h₂ : ({ Ω₁ with abs := Ω₂.abs } : State) = Ω₂ := by
    cases Ω₁; cases Ω₂; simp only [State.mk.injEq] at henv ⊢; exact ⟨henv, trivial⟩
  rw [h₂] at h₁
  exact h₁.symm

theorem State.update_of_env_eq_not_insideAbs {Ω₁ Ω₂ Ω₁' : State}
    (henv : Ω₁.env = Ω₂.env) {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω₁.update h w = some Ω₁') :
    Ω₂.update h w = some { Ω₁' with abs := Ω₂.abs } ∧ Ω₁'.abs = Ω₁.abs := by
  have h₁ := State.update_with_abs_of_not_insideAbs Ω₂.abs hnotAbs hupd
  have h_eq : ({ Ω₁ with abs := Ω₂.abs } : State) = Ω₂ := by
    cases Ω₁; cases Ω₂; simp only [State.mk.injEq] at henv ⊢; exact ⟨henv, trivial⟩
  rw [h_eq] at h₁
  have h₂ := State.update_with_abs_of_not_insideAbs Ω₁.abs hnotAbs hupd
  have h_eq₁ : ({ Ω₁ with abs := Ω₁.abs } : State) = Ω₁ := by cases Ω₁; rfl
  rw [h_eq₁, hupd] at h₂
  injection h₂ with hEq
  have habs : Ω₁'.abs = Ω₁.abs := by rw [hEq]
  exact ⟨h₁, habs⟩

theorem State.root_ne_unnamed_of_lookup_containsLoan {Ω : State} {u : Unnamed} {v_anon : Val}
    (hclear : v_anon.isAnonClearable = Bool.true)
    {h : Hole} {w : Val} (ℓ : Loan)
    (hlook : (Ω.set (.unnamed u) v_anon).lookup h = some w)
    (hcon : w.containsLoan ℓ = Bool.true) :
    h.root ≠ .id (.unnamed u) := by
  intro hroot
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [hroot, Hole.ofRoot] at h_eq
  have hlook_u : (Ω.set (.unnamed u) v_anon).lookup (.id (.unnamed u)) = some v_anon :=
    State.set_self Ω (.unnamed u) v_anon
  rw [h_eq, State.lookup_append hlook_u vh] at hlook
  have hcon_anon := Val.containsLoan_of_lookup hlook hcon
  rw [Val.containsLoan_false_of_isAnonClearable hclear ℓ] at hcon_anon
  contradiction

theorem EvalValDefault.of_isAnonClearable {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    {v : Val} {out : Option HLLC.Val}
    (hclear : v.isAnonClearable = Bool.true) (hev : EvalValDefault Ω₁ ρ₁ v out) :
    EvalValDefault Ω₂ ρ₂ v out := by
  induction v generalizing out with
  | lit l => cases hev; exact .lit l
  | bot τ => cases hev; exact .bot τ
  | left v τ ih => cases hev with | left _ hv => exact .left τ (ih hclear hv)
  | right v τ ih => cases hev with | right _ hv => exact .right τ (ih hclear hv)
  | pair a b iha ihb =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    cases hev with | pair ha hb => exact .pair (iha hclear.1 ha) (ihb hclear.2 hb)
  | sym _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases hclear

theorem ReorgEnv.exists_activateReserved_of_wf {m : SymMode} {S : EnvState} {Ω₁ Ω₂ Ω₃ Ω' : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hS : S.WF)
    (hloan : S.lookup h_loan = some (.loanShr ℓ v))
    (hbor : S.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : S.Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂)
    (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : S.Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy S.Ω v) τ) :
    ∃ ρ', RefreshHoleRootEnv Ω' h_borrow S.ρ ρ' ∧ ReorgEnv m S (S.stepTo Ω' ρ') := by
  have hWF' : Ω'.WF := ReorgHLLCM.preserves_wf hS.wf_Ω
    (.activateReserved (m := m) (k := .panic) hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty)
  obtain ⟨_, _, _, _, hu', _, hf₃, hf'⟩ := reorg_activateReserved_loanShr
    hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean hloan hbor hloanNotAbs hborNotAbs
    hvalid hnotInShr hupd₁ hupd₂
  obtain ⟨ρ', href⟩ := RefreshHoleRootEnv.exists_of_wf_find hS hWF' hu' h_borrow S.ρ fun ℓ' hbsr => by
    have hne : ℓ' ≠ ℓ := by
      rintro rfl
      exact (hWF'.noMixedLoans ℓ' (hWF'.borrowShrResHasLoan ℓ' hbsr)).1
        ((State.containsLoanMut_iff_anyValTree Ω' ℓ').mpr
          (State.AnyValTree.of_lookup (State.lookup_of_update hupd₂) (by simp [Val.treeSum, fLoanMut])))
    exact (hf' ℓ' hne).trans (hf₃ ℓ')
  exact ⟨ρ', href, .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty⟩

/-- When `h.insideAbs = Bool.true`, `ReorgEnv.endSharedLoan` on `S_r` is a `StateRelEnv.absEndSharedLoan`
    step `S_r ≤ S'_r`, so `S_l` needs no reorganization at all (`ReorgEnv.none`). -/
theorem ReorgEnv.endSharedLoan_of_insideAbs {S_l S_r : EnvState} {Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hrel : StateRelEnv S_l S_r)
    (hinAbs : h.insideAbs = Bool.true)
    (hlook : S_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ S_r.Ω.containsBorrowShrRes ℓ)
    (hupd : S_r.Ω.update h v = some Ω'_r)
    (hfres_abs : h.insideAbs = Bool.true → Ω'_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn S_r.Ω) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r S_r.ρ) :=
  ⟨S_l, .none,
    hrel.trans (.absEndSharedLoan hinAbs hlook hnoBor hupd (hfres_abs hinAbs) huniq)⟩

/-- `ReorgEnv.endSharedLoan` commutes across `StateRelEnv.anonValue` when `h.insideAbs = Bool.false`. -/
theorem ReorgEnv.endSharedLoan_comm_anonValue {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v_anon : Val}
    {hv?_anon : Option HLLC.Val} {h : Hole} {ℓ : Loan} {v : Val}
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (heval_anon : EvalValDefault S_l.Ω S_l.ρ v_anon hv?_anon)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : (S_l.Ω.set (.unnamed u) v_anon).lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ (S_l.Ω.set (.unnamed u) v_anon).containsBorrowShrRes ℓ)
    (hupd : (S_l.Ω.set (.unnamed u) v_anon).update h v = some Ω'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon) (S_l.ρ.setOpt (anonVar u) hv?_anon)).stepTo
        Ω'_r (S_l.ρ.setOpt (anonVar u) hv?_anon)) := by
  have hne : h.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hlook (by simp [Val.containsLoan])
  have hlook_l : S_l.lookup h = some (.loanShr ℓ v) := by
    change S_l.Ω.lookup h = _
    rwa [State.lookup_set_ne_root S_l.Ω v_anon hne] at hlook
  have hnoBor_l : ¬ S_l.Ω.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hlook', hcon'⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; change S_l.Ω (.unnamed u) = Option.none at hfreshAnon; rw [hfreshAnon] at hlook'; contradiction
      · exact hnoBor (Or.inl ⟨id', w, by rw [State.set_ne S_l.Ω _ hid, hlook'], hcon'⟩)
    · exact hnoBor (Or.inr hA)
  rw [State.update_set_ne_root S_l.Ω v_anon v hne] at hupd
  cases hupd_l : S_l.Ω.update h v with
  | none => simp [hupd_l] at hupd
  | some Ω'_l =>
    simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
    subst hupd
    have hfresh'_l : (S_l.stepTo Ω'_l S_l.ρ) (.unnamed u) = Option.none := by
      change Ω'_l (.unnamed u) = Option.none
      rw [State.update_apply_ne_root hupd_l hne]; exact hfreshAnon
    exact ⟨S_l.stepTo Ω'_l S_l.ρ,
      .endSharedLoan hlook_l hnoBor_l hupd_l
        (fun hc => by rw [hnotAbs] at hc; cases hc)
        (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
      StateRelEnv.anonValue hfresh'_l hclear (heval_anon.of_isAnonClearable hclear)⟩

theorem Hole.disjoint_of_lookup_borrowShrRes_not_insideBorrowedValue {Ω : State}
    {h h_loan₀ : Hole} {ℓ ℓ₀ : Loan} {v v₀ : Val}
    (hlook : Ω.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hloan₀ : Ω.lookup h_loan₀ = some (.loanShr ℓ₀ v₀)) :
    h.Disjoint h_loan₀ := by
  have hatom : v.IsAtomic := by
    rcases hv with ⟨τ_b, rfl | rfl⟩
    · exact Val.isAtomic_borrowShr ℓ
    · exact Val.isAtomic_borrowRes ℓ
  rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hloan₀ with ⟨vh, h_eq⟩ | hdisj
  · exfalso
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at h_eq
      subst h_eq
      rw [hlook] at hloan₀
      rcases hv with ⟨_, rfl | rfl⟩ <;> cases hloan₀
    · have hlook_prep := hlook
      rw [h_eq, State.lookup_append hloan₀, Val.lookup_prepend] at hlook_prep
      cases δ <;> try (simp [Val.lookup] at hlook_prep)
      rw [Hole.append_prepend] at h_eq
      have hbor := Hole.insideBorrowedValue_step_loanShr_append h_loan₀ vh'
      rw [← h_eq, hnotInBor] at hbor
      contradiction
  · exact hdisj

/-- `ReorgEnv.endSharedReservedBorrow` commutes across `StateRelEnv.freshSharedBorrow`. -/
theorem ReorgEnv.endSharedReservedBorrow_comm_freshSharedBorrow {S_l : EnvState} {Ω'_r : State}
    {h₀ h h_loan : Hole} {ℓ₀ ℓ : Loan} {τ₀ : Ty} {v₀ v v' : Val} {u : Unnamed} {hv?₀ : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan₀ : S_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (heval₀ : EvalHoleOrVal S_l.Ω S_l.ρ h₀ v₀ hv?₀)
    (hty₀ : EqUpToRegions v₀.ty τ₀)
    (hlook : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)).lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)).lookup h_loan = some (.loanShr ℓ v'))
    (hupd : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)).update h (.bot v.ty) = some Ω'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀))
        (S_l.ρ.setOpt (anonVar u) hv?₀)).stepTo Ω'_r (S_l.ρ.setOpt (anonVar u) hv?₀)) := by
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)) (S_l.ρ.setOpt (anonVar u) hv?₀)
  have hS_r : S_r.WF := (StateRelEnv.freshSharedBorrow hloan₀ hfreshAnon heval₀ hty₀).preserves_wf hS_l
  have hS'_r : (S_r.stepTo Ω'_r (S_l.ρ.setOpt (anonVar u) hv?₀)).WF :=
    ReorgEnv.preserves_wf (m := .llbcPlus) hS_r (.endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd)
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    have hlook_u : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)).lookup (.id (.unnamed u)) =
        some (.borrowShr ℓ₀ τ₀) := State.set_self S_l.Ω (.unnamed u) _
    rw [h_eq, State.lookup_append hlook_u vh] at hlook
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hlook
    simp only [Hole.append] at h_eq; subst h_eq
    simp only [State.update, State.set_set_self, Option.some.injEq] at hupd; subst hupd
    have hstep : StateRelEnv S_l (S_l.stepTo (S_l.Ω.set (.unnamed u) (.bot v.ty))
        (S_l.ρ.setOpt (anonVar u) (some (defaultHLLCVal v.ty)))) := .anonValue hfreshAnon rfl (.bot v.ty)
    exact ⟨S_l, .none, hstep.trans (StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS_l) hS'_r
      (fun σ _ => by simp [HLLCEnv.lookup?_setOpt_of_ne, (anonVar_ne_symVar u σ).symm])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        simp only [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _))⟩
  · have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
      intro hroot_loan
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      rw [hroot_loan, Hole.ofRoot] at h_eq
      have hlook_u : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)).lookup (.id (.unnamed u)) =
          some (.borrowShr ℓ₀ τ₀) := State.set_self S_l.Ω (.unnamed u) _
      rw [h_eq, State.lookup_append hlook_u vh] at hloan
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan
      cases hEq
    have hlook_l : S_l.lookup h = some v := by
      change S_l.Ω.lookup h = _; rwa [State.lookup_set_ne_root S_l.Ω (.borrowShr ℓ₀ τ₀) hroot] at hlook
    have hloan_l : S_l.lookup h_loan = some (.loanShr ℓ v') := by
      change S_l.Ω.lookup h_loan = _; rwa [State.lookup_set_ne_root S_l.Ω (.borrowShr ℓ₀ τ₀) hne_loan] at hloan
    rw [State.update_set_ne_root S_l.Ω (.borrowShr ℓ₀ τ₀) (.bot v.ty) hroot] at hupd
    cases hupd_l : S_l.Ω.update h (.bot v.ty) with
    | none => simp [hupd_l] at hupd
    | some Ω'_l =>
      simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd; subst hupd
      have hdisj := Hole.disjoint_of_lookup_borrowShrRes_not_insideBorrowedValue hlook_l hv hnotInBor hloan₀
      have hloan₀' : (S_l.stepTo Ω'_l S_l.ρ).lookup h₀ = some (.loanShr ℓ₀ v₀) := by
        change Ω'_l.lookup h₀ = _; rw [State.lookup_of_update_disjoint hdisj hupd_l]; exact hloan₀
      have hfresh'_l : (S_l.stepTo Ω'_l S_l.ρ) (.unnamed u) = Option.none := by
        change Ω'_l (.unnamed u) = _; rw [State.update_apply_ne_root hupd_l hroot]; exact hfreshAnon
      have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l S_l.ρ) :=
        .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l
      have hS'_l : (S_l.stepTo Ω'_l S_l.ρ).WF := ReorgEnv.preserves_wf hS_l hend_l
      obtain ⟨hv?'₀, heval'₀⟩ := EvalHoleOrVal.exists_of_wf hS'_l h₀ fun ℓ' hc =>
        containsBorrowShrRes_of_lookup hloan₀' (by simpa [Val.containsBorrowShrRes] using hc)
      have hstep : StateRelEnv (S_l.stepTo Ω'_l S_l.ρ)
          ((S_l.stepTo Ω'_l S_l.ρ).stepTo (Ω'_l.set (.unnamed u) (.borrowShr ℓ₀ τ₀))
            (S_l.ρ.setOpt (anonVar u) hv?'₀)) := .freshSharedBorrow hloan₀' hfresh'_l heval'₀ hty₀
      exact ⟨_, hend_l, hstep.trans (StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_r
        (fun σ _ => by simp [HLLCEnv.lookup?_setOpt_of_ne, (anonVar_ne_symVar u σ).symm])
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          simp only [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm] at hf₀ hf₁
          rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _))⟩

/-- `ReorgEnv.endSharedReservedBorrow` commutes across `StateRelEnv.anonValue`. -/
theorem ReorgEnv.endSharedReservedBorrow_comm_anonValue {S_l : EnvState} {Ω'_r : State}
    {u : Unnamed} {v_anon : Val} {hv?_anon : Option HLLC.Val} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (heval_anon : EvalValDefault S_l.Ω S_l.ρ v_anon hv?_anon)
    (hlook : (S_l.Ω.set (.unnamed u) v_anon).lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : (S_l.Ω.set (.unnamed u) v_anon).lookup h_loan = some (.loanShr ℓ v'))
    (hupd : (S_l.Ω.set (.unnamed u) v_anon).update h (.bot v.ty) = some Ω'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon)
        (S_l.ρ.setOpt (anonVar u) hv?_anon)).stepTo Ω'_r (S_l.ρ.setOpt (anonVar u) hv?_anon)) := by
  have hcon_v : v.containsLoan ℓ = Bool.true := by
    rcases hv with ⟨_, rfl | rfl⟩ <;> simp [Val.containsLoan]
  have hne_h : h.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hlook hcon_v
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hlook_l : S_l.lookup h = some v := by
    change S_l.Ω.lookup h = _; rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_h] at hlook
  have hloan_l : S_l.lookup h_loan = some (.loanShr ℓ v') := by
    change S_l.Ω.lookup h_loan = _; rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_loan] at hloan
  rw [State.update_set_ne_root S_l.Ω v_anon (.bot v.ty) hne_h] at hupd
  cases hupd_l : S_l.Ω.update h (.bot v.ty) with
  | none => simp [hupd_l] at hupd
  | some Ω'_l =>
    simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd; subst hupd
    have hfresh'_l : (S_l.stepTo Ω'_l S_l.ρ) (.unnamed u) = Option.none := by
      change Ω'_l (.unnamed u) = _; rw [State.update_apply_ne_root hupd_l hne_h]; exact hfreshAnon
    exact ⟨S_l.stepTo Ω'_l S_l.ρ,
      .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
      StateRelEnv.anonValue hfresh'_l hclear (heval_anon.of_isAnonClearable hclear)⟩

theorem State.with_abs_eq_self {Ω : State} {abs' : List RegionAbs} (h : abs' = Ω.abs) :
    ({ Ω with abs := abs' } : State) = Ω := by
  cases Ω; subst h; rfl

/-- When `h_loan.insideAbs = Bool.false`, `ReorgEnv.endSharedReservedBorrow` commutes across any
    `.abs`-only `StateRelEnv` step (`clearAbs`, `mergeAbs`, `absEndDupSharedBorrow`, `absClearValue`,
    `absDeconstructPair`, `absDeconstructSum`, `absPerm`). -/
theorem ReorgEnv.endSharedReservedBorrow_comm_abs_only {S_l S_r : EnvState} {Ω'_r : State}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hlook : S_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hloan : S_r.lookup h_loan = some (.loanShr ℓ v'))
    (hupd : S_r.Ω.update h (.bot v.ty) = some Ω'_r)
    (henv : S_r.Ω.env = S_l.Ω.env)
    (hstep : ∀ Ω'_r : State,
      StateRelEnv (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } S_l.ρ)
                  (S_r.stepTo { Ω'_r with abs := S_r.Ω.abs } S_r.ρ)) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r S_r.ρ) := by
  have hlook_l : S_l.lookup h = some v := by
    change S_l.Ω.lookup h = _; rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs]; exact hlook
  have hloan_l : S_l.lookup h_loan = some (.loanShr ℓ v') := by
    change S_l.Ω.lookup h_loan = _; rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs]; exact hloan
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } S_l.ρ,
    .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
    hrel_step⟩

/-- `ReorgEnv.activateReserved` commutes across `StateRelEnv.anonValue`. -/
theorem ReorgEnv.activateReserved_comm_anonValue {S_l : EnvState} {Ω₁_r Ω₂_r Ω₃_r Ω'_r : State}
    {u : Unnamed} {v_anon : Val} {hv?_anon : Option HLLC.Val} {ρ'_r : HLLCEnv}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hS_l : S_l.WF)
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (heval_anon : EvalValDefault S_l.Ω S_l.ρ v_anon hv?_anon)
    (hloan : (S_l.Ω.set (.unnamed u) v_anon).lookup h_loan = some (.loanShr ℓ v))
    (hbor : (S_l.Ω.set (.unnamed u) v_anon).lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : (S_l.Ω.set (.unnamed u) v_anon).update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : (S_l.Ω.set (.unnamed u) v_anon).update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (href_r : RefreshHoleRootEnv Ω'_r h_borrow (S_l.ρ.setOpt (anonVar u) hv?_anon) ρ'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy (S_l.Ω.set (.unnamed u) v_anon) v) τ) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon)
        (S_l.ρ.setOpt (anonVar u) hv?_anon)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon) (S_l.ρ.setOpt (anonVar u) hv?_anon)
  have hS_r : S_r.WF := (StateRelEnv.anonValue hfreshAnon hclear heval_anon).preserves_wf hS_l
  have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href_r hsize hty)
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hne_bor : h_borrow.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
  have hloan_l : S_l.lookup h_loan = some (.loanShr ℓ v) := by
    change S_l.Ω.lookup h_loan = _; rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_loan] at hloan
  have hbor_l : S_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    change S_l.Ω.lookup h_borrow = _; rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_bor] at hbor
  rw [State.update_set_ne_root S_l.Ω v_anon (.bot (.refMut 0 τ_b)) hne_bor] at hclear₁
  cases hclear₁_l : S_l.Ω.update h_borrow (.bot (.refMut 0 τ_b)) with
  | none => simp [hclear₁_l] at hclear₁
  | some Ω₁_l =>
    simp only [hclear₁_l, Option.map_some, Option.some.injEq] at hclear₁; subst hclear₁
    rw [State.update_set_ne_root Ω₁_l v_anon v hne_loan] at hclear₂
    cases hclear₂_l : Ω₁_l.update h_loan v with
    | none => simp [hclear₂_l] at hclear₂
    | some Ω₂_l =>
      simp only [hclear₂_l, Option.map_some, Option.some.injEq] at hclear₂; subst hclear₂
      have hfresh₂_l : Ω₂_l (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hclear₂_l hne_loan,
            State.update_apply_ne_root hclear₁_l hne_bor]; exact hfreshAnon
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
        rintro (⟨id', w, hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfresh₂_l] at hlook'; contradiction
          · exact hnoLoan (Or.inl ⟨id', w, by rw [State.set_ne Ω₂_l _ hid, hlook'], hcon'⟩)
        · exact hnoLoan (Or.inr hA)
      rw [State.update_set_ne_root S_l.Ω v_anon (.borrowMut ℓ v) hne_bor] at hupd₁
      cases hupd₁_l : S_l.Ω.update h_borrow (.borrowMut ℓ v) with
      | none => simp [hupd₁_l] at hupd₁
      | some Ω₃_l =>
        simp only [hupd₁_l, Option.map_some, Option.some.injEq] at hupd₁; subst hupd₁
        rw [State.update_set_ne_root Ω₃_l v_anon (.loanMut ℓ τ) hne_loan] at hupd₂
        cases hupd₂_l : Ω₃_l.update h_loan (.loanMut ℓ τ) with
        | none => simp [hupd₂_l] at hupd₂
        | some Ω'_l =>
          simp only [hupd₂_l, Option.map_some, Option.some.injEq] at hupd₂; subst hupd₂
          have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
            rw [State.update_apply_ne_root hupd₂_l hne_loan,
                State.update_apply_ne_root hupd₁_l hne_bor]; exact hfreshAnon
          obtain ⟨ρ'_l, href_l, hend_l⟩ := ReorgEnv.exists_activateReserved_of_wf (m := .llbcPlus) hS_l
            hloan_l hbor_l hloanNotAbs hborNotAbs hvalid hnotInShr
            hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize hty
          have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
          have hstep : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
              ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.set (.unnamed u) v_anon) (ρ'_l.setOpt (anonVar u) hv?_anon)) :=
            .anonValue hfresh'_l hclear (heval_anon.of_isAnonClearable hclear)
          exact ⟨_, hend_l, hstep.trans (StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_r
            (fun σ _ => by
              simp [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm,
                    href_l.lookup?_symVar, href_r.lookup?_symVar])
            (fun B _ f₀ f₁ hf₀ hf₁ => by
              simp only [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm,
                         href_l.lookup?_backVar, href_r.lookup?_backVar] at hf₀ hf₁
              rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _))⟩

theorem EvalVal.of_evalValWithPrev_isPlainVal {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev out : Option HLLC.Val} (hplain : v.isPlainVal = Bool.true)
    (hevp : EvalValWithPrev Ω ρ v prev out) : EvalVal Ω ρ v out := by
  induction v generalizing prev out with
  | lit l => cases hevp; exact .lit l
  | sym σ τ => cases hevp; exact .sym σ τ
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    cases hevp with | pair ha hb => exact .pair (iha hplain.1 ha) (ihb hplain.2 hb)
  | left a τ ih => cases hevp with | left _ ha => exact .left τ (ih hplain ha)
  | right a τ ih => cases hevp with | right _ ha => exact .right τ (ih hplain ha)
  | bot _ | ignored _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.isPlainVal] at hplain

theorem mkReorgEndMutClosureBody_substMany_eq (absId : AbsId) (A A' : RegionAbs) (ℓ : Loan) (τ : Ty)
    (hv : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv} (hno₁ : ρ₁.NoTmpVars) (hno₂ : ρ₂.NoTmpVars)
    (hback : ρ₁.lookup? (backVar absId) = ρ₂.lookup? (backVar absId)) :
    (mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv)).substMany ρ₁ =
    (mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv)).substMany ρ₂ := by
  let P : Var → Prop := fun y => y = backVar absId ∨ ∃ i, y = tmpVar i
  have htmp : ∀ i, P (tmpVar i) := fun i => .inr ⟨i, rfl⟩
  unfold mkReorgEndMutClosureBody
  refine HLLC.Expr.SubstOn.letTuple htmp _ (fun x hx => ?_)
    (fun ρa ρb h => by simp [HLLC.Expr.substMany_var, h _ (htmp 0)])
    (fun ρa ρb h => by
      simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inl rfl)]
      congr 1
      refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      refine HLLC.Expr.SubstOn.lookupLoanExpr p fun q e' hm => ?_
      rcases List.mem_cons.mp hm with hhead | htail
      · cases hhead; exact fun _ _ _ => by simp
      · obtain ⟨⟨_, x⟩, hqx, hEq⟩ := List.mem_map.mp htail
        cases Prod.mk.inj hEq with | intro _ hEq₂ =>
        subst hEq₂
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hqx).2
        exact fun ρc ρd h' => by simp [HLLC.Expr.substMany_var, h' _ (htmp _)]) ρ₁ ρ₂ ?_
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _
  · rintro y (rfl | ⟨i, rfl⟩)
    · exact hback
    · exact (hno₁ i).trans (hno₂ i).symm

/-- `ReorgEnv.endMutBorrow` commutes across `StateRelEnv.anonValue`. -/
theorem ReorgEnv.endMutBorrow_comm_anonValue {S_l : EnvState} {Ω₁_r Ω'_r : State}
    {u : Unnamed} {v_anon : Val} {hv?_anon : Option HLLC.Val} {ρ'_r : HLLCEnv}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hS_l : S_l.WF)
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (heval_anon : EvalValDefault S_l.Ω S_l.ρ v_anon hv?_anon)
    (hloan : (S_l.Ω.set (.unnamed u) v_anon).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (S_l.Ω.set (.unnamed u) v_anon).lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : (S_l.Ω.set (.unnamed u) v_anon).update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv (S_l.Ω.set (.unnamed u) v_anon) Ω'_r h_loan h_borrow ℓ τ v
      (S_l.ρ.setOpt (anonVar u) hv?_anon) ρ'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn (S_l.Ω.set (.unnamed u) v_anon))
    (hty : EqUpToRegions (stateValTy (S_l.Ω.set (.unnamed u) v_anon) v) τ) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon)
        (S_l.ρ.setOpt (anonVar u) hv?_anon)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon) (S_l.ρ.setOpt (anonVar u) hv?_anon)
  have hS_r : S_r.WF := (StateRelEnv.anonValue hfreshAnon hclear heval_anon).preserves_wf hS_l
  have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq hty)
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hne_bor : h_borrow.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
  have hloan_l : S_l.lookup h_loan = some (.loanMut ℓ τ) := by
    change S_l.Ω.lookup h_loan = _; rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_loan] at hloan
  have hbor_l : S_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    change S_l.Ω.lookup h_borrow = _; rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_bor] at hbor
  have huniq_l : h_loan.UniqueAbsIn S_l.Ω :=
    (Hole.uniqueAbsIn_set h_loan S_l.Ω (.unnamed u) v_anon).mp huniq
  rw [State.update_set_ne_root S_l.Ω v_anon (.bot (.refMut 0 v.ty)) hne_bor] at hupd₁
  cases hupd₁_l : S_l.Ω.update h_borrow (.bot (.refMut 0 v.ty)) with
  | none => simp [hupd₁_l] at hupd₁
  | some Ω₁_l =>
    simp only [hupd₁_l, Option.map_some, Option.some.injEq] at hupd₁; subst hupd₁
    rw [State.update_set_ne_root Ω₁_l v_anon v hne_loan] at hupd₂
    cases hupd₂_l : Ω₁_l.update h_loan v with
    | none => simp [hupd₂_l] at hupd₂
    | some Ω'_l =>
      simp only [hupd₂_l, Option.map_some, Option.some.injEq] at hupd₂; subst hupd₂
      have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₂_l hne_loan,
            State.update_apply_ne_root hupd₁_l hne_bor]; exact hfreshAnon
      obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
      have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) :=
        .endMutBorrow hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l happly_l hsize hplain_abs huniq_l hty
      have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
      have hstep : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
          ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.set (.unnamed u) v_anon) (ρ'_l.setOpt (anonVar u) hv?_anon)) :=
        .anonValue hfresh'_l hclear (heval_anon.of_isAnonClearable hclear)
      have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
        intro b
        cases happly_l with
        | envRoot hnot_l _ =>
          cases happly_r with
          | envRoot _ _ =>
            simp [applyHoleUpdateEnv_lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u b).symm]
          | absSome hr_r _ _ _ _ | absNone hr_r _ => exact False.elim (hnot_l _ _ hr_r)
        | absNone hr_l hn_l =>
          cases happly_r with
          | absNone _ _ => simp [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u b).symm]
          | absSome hr_r hA_r hA'_r _ _ =>
            rw [hr_l] at hr_r; cases hr_r
            rcases hn_l with h | h
            · rw [State.findAbs?_set, h] at hA_r; cases hA_r
            · rw [State.findAbs?_set, h] at hA'_r; cases hA'_r
          | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr_l)
        | @absSome absId idx A A' hv?_l _ hr_l hA_l hA'_l hev_l _ =>
          cases happly_r with
          | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr_l)
          | absNone hr_r hn_r =>
            rw [hr_l] at hr_r; cases hr_r
            rcases hn_r with h | h
            · rw [State.findAbs?_set, hA_l] at h; cases h
            · rw [State.findAbs?_set, hA'_l] at h; cases h
          | @absSome _ _ B B' hv?_r _ hr_r hA_r hA'_r hev_r _ =>
            rw [hr_l] at hr_r; cases hr_r
            rw [State.findAbs?_set, hA_l] at hA_r; cases hA_r
            rw [State.findAbs?_set, hA'_l] at hA'_r; cases hA'_r
            have hplain_v : v.isPlainVal = Bool.true :=
              (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr_l))).1
            obtain ⟨hv_v, rfl, hevp_l⟩ := hS_l.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hbor_l hev_l
            have hev_v_r := (EvalVal.of_evalValWithPrev_isPlainVal hplain_v hevp_l).of_isPlainVal
              (Ω₂ := S_l.Ω.set (.unnamed u) v_anon) (ρ₂ := S_l.ρ.setOpt (anonVar u) hv?_anon) hplain_v
              fun σ _ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?_anon
            cases EvalHoleOrVal.of_evalVal_some hev_v_r hev_r
            by_cases hb : b = absId
            · subst hb
              simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq, HLLC.Val.lam.injEq, true_and]
              exact mkReorgEndMutClosureBody_substMany_eq b A A' ℓ τ hv_v hS_l.no_tmp hS_r.no_tmp
                (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u b).symm hv?_anon).symm
            · simp [HLLCEnv.lookup?_set, mt backVar_inj.mp hb,
                    HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u b).symm]
      exact ⟨_, hend_l, hstep.trans (StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_r
        (fun σ _ => by
          simp [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm,
                happly_l.lookup?_symVar, happly_r.lookup?_symVar])
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [EnvState.stepTo] at hf₀ hf₁
          simp only [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm,
                     hback_eq B.absId] at hf₀
          rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _))⟩

/-- When `h_loan.insideAbs = Bool.false`, `ReorgEnv.endMutBorrow` commutes across any
    `.abs`-only `StateRelEnv` step (`clearAbs`, `absClearValue`,
    `absDeconstructPair`, `absDeconstructSum`, `absPerm`). -/
theorem ReorgEnv.endMutBorrow_comm_abs_only {S_l S_r : EnvState} {Ω₁_r Ω'_r : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hloan : S_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : S_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : S_r.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (hty : EqUpToRegions (stateValTy S_r.Ω v) τ)
    (henv : S_r.Ω.env = S_l.Ω.env)
    (hstep : ∀ ρ'_l : HLLCEnv,
      ApplyReorgEndMutEnv S_l.Ω { Ω'_r with abs := S_l.Ω.abs } h_loan h_borrow ℓ τ v S_l.ρ ρ'_l →
      (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l).WF →
      StateRelEnv (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l)
                  (S_r.stepTo { Ω'_r with abs := S_r.Ω.abs } ρ'_r)) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r ρ'_r) := by
  have hloan_l : S_l.lookup h_loan = some (.loanMut ℓ τ) := by
    change S_l.Ω.lookup h_loan = _; rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs]; exact hloan
  have hbor_l : S_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    change S_l.Ω.lookup h_borrow = _; rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs]; exact hbor
  obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
  obtain ⟨hupd₂_l, habs₂⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := S_l.Ω.abs }) rfl hloanNotAbs hupd₂
  obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l { Ω'_r with abs := S_l.Ω.abs } h_loan τ hbor_l
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l) :=
    .endMutBorrow hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l happly_l hsize hplain_abs
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs) hty
  have hrel_step := hstep ρ'_l happly_l (ReorgEnv.preserves_wf hS_l hend_l)
  rw [State.with_abs_eq_self (habs₂.trans habs₁).symm] at hrel_step
  exact ⟨_, hend_l, hrel_step⟩

end LeanDev.LLBCSharp
