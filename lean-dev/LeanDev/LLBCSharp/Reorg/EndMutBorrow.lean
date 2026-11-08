import LeanDev.LLBCSharp.Reorg.Pullback
import LeanDev.LLBCSharp.Reorg.EndShrResBorrow

namespace LeanDev.LLBCSharp

private def IsEndMutBorrowStep (h_loan : Hole) (ℓ : Loan) (τ : Ty) (v_ref : Val) (Ω Ω' : State) : Prop :=
  ∃ h_borrow v Ω₁,
    Ω.lookup h_loan = some (.loanMut ℓ τ) ∧
    Ω.lookup h_borrow = some (.borrowMut ℓ v) ∧
    h_borrow.insideBorrowedValue = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
    h_loan.UniqueAbsIn Ω ∧
    EqUpToRegions (stateValTy Ω v) τ ∧
    (h_loan.insideAbs = Bool.true → v = v_ref)

private theorem Val.containsLoan_iff_or {ℓ : Loan} {v : Val} :
    v.containsLoan ℓ = Bool.true ↔
      v.containsLoanMut ℓ = Bool.true ∨
      v.containsBorrowMut ℓ = Bool.true ∨
      v.containsLoanShr ℓ = Bool.true ∨
      v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ =>
    simp [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes]
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes]
  | borrowMut ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | hc)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · rcases ih.mp hc with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (h1 | (rfl | h2) | h3 | h4)
      · exact Or.inr (ih.mpr (Or.inl h1))
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr (Or.inr (Or.inl h2)))
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inr h4))))
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | hc)
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · rcases ih.mp hc with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl (Or.inr h3)))
        · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (h1 | h2 | (rfl | h3) | h4)
      · exact Or.inr (ih.mpr (Or.inl h1))
      · exact Or.inr (ih.mpr (Or.inr (Or.inl h2)))
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inr h4))))
  | left v _ ih | right v _ ih =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes]
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true]
    constructor
    · rintro (hc₀ | hc₁)
      · rcases ih₀.mp hc₀ with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · rcases ih₁.mp hc₁ with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · rintro ((h1 | h1) | (h2 | h2) | (h3 | h3) | (h4 | h4))
      · exact Or.inl (ih₀.mpr (Or.inl h1))
      · exact Or.inr (ih₁.mpr (Or.inl h1))
      · exact Or.inl (ih₀.mpr (Or.inr (Or.inl h2)))
      · exact Or.inr (ih₁.mpr (Or.inr (Or.inl h2)))
      · exact Or.inl (ih₀.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (ih₁.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inl (ih₀.mpr (Or.inr (Or.inr (Or.inr h4))))
      · exact Or.inr (ih₁.mpr (Or.inr (Or.inr (Or.inr h4))))

private theorem State.freshLoan_of_not_parts {Ω : State} {ℓ : Loan}
    (hlm : ¬ Ω.containsLoanMut ℓ) (hbm : ¬ Ω.containsBorrowMut ℓ)
    (hls : ¬ Ω.containsLoanShr ℓ) (hbs : ¬ Ω.containsBorrowShrRes ℓ) :
    Ω.FreshLoan ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · rcases Val.containsLoan_iff_or.mp hc with h | h | h | h
    · exact hlm (Or.inl ⟨id, v, hg, h⟩)
    · exact hbm (Or.inl ⟨id, v, hg, h⟩)
    · exact hls (Or.inl ⟨id, v, hg, h⟩)
    · exact hbs (Or.inl ⟨id, v, hg, h⟩)
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hc⟩ := hc
    rcases Val.containsLoan_iff_or.mp hc with h | h | h | h
    · exact hlm (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)
    · exact hbm (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)
    · exact hls (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)
    · exact hbs (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)

private theorem IsEndMutBorrowStep.exists_env {h_loan : Hole} {ℓ : Loan} {τ : Ty} {v_ref : Val}
    {S : EnvState} {Ω' : State} (hS : S.WF) (h : IsEndMutBorrowStep h_loan ℓ τ v_ref S.Ω Ω') :
    ∃ (h_borrow : Hole) (v : Val) (_ : State) (ρ' : HLLCEnv),
      S.lookup h_loan = some (.loanMut ℓ τ) ∧
      S.lookup h_borrow = some (.borrowMut ℓ v) ∧
      h_borrow.insideBorrowedValue = Bool.false ∧
      h_borrow.insideAbs = Bool.false ∧
      ApplyReorgEndMutEnv S.Ω Ω' h_loan h_borrow ℓ τ v S.ρ ρ' ∧
      (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
      (h_loan.insideAbs = Bool.true → v = v_ref) ∧
      IsZeroOrOneEndMutBorrowEnv S (S.stepTo Ω' ρ') := by
  obtain ⟨h_borrow, v, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂,
    hsize, hplain_abs, huniq, hty, hv_eq⟩ := h
  obtain ⟨ρ', happly⟩ := ApplyReorgEndMutEnv.exists_of_wf hS Ω' h_loan τ hbor
  exact ⟨h_borrow, v, Ω₁, ρ', hloan, hbor, hnotInBor, hnotInAbs, happly, hplain_abs, hv_eq,
    .inr ⟨Ω₁, Ω', h_loan, h_borrow, ℓ, τ, v, ρ',
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly, hsize, hplain_abs, huniq, hty, rfl⟩⟩

theorem ApplyReorgEndMutEnv.lookup?_backVar_of_ne {Ω Ω' : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val} {ρ ρ' : HLLCEnv}
    (h : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ') {b : AbsId}
    (hne : ∀ idx, h_loan.root ≠ .abs b idx) :
    ρ'.lookup? (backVar b) = ρ.lookup? (backVar b) := by
  cases h with
  | @absSome absId idx _ _ _ _ hr _ _ _ _ =>
    by_cases hb : b = absId
    · subst hb; exact False.elim (hne idx hr)
    · simp [HLLCEnv.lookup?_set, mt backVar_inj.mp hb]
  | absNone _ _ => rfl
  | envRoot _ _ => exact applyHoleUpdateEnv_lookup?_backVar ρ h_loan _ b

theorem ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq
    {S_l S_r : EnvState} {Ω'_l Ω'_r : State}
    {h_loan_l h_bor_l h_loan_r h_bor_r : Hole} {ℓ : Loan} {τ : Ty} {v_l v_r : Val}
    {ρ'_l ρ'_r : HLLCEnv} {absId : AbsId} {idx_l idx_r : Nat}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hbor_l : S_l.lookup h_bor_l = some (.borrowMut ℓ v_l))
    (hnotInAbs_l : h_bor_l.insideAbs = Bool.false)
    (happly_l : ApplyReorgEndMutEnv S_l.Ω Ω'_l h_loan_l h_bor_l ℓ τ v_l S_l.ρ ρ'_l)
    (happly_r : ApplyReorgEndMutEnv S_r.Ω Ω'_r h_loan_r h_bor_r ℓ τ v_r S_r.ρ ρ'_r)
    (hr_l : h_loan_l.root = .abs absId idx_l)
    (hr_r : h_loan_r.root = .abs absId idx_r)
    (hv_eq : v_l = v_r)
    (hplain : v_r.isPlainVal = Bool.true)
    (hsym : ∀ σ, v_r.containsSym σ = Bool.true → S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ))
    (hback : S_l.ρ.lookup? (backVar absId) = S_r.ρ.lookup? (backVar absId))
    (hA_iff : (S_l.Ω.findAbs? absId).isSome = (S_r.Ω.findAbs? absId).isSome)
    (hA'_iff : (Ω'_l.findAbs? absId).isSome = (Ω'_r.findAbs? absId).isSome)
    (hA_eq : ∀ A_l A_r, S_l.Ω.findAbs? absId = some A_l → S_r.Ω.findAbs? absId = some A_r →
      A_l.loansMutTyped = A_r.loansMutTyped)
    (hA'_eq : ∀ A'_l A'_r, Ω'_l.findAbs? absId = some A'_l → Ω'_r.findAbs? absId = some A'_r →
      A'_l.numLoansMut = A'_r.numLoansMut ∧ A'_l.loansMutTyped = A'_r.loansMutTyped) :
    ρ'_l.lookup? (backVar absId) = ρ'_r.lookup? (backVar absId) := by
  subst hv_eq
  cases happly_l with
  | envRoot hnot_l _ => exact False.elim (hnot_l _ _ hr_l)
  | absNone hr_l' hn_l =>
    rw [hr_l] at hr_l'; cases hr_l'
    cases happly_r with
    | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr_r)
    | absNone _ _ => exact hback
    | absSome hr_r' hA_r hA'_r _ _ =>
      rw [hr_r] at hr_r'; cases hr_r'
      rcases hn_l with h | h
      · simp [h, hA_r] at hA_iff
      · simp [h, hA'_r] at hA'_iff
  | absSome hr_l' hA_l hA'_l hev_l _ =>
    rw [hr_l] at hr_l'; cases hr_l'
    cases happly_r with
    | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr_r)
    | absNone hr_r' hn_r =>
      rw [hr_r] at hr_r'; cases hr_r'
      rcases hn_r with h | h
      · simp [hA_l, h] at hA_iff
      · simp [hA'_l, h] at hA'_iff
    | absSome hr_r' hA_r hA'_r hev_r _ =>
      rw [hr_r] at hr_r'; cases hr_r'
      have hA_lmt := hA_eq _ _ hA_l hA_r
      obtain ⟨hA'_m, hA'_lmt⟩ := hA'_eq _ _ hA'_l hA'_r
      obtain ⟨hv_v, rfl, hevp_l⟩ := hS_l.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs_l hbor_l hev_l
      have hev_vr := (EvalVal.of_evalValWithPrev_isPlainVal hplain hevp_l).of_isPlainVal (Ω₂ := S_r.Ω) hplain
        (fun σ hc => (hsym σ hc).symm)
      cases EvalHoleOrVal.of_evalVal_some hev_vr hev_r
      simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq, HLLC.Val.lam.injEq, true_and,
        mkReorgEndMutClosureBody_congr absId ℓ τ (.val hv_v) hA'_m hA'_lmt hA_lmt]
      exact mkReorgEndMutClosureBody_substMany_eq absId _ _ ℓ τ hv_v hS_l.no_tmp hS_r.no_tmp hback

theorem endMutBorrow_comm_anonValue {S_l : EnvState} {Ω₁_r Ω'_r : State}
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
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon)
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
        rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor]
        exact hfreshAnon
      obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
      have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
        .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v, ρ'_l, hloan_l, hbor_l, hnotInBor, hnotInAbs,
          hvalid, hupd₁_l, hupd₂_l, happly_l, hsize, hplain_abs, huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
      have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
      have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
          ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.set (.unnamed u) v_anon) (ρ'_l.setOpt (anonVar u) hv?_anon)) :=
        .anonValue hfresh'_l hclear (heval_anon.of_isAnonClearable hclear)
      have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
        intro b
        by_cases hb : ∃ idx, h_loan.root = .abs b idx
        · obtain ⟨idx, hr⟩ := hb
          exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs
            happly_l happly_r hr hr rfl
            (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr))).1
            (fun σ _ => (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?_anon).symm)
            (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u b).symm hv?_anon).symm
            (by simp [S_r, State.findAbs?_set]) (by simp [State.findAbs?_set])
            (fun _ _ h₁ h₂ => by dsimp [S_r] at h₂; rw [h₁] at h₂; cases h₂; rfl)
            (fun _ _ h₁ h₂ => by rw [State.findAbs?_set, h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
        · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
              happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
          exact (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u b).symm hv?_anon).symm
      exact ⟨_, hs_l, hstep.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_r
        (fun σ _ => by
          simp [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm,
                happly_l.lookup?_symVar, happly_r.lookup?_symVar])
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [EnvState.stepTo] at hf₀ hf₁
          simp only [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, hback_eq B.absId] at hf₀
          rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))⟩

theorem endMutBorrow_comm_abs_only {m : Nat} {S_l S_r : EnvState} {Ω₁_r Ω'_r : State}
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
      StateRelMEnv m (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l)
                     (S_r.stepTo { Ω'_r with abs := S_r.Ω.abs } ρ'_r)) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv m S'_l (S_r.stepTo Ω'_r ρ'_r) := by
  have hloan_l : S_l.lookup h_loan = some (.loanMut ℓ τ) := by
    change S_l.Ω.lookup h_loan = _; rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs]; exact hloan
  have hbor_l : S_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    change S_l.Ω.lookup h_borrow = _; rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs]; exact hbor
  obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
  obtain ⟨hupd₂_l, habs₂⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := S_l.Ω.abs }) rfl hloanNotAbs hupd₂
  obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l { Ω'_r with abs := S_l.Ω.abs } h_loan τ hbor_l
  have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l) :=
    .inr ⟨{ Ω₁_r with abs := S_l.Ω.abs }, { Ω'_r with abs := S_l.Ω.abs }, h_loan, h_borrow, ℓ, τ, v, ρ'_l,
      hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l, hsize, hplain_abs,
      Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
  have hrel_step := hstep ρ'_l happly_l (ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv)
  rw [State.with_abs_eq_self (habs₂.trans habs₁).symm] at hrel_step
  exact ⟨_, hs_l, hrel_step⟩

private theorem MoveValueRel.abs_eq {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) : Ω_r.abs = Ω_l.abs := by
  obtain ⟨_, hnotAbs, _, _, _, _, hupd, _, _, _, rfl⟩ := hm
  exact (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotAbs hupd).2

private theorem Hole.root_replaceIdRoot_eq_abs_iff {target : Ident} {rep h : Hole} {b : AbsId} {idx : Nat}
    (hnotAbs : rep.insideAbs = Bool.false) :
    (h.replaceIdRoot target rep).root = .abs b idx ↔ h.root = .abs b idx := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot, Hole.root]
    split
    · exact ⟨fun hr => (by rw [Hole.insideAbs_eq_true_of_root_abs hr] at hnotAbs; cases hnotAbs),
             fun hr => (by cases hr)⟩
    · rfl
  | abs _ _ => rfl
  | step _ _ ih => exact ih

theorem endMutBorrow_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hm : MoveValueRel h_mv u τ_mv S_l.Ω S_r.Ω)
    (hsym : ∀ σ, S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ))
    (hback : ∀ b, S_l.ρ.lookup? (backVar b) = S_r.ρ.lookup? (backVar b))
    (hstep : IsZeroOrOneEndMutBorrowEnv S_r S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize, hplain_abs, huniq, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, hm.toStateRelMEnv hS_l hS_r (fun σ _ => hsym σ)
      (fun A _ f₀ f₁ hf₀ hf₁ => by rw [hback A.absId, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)⟩
  · have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq hty)
    dsimp only [EnvState.lookup] at hloan hbor
    have hty_v : EqUpToRegions v_r.ty τ := eqUpToRegions_stateValTy_iff.mp hty
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan
          rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    have hbot_bor : ∀ vh, (Val.borrowMut ℓ v_r).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl; exact ⟨.borrowMut, vh', rfl, rfl⟩
    have hbot_loan : ∀ vh, (Val.loanMut ℓ τ).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl; obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl; cases hEq
    obtain ⟨Ω_tmp, htmp, _⟩ := State.update_lookup_self hloan v_r
    obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hbot_loan (by simpa [Val.sizeof] using hsize) (Or.inr rfl) hty_v
    obtain ⟨Ω₁_l, hbor_l, hupd₁_l, hm₁⟩ := hm.step_pullback hbor hupd₁ hbot_bor rfl (Or.inl rfl) (.refl _)
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₁.step_pullback hloan_1r hupd₂ hbot_loan hsize (Or.inr rfl) hty_v
    have hbor_notInBor_l : (h_borrow.replaceIdRoot (.unnamed u) h_mv).insideBorrowedValue = Bool.false := by
      rw [Hole.insideBorrowedValue_replaceIdRoot hm.1, hnotInBor]
    have hbor_notInAbs_l : (h_borrow.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.false := by
      rw [Hole.insideAbs_replaceIdRoot hm.2.1, hnotInAbs]
    have hplain_abs_l : (h_loan.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
      rw [Hole.insideAbs_replaceIdRoot hm.2.1]; exact hplain_abs
    obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l
      (h_loan.replaceIdRoot (.unnamed u) h_mv) τ hbor_l
    have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .inr ⟨Ω₁_l, Ω'_l, h_loan.replaceIdRoot (.unnamed u) h_mv, h_borrow.replaceIdRoot (.unnamed u) h_mv,
        ℓ, τ, v_r, ρ'_l, hloan_l, hbor_l, hbor_notInBor_l, hbor_notInAbs_l, hvalid,
        hupd₁_l, hupd₂_l, happly_l, hsize, hplain_abs_l, hm.uniqueAbsIn huniq,
        eqUpToRegions_stateValTy_iff.mpr hty_v, rfl⟩
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    have hback' : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
      intro b
      by_cases hb : ∃ idx, h_loan.root = .abs b idx
      · obtain ⟨idx, hr⟩ := hb
        have hr_l : (h_loan.replaceIdRoot (.unnamed u) h_mv).root = .abs b idx :=
          (Hole.root_replaceIdRoot_eq_abs_iff hm.2.1).mpr hr
        exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hbor_notInAbs_l
          happly_l happly_r hr_l hr rfl
          (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr))).1
          (fun σ _ => hsym σ) (hback b)
          (by simp [State.findAbs?, hm.abs_eq]) (by simp [State.findAbs?, hm'.abs_eq])
          (fun _ _ h₁ h₂ => by simp only [State.findAbs?, hm.abs_eq] at h₁ h₂; rw [h₁] at h₂; cases h₂; rfl)
          (fun _ _ h₁ h₂ => by simp only [State.findAbs?, hm'.abs_eq] at h₁ h₂; rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
      · rw [happly_l.lookup?_backVar_of_ne (fun idx hl => hb ⟨idx, (Hole.root_replaceIdRoot_eq_abs_iff hm.2.1).mp hl⟩),
            happly_r.lookup?_backVar_of_ne (fun idx hr => hb ⟨idx, hr⟩)]
        exact hback b
    exact ⟨_, hs_l, hm'.toStateRelMEnv hS'_l hS'_r
      (fun σ _ => by dsimp [EnvState.stepTo]; rw [happly_l.lookup?_symVar, happly_r.lookup?_symVar, hsym])
      (fun A _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback' A.absId, hf₁] at hf₀
        injection hf₀ with e; subst e; exact .refl _)⟩

private theorem State.exists_loanShr_after_update_ty_priv
    {Ω Ω' : State} {h_u h_l : Hole} {u_val w_val v_l : Val} {ℓ₀ : Loan}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hlook_u : Ω.lookup h_u = some u_val)
    (hupd_u : Ω.update h_u w_val = some Ω')
    (hno_ls : ∀ vh w, u_val.lookup vh ≠ some (.loanShr ℓ₀ w))
    (hty_w : EqUpToRegions w_val.ty u_val.ty) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) ∧ EqUpToRegions v'_l.ty v_l.ty := by
  by_cases hp : h_l.IsPrefixOf h_u
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_u
      rw [hlook_l] at hlook_u; injection hlook_u with heq
      exact False.elim (hno_ls .here v_l (by simp [Val.lookup, heq]))
    · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ vh') hupd_u
      have hl := hlook_u
      rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_l, hv'_upd, rfl⟩
      exact ⟨v'_l, State.lookup_of_update hupd_hl, Val.eqUpToRegions_ty_of_update hl hv'_upd hty_w⟩
  · have hdisj : h_u.Disjoint h_l := by
      refine ⟨?_, hp⟩
      intro hp_u
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_u
      rw [State.lookup_append hlook_u vh] at hlook_l
      exact hno_ls vh v_l hlook_l
    exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd_u, hlook_l], .refl _⟩

theorem endMutBorrow_exists_loanShr_after
    {Ω Ω₁ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v : Val} {ℓ₀ ℓ : Loan} {τ : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hbor : Ω.lookup h_bor = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₂ : Ω₁.update h_loan v = some Ω') :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) := by
  obtain ⟨v₁, hl₁⟩ := State.exists_loanShr_after_update hlook_l hbor hupd₁
    (fun vh w hl => by
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc)
  exact State.exists_loanShr_after_update hl₁ hloan₁ hupd₂
    (fun vh w hl => by
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl; cases heq)

private theorem endMutBorrow_exists_loanShr_after_ty
    {Ω Ω₁ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v : Val} {ℓ₀ ℓ : Loan} {τ : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hbor : Ω.lookup h_bor = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hty : EqUpToRegions v.ty τ) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) ∧ EqUpToRegions v'_l.ty v_l.ty := by
  obtain ⟨v₁, hl₁, hty₁⟩ := State.exists_loanShr_after_update_ty_priv hlook_l hbor hupd₁
    (fun vh w hl => by
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc)
    (.refl _)
  obtain ⟨v₂, hl₂, hty₂⟩ := State.exists_loanShr_after_update_ty_priv hl₁ hloan₁ hupd₂
    (fun vh w hl => by
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl; cases heq)
    hty
  exact ⟨v₂, hl₂, hty₂.trans hty₁⟩

theorem endMutBorrow_comm_clearAbs {S_l S'_r : EnvState} {A : RegionAbs}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndMutBorrowEnv (S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId))) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let S_r := S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId))
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .clearAbs hA hempty huniq⟩
  · have hS_r : S_r.WF := (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq_loan hty)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hbor hupd₁
    have hne_loan : h_loan.root.absId? ≠ some A.absId := Hole.root_absId?_ne_of_lookup_removeAbs hloan
    have hne_bor : h_borrow.root.absId? ≠ some A.absId := by
      intro hEq; rw [Hole.absId?_eq_none_of_not_insideAbs hnotInAbs] at hEq; cases hEq
    have hloan_l : S_l.Ω.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [← State.lookup_removeAbs_ne_root S_l.Ω hne_loan]; exact hloan
    have hbor_l : S_l.Ω.lookup h_borrow = some (.borrowMut ℓ v) := by
      rw [← State.lookup_removeAbs_ne_root S_l.Ω hne_bor]; exact hbor
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_l (Val.isAtomic_loanMut ℓ) hbor_l with ⟨vh, rfl⟩ | hdisj
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan_l; rw [hloan_l] at hbor_l; cases hbor_l
        · have hln := hloan_l; rw [State.lookup_append hbor_l, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v.ty))
    have hupd₁_rem := State.update_removeAbs_ne_root hne_bor hupd₁_l
    rw [hupd₁] at hupd₁_rem; injection hupd₁_rem with hΩ₁_eq
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v
    have hupd₂_rem := State.update_removeAbs_ne_root hne_loan hupd₂_l
    rw [← hΩ₁_eq, hupd₂] at hupd₂_rem; injection hupd₂_rem with hΩ'_eq
    have hA' : Ω'_l.findAbs? A.absId = some A := by
      rw [State.findAbs?_of_update_ne_root_absId hne_loan hupd₂_l,
          State.findAbs?_of_update_ne_root_absId hne_bor hupd₁_l]; exact hA
    have huniq' : Ω'_l.UniqueAbsAt A.absId := by
      unfold State.UniqueAbsAt
      rw [State.countP_absId_eq_of_update A.absId hupd₂_l, State.countP_absId_eq_of_update A.absId hupd₁_l]
      exact huniq
    have huniq_loan_l : h_loan.UniqueAbsIn S_l.Ω := by
      unfold Hole.UniqueAbsIn State.UniqueAbsAt; cases habs : h_loan.absId? with
      | none => trivial
      | some a =>
        have hne_a : a ≠ A.absId := fun e => hne_loan (by rw [← Hole.absId?_eq_root_absId?, habs, e])
        unfold Hole.UniqueAbsIn at huniq_loan; dsimp [S_r] at huniq_loan; rw [habs] at huniq_loan
        exact State.uniqueAbsAt_of_removeAbs_ne hne_a huniq_loan
    obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
    have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v, ρ'_l, hloan_l, hbor_l, hnotInBor, hnotInAbs,
        hvalid, hupd₁_l, hupd₂_l, happly_l, hsize, hplain_abs, huniq_loan_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    have hstep_cl : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
        ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.removeAbs A.absId) (ρ'_l.erase (backVar A.absId))) :=
      .clearAbs hA' hempty huniq'
    refine ⟨_, hs_l, hstep_cl.trans_zero_right (StateRelMEnv.of_wf_sym_abs hΩ'_eq.symm
      (hstep_cl.preserves_wf hS'_l) hS'_r
      (fun σ _ => by
        dsimp [EnvState.stepTo, S_r]
        simp [HLLCEnv.lookup?_erase, symVar_ne_backVar σ A.absId,
              happly_l.lookup?_symVar, happly_r.lookup?_symVar])
      (fun B hB f₀ f₁ hf₀ hf₁ => ?_))⟩
    have hb_ne : B.absId ≠ A.absId := by
      have hf := (List.mem_filter.mp hB).2; simpa [bne_iff_ne] using hf
    have hfa : ∀ Ω : State, (Ω.removeAbs A.absId).findAbs? B.absId = Ω.findAbs? B.absId := fun Ω => by
      simp only [State.findAbs?, State.removeAbs, List.find?_filter]
      congr 1; ext C
      by_cases hc : C.absId == B.absId
      · have hca : C.absId ≠ A.absId := fun h => hb_ne ((beq_iff_eq.mp hc).symm.trans h)
        simp [hc, hca]
      · simp [hc]
    have hback_b : ρ'_l.lookup? (backVar B.absId) = ρ'_r.lookup? (backVar B.absId) := by
      by_cases hb : ∃ idx, h_loan.root = .abs B.absId idx
      · obtain ⟨idx, hr⟩ := hb
        exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs
          happly_l happly_r hr hr rfl
          (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr))).1
          (fun σ _ => by dsimp [S_r]; simp [HLLCEnv.lookup?_erase, symVar_ne_backVar σ A.absId])
          (by dsimp [S_r]; simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hb_ne])
          (by dsimp [S_r]; rw [hfa]) (by rw [hΩ'_eq, hfa])
          (fun _ _ h₁ h₂ => by dsimp [S_r] at h₂; rw [hfa, h₁] at h₂; cases h₂; rfl)
          (fun _ _ h₁ h₂ => by rw [hΩ'_eq, hfa, h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
      · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
            happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
        dsimp [S_r]; simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hb_ne]
    dsimp [EnvState.stepTo] at hf₀ hf₁
    simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp hb_ne, ↓reduceIte] at hf₀
    rw [hback_b, hf₁] at hf₀
    injection hf₀ with e; subst e; exact .refl _

theorem endMutBorrow_comm_freshSharedBorrow
    {S_l S'_r : EnvState} {h₀ : Hole} {ℓ₀ : Loan} {τ_shr : Ty} {v₀ : Val} {u : Unnamed}
    {hv?_shr : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook₀ : S_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (heval₀ : EvalHoleOrVal S_l.Ω S_l.ρ h₀ v₀ hv?_shr)
    (hty_shr : EqUpToRegions v₀.ty τ_shr)
    (hstep : IsZeroOrOneEndMutBorrowEnv
      (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)) (S_l.ρ.setOpt (anonVar u) hv?_shr)) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)) (S_l.ρ.setOpt (anonVar u) hv?_shr)
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize, hplain_abs, huniq, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .freshSharedBorrow hlook₀ hfreshAnon heval₀ hty_shr⟩
  · have hS_r : S_r.WF := (StateRelEnv.freshSharedBorrow hlook₀ hfreshAnon heval₀ hty_shr).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq hty)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hbor hupd₁ happly_r
    have hlook_u : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)).lookup (.id (.unnamed u)) =
        some (.borrowShr ℓ₀ τ_shr) := State.set_self _ _ _
    have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
      rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hloan
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan; cases hEq
    have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
      rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hbor
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hbor; cases hEq
    have hloan_l : S_l.Ω.lookup h_loan = some (.loanMut ℓ τ) := by
      rwa [State.lookup_set_ne_root S_l.Ω _ hne_loan] at hloan
    have hbor_l : S_l.Ω.lookup h_borrow = some (.borrowMut ℓ v) := by
      rwa [State.lookup_set_ne_root S_l.Ω _ hne_bor] at hbor
    have huniq_l : h_loan.UniqueAbsIn S_l.Ω :=
      (Hole.uniqueAbsIn_set h_loan S_l.Ω (.unnamed u) (.borrowShr ℓ₀ τ_shr)).mp huniq
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_l (Val.isAtomic_loanMut ℓ) hbor_l with ⟨vh, rfl⟩ | hdisj
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan_l; rw [hloan_l] at hbor_l; cases hbor_l
        · have hln := hloan_l; rw [State.lookup_append hbor_l, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    rw [State.update_set_ne_root S_l.Ω _ (.bot (.refMut 0 v.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁
    obtain ⟨Ω₁_l, hupd₁_l, rfl⟩ := hupd₁
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    rw [State.update_set_ne_root Ω₁_l _ v hne_loan, Option.map_eq_some_iff] at hupd₂
    obtain ⟨Ω'_l, hupd₂_l, rfl⟩ := hupd₂
    have hfresh' : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor]
      exact hfreshAnon
    obtain ⟨v'₀, hlook'₀, hty_v0⟩ := endMutBorrow_exists_loanShr_after_ty
      hlook₀ hbor_l hvalid hupd₁_l hloan_1l hupd₂_l (eqUpToRegions_stateValTy_iff.mp hty)
    obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
    have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v, ρ'_l, hloan_l, hbor_l, hnotInBor, hnotInAbs,
        hvalid, hupd₁_l, hupd₂_l, happly_l, hsize, hplain_abs, huniq_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    obtain ⟨hv?'_shr, heval'₀⟩ := EvalHoleOrVal.exists_of_wf hS'_l (v := v'₀) h₀ fun ℓ' hc =>
      containsBorrowShrRes_of_lookup hlook'₀ (by simpa [Val.containsBorrowShrRes] using hc)
    have hstep_fsb : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
        ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr))
          (ρ'_l.setOpt (anonVar u) hv?'_shr)) :=
      .freshSharedBorrow hlook'₀ hfresh' heval'₀ (hty_v0.trans hty_shr)
    have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
      intro b
      by_cases hb : ∃ idx, h_loan.root = .abs b idx
      · obtain ⟨idx, hr⟩ := hb
        exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs
          happly_l happly_r hr hr rfl
          (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr))).1
          (fun σ _ => (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?_shr).symm)
          (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u b).symm hv?_shr).symm
          (by simp [S_r, State.findAbs?_set]) (by simp [State.findAbs?_set])
          (fun _ _ h₁ h₂ => by dsimp [S_r] at h₂; rw [h₁] at h₂; cases h₂; rfl)
          (fun _ _ h₁ h₂ => by rw [State.findAbs?_set, h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
      · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
            happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
        exact (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u b).symm hv?_shr).symm
    exact ⟨_, hs_l, hstep_fsb.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
      (hstep_fsb.preserves_wf hS'_l) hS'_r
      (fun σ _ => by
        dsimp [EnvState.stepTo, S_r]
        simp [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm,
              happly_l.lookup?_symVar, happly_r.lookup?_symVar])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁
        simp only [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, hback_eq B.absId] at hf₀
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))⟩

theorem Val.countLoanShr_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => cases hv
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    have hcan : u.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
    exact ih hcan
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    simp only [Val.countLoanShr, ih₀ hv.1, ih₁ hv.2, Nat.add_zero]

private theorem Val.activeLoansMut_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).activeLoansMut =
      v.activeLoansMut.map (fun ℓ => if ℓ = ℓ_old then ℓ_new else ℓ) := by
  induction v <;> simp [Val.substLoan, Val.activeLoansMut, *]

private theorem Val.activeLoansMutTyped_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).activeLoansMutTyped =
      v.activeLoansMutTyped.map (fun (ℓ, t) => (if ℓ = ℓ_old then ℓ_new else ℓ, t)) := by
  induction v <;> simp [Val.substLoan, Val.activeLoansMutTyped, *]

private theorem Val.containsLoan_of_mem_activeLoansMutTyped {v : Val} {p : Loan × HLLC.Ty}
    (hp : p ∈ v.activeLoansMutTyped) : v.containsLoan p.1 = Bool.true := by
  apply Val.containsLoan_iff_or.mpr; left
  induction v with
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => cases hp
  | loanMut ℓ τ => simp only [Val.activeLoansMutTyped, List.mem_singleton] at hp; subst hp; simp [Val.containsLoanMut]
  | left _ _ ih | right _ _ ih => exact ih hp
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoanMut, ih hp]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeLoansMutTyped, List.mem_append] at hp
    rcases hp with h | h <;> simp [Val.containsLoanMut, ih₀, ih₁, h]

private theorem lookupLoanExpr_map_substLoan {ℓ_new ℓ_old : Loan}
    {table : List ((Loan × HLLC.Ty) × HLLC.Expr)} {p : Loan × HLLC.Ty}
    (hp : p.1 ≠ ℓ_new) (ht : ∀ qe ∈ table, qe.1.1 ≠ ℓ_new) :
    lookupLoanExpr (table.map (fun ((ℓ, t), e) => ((if ℓ = ℓ_old then ℓ_new else ℓ, t), e)))
      (if p.1 = ℓ_old then ℓ_new else p.1, p.2) = lookupLoanExpr table p := by
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨ℓ, t⟩, e⟩; rcases p with ⟨ℓ_p, t_p⟩
    have hhd : ℓ ≠ ℓ_new := ht _ (List.mem_cons_self ..)
    have hbij : ((if ℓ = ℓ_old then ℓ_new else ℓ, t) == (if ℓ_p = ℓ_old then ℓ_new else ℓ_p, t_p)) =
        ((ℓ, t) == (ℓ_p, t_p)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Prod.mk.injEq, and_congr_left_iff]; intro _
      have hp' : ℓ_p ≠ ℓ_new := hp
      by_cases h1 : ℓ = ℓ_old <;> by_cases h2 : ℓ_p = ℓ_old <;> constructor <;> intro he <;>
        (try simp_all) <;> omega
    unfold lookupLoanExpr
    simp only [List.map_cons, List.findSome?_cons, hbij]
    cases ((ℓ, t) == (ℓ_p, t_p))
    · exact ih (fun qe hqe => ht qe (List.mem_cons_of_mem _ hqe))
    · rfl

private theorem mkReorgEndMutClosureBody_substLoan (b : AbsId) (A A' : RegionAbs)
    (ℓ_new ℓ_old ℓ_l : Loan) (τ_l : Ty) (e_v : HLLC.Expr)
    (hne_l : ℓ_l ≠ ℓ_new)
    (hA_no : ∀ p ∈ A.loansMutTyped, p.1 ≠ ℓ_new)
    (hA'_no : ∀ p ∈ A'.loansMutTyped, p.1 ≠ ℓ_new) :
    mkReorgEndMutClosureBody b (A.substLoan ℓ_new ℓ_old) (A'.substLoan ℓ_new ℓ_old)
      (if ℓ_l = ℓ_old then ℓ_new else ℓ_l) τ_l e_v =
    mkReorgEndMutClosureBody b A A' ℓ_l τ_l e_v := by
  have hm' : (A'.substLoan ℓ_new ℓ_old).numLoansMut = A'.numLoansMut := by
    rcases A' with ⟨_, _, vs'⟩
    simp [RegionAbs.substLoan, RegionAbs.numLoansMut, RegionAbs.loansMut,
      List.flatMap_map, Val.activeLoansMut_substLoan, List.length_flatMap]
  have hlmt : ∀ B : RegionAbs, (B.substLoan ℓ_new ℓ_old).loansMutTyped =
      B.loansMutTyped.map (fun (ℓ, t) => (if ℓ = ℓ_old then ℓ_new else ℓ, t)) := by
    rintro ⟨_, _, vs⟩
    simp [RegionAbs.substLoan, RegionAbs.loansMutTyped, List.flatMap_map,
      Val.activeLoansMutTyped_substLoan, List.map_flatMap]
  unfold mkReorgEndMutClosureBody
  simp only [hm', hlmt, List.zip_map_left, List.map_map]
  congr 3
  apply List.map_congr_left
  intro p hp
  have htbl : (((if ℓ_l = ℓ_old then ℓ_new else ℓ_l, eraseTySharp τ_l), e_v) ::
      List.map ((fun (q, x) => (q, HLLC.Expr.var x)) ∘ Prod.map (fun (ℓ, t) => (if ℓ = ℓ_old then ℓ_new else ℓ, t)) id)
        (A'.loansMutTyped.zip ((List.range A'.numLoansMut).map fun j => tmpVar (1 + j)))) =
      (((ℓ_l, eraseTySharp τ_l), e_v) ::
        (A'.loansMutTyped.zip ((List.range A'.numLoansMut).map fun j => tmpVar (1 + j))).map
          (fun (q, x) => (q, HLLC.Expr.var x))).map
        (fun ((ℓ, t), e) => ((if ℓ = ℓ_old then ℓ_new else ℓ, t), e)) := by
    simp only [List.map_cons, List.map_map]; congr 1
  rw [htbl]
  exact lookupLoanExpr_map_substLoan (hA_no p hp) fun qe hqe => by
    rcases List.mem_cons.mp hqe with rfl | htl
    · exact hne_l
    · obtain ⟨⟨q, _⟩, hqx, rfl⟩ := List.mem_map.mp htl
      exact hA'_no q (List.of_mem_zip hqx).1

theorem endMutBorrow_comm_substLoan
    {S_l S'_r : EnvState} {ℓ_new ℓ_old : Loan}
    (hS_l : S_l.WF)
    (hfresh_new : S_l.FreshLoan ℓ_new)
    (hvalid_old : S_l.Ω.ValidSubstLoan ℓ_old)
    (hstep : IsZeroOrOneEndMutBorrowEnv (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let S_r := S_l.stepTo (Ω_l.substLoan ℓ_new ℓ_old) S_l.ρ
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .substLoan hfresh_new hvalid_old⟩
  · have hS_r : S_r.WF := (StateRelEnv.substLoan hfresh_new hvalid_old).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq_loan hty)
    change (Ω_l.substLoan ℓ_new ℓ_old).lookup h_loan = _ at hloan
    change (Ω_l.substLoan ℓ_new ℓ_old).lookup h_borrow = _ at hbor
    rw [State.lookup_substLoan, Option.map_eq_some_iff] at hloan hbor
    obtain ⟨u_loan, hloan_l_raw, hu_loan_eq⟩ := hloan
    obtain ⟨u_bor, hbor_l_raw, hu_bor_eq⟩ := hbor
    cases u_loan <;> simp [Val.substLoan] at hu_loan_eq
    rename_i ℓ_l τ_l
    rcases hu_loan_eq with ⟨hℓ_l, rfl⟩
    cases u_bor <;> simp [Val.substLoan] at hu_bor_eq
    rename_i ℓ_b v_b
    rcases hu_bor_eq with ⟨hℓ_b, rfl⟩
    have hne_l_new : ℓ_l ≠ ℓ_new := fun he => by
      subst he
      have hc := hfresh_new.containsLoan_false_of_lookup hloan_l_raw
      simp [Val.containsLoan] at hc
    have hne_b_new : ℓ_b ≠ ℓ_new := fun he => by
      subst he
      have hc := hfresh_new.containsLoan_false_of_lookup hbor_l_raw
      simp [Val.containsLoan] at hc
    have hℓ_b_eq_l : ℓ_b = ℓ_l := by
      by_cases hl : ℓ_l = ℓ_old <;> by_cases hb : ℓ_b = ℓ_old
      · rw [hl, hb]
      · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hℓ_b
        exact False.elim (hne_b_new (hℓ_b.trans hℓ_l.symm))
      · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hℓ_b
        exact False.elim (hne_l_new (hℓ_l.trans hℓ_b.symm))
      · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hℓ_b
        exact hℓ_b.trans hℓ_l.symm
    cases hℓ_b_eq_l
    have hvalid_l : v_b.canEndMutBor = Bool.true := by
      rwa [Val.canEndMutBor_substLoan] at hvalid
    have hsize_l : v_b.sizeof = τ_l.sizeof := by
      rwa [Val.sizeof_substLoan] at hsize
    have hplain_l : h_loan.insideAbs = Bool.true → v_b.hasPlainTy τ_l = Bool.true := by
      intro hin
      have hp := hplain_abs hin
      rwa [Val.hasPlainTy_substLoan] at hp
    have huniq_l : h_loan.UniqueAbsIn Ω_l :=
      (Hole.uniqueAbsIn_substLoan ℓ_new ℓ_old).mp huniq_loan
    have hty_l : EqUpToRegions (stateValTy Ω_l v_b) τ_l := by
      have ht := eqUpToRegions_stateValTy_iff.mp hty
      rw [Val.ty_substLoan] at ht
      exact eqUpToRegions_stateValTy_iff.mpr ht
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_l_raw (Val.isAtomic_loanMut ℓ_l) hbor_l_raw with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan_l_raw; rw [hloan_l_raw] at hbor_l_raw; cases hbor_l_raw
        · have hln := hloan_l_raw
          rw [State.lookup_append hbor_l_raw, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v_b.lookup vh' = some (.loanMut ℓ_l τ_l) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid_l hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    rw [Val.ty_substLoan] at hupd₁
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_raw (.bot (.refMut 0 v_b.ty))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ_l τ_l) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l_raw]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_b
    dsimp only [EnvState.stepTo] at hupd₁
    have h1 := State.update_substLoan S_l.Ω h_borrow (.bot (.refMut 0 v_b.ty)) ℓ_new ℓ_old
    change S_l.Ω.update _ _ = _ at hupd₁_l
    simp only [Val.substLoan] at h1
    rw [hupd₁, hupd₁_l] at h1; simp only [Option.map_some, Option.some.injEq] at h1
    subst h1
    have h2 := State.update_substLoan Ω₁_l h_loan v_b ℓ_new ℓ_old
    rw [hupd₂, hupd₂_l] at h2; simp only [Option.map_some, Option.some.injEq] at h2
    subst h2
    obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ_l hbor_l_raw
    have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ_l, τ_l, v_b, ρ'_l,
        hloan_l_raw, hbor_l_raw, hnotInBor, hnotInAbs, hvalid_l,
        hupd₁_l, hupd₂_l, happly_l, hsize_l, hplain_l, huniq_l, hty_l, rfl⟩
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    have hv_b_no_new : v_b.containsLoan ℓ_new = Bool.false := by
      have hc := hfresh_new.containsLoan_false_of_lookup hbor_l_raw
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    have hfresh_new₁ : Ω₁_l.FreshLoan ℓ_new :=
      State.FreshLoan.of_update hfresh_new hupd₁_l rfl
    have hfresh_new' : Ω'_l.FreshLoan ℓ_new :=
      State.FreshLoan.of_update hfresh_new₁ hupd₂_l hv_b_no_new
    have hpost : Ω'_l.ValidSubstLoan ℓ_old ∨ Ω'_l.FreshLoan ℓ_old := by
      by_cases hEqOld : ℓ_l = ℓ_old
      · subst hEqOld
        have hlm_l : Ω_l.containsLoanMut ℓ_l := by
          apply Classical.byContradiction; intro hno
          exact IsZeroOf.not_of_lookup_pos (valStepAdditive_countLoanMut ℓ_l).toHoleAdditive
            hloan_l_raw huniq_l (by simp [Val.countLoanMut]) (isZeroOf_countLoanMut_iff.mpr hno)
        rcases hvalid_old with ⟨_, hamo, hn_ls, hn_bs⟩ | ⟨_, hn_lm, _⟩
        · have huniq_bor : h_borrow.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
          have huniq_loan₁ : h_loan.UniqueAbsIn Ω₁_l := huniq_l.of_update hupd₁_l
          have hadd_bm := valStepAdditive_countBorrowMut ℓ_l
          obtain ⟨hu_cnt, hz₁_bm⟩ := AtMostOneOf.zero_of_update_pos hadd_bm
            (atMostOneBorrowMut_iff.mp hamo) hbor_l_raw hupd₁_l huniq_bor (by simp [Val.countBorrowMut]) rfl
          have hv_bm : v_b.countBorrowMut ℓ_l = 0 := by
            simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hu_cnt; omega
          have hz'_bm : IsZeroOf (Val.countBorrowMut ℓ_l) Ω'_l :=
            (IsZeroOf.iff_of_update_eq hadd_bm.toHoleAdditive hloan_1l hupd₂_l huniq_loan₁
              (by simp [Val.countBorrowMut, hv_bm])).mpr hz₁_bm
          have hn_bm' : ¬ Ω'_l.containsBorrowMut ℓ_l := isZeroOf_countBorrowMut_iff.mp hz'_bm
          have hadd_ls := valHoleAdditive_countLoanShr ℓ_l
          have hv_ls : v_b.countLoanShr ℓ_l = 0 := Val.countLoanShr_of_canEndMutBor hvalid_l ℓ_l
          have hz₁_ls : IsZeroOf (Val.countLoanShr ℓ_l) Ω₁_l :=
            (IsZeroOf.iff_of_update_eq hadd_ls hbor_l_raw hupd₁_l huniq_bor
              (by simp [Val.countLoanShr, hv_ls])).mpr (isZeroOf_countLoanShr_iff.mpr hn_ls)
          have hz'_ls : IsZeroOf (Val.countLoanShr ℓ_l) Ω'_l :=
            (IsZeroOf.iff_of_update_eq hadd_ls hloan_1l hupd₂_l huniq_loan₁
              (by simp [Val.countLoanShr, hv_ls])).mpr hz₁_ls
          have hn_ls' : ¬ Ω'_l.containsLoanShr ℓ_l := isZeroOf_countLoanShr_iff.mp hz'_ls
          have hadd_bs := valHoleAdditive_countBorrowShrRes ℓ_l
          have hv_bs_bool : v_b.containsBorrowShrRes ℓ_l = Bool.false :=
            Val.containsBorrowShrRes_false_of_lookup_not
              (by simp [State.lookup, hbor_l_raw] : Ω_l.lookup (h_borrow.step .borrowMut) = some v_b) hn_bs
          have hv_bs : v_b.countBorrowShrRes ℓ_l = 0 := by
            cases hc : v_b.countBorrowShrRes ℓ_l with
            | zero => rfl
            | succ n =>
              have := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by rw [hc]; omega)
              rw [hv_bs_bool] at this; cases this
          have hz₁_bs : IsZeroOf (Val.countBorrowShrRes ℓ_l) Ω₁_l :=
            (IsZeroOf.iff_of_update_eq hadd_bs hbor_l_raw hupd₁_l huniq_bor
              (by simp [Val.countBorrowShrRes, hv_bs])).mpr (isZeroOf_countBorrowShrRes_iff.mpr hn_bs)
          have hz'_bs : IsZeroOf (Val.countBorrowShrRes ℓ_l) Ω'_l :=
            (IsZeroOf.iff_of_update_eq hadd_bs hloan_1l hupd₂_l huniq_loan₁
              (by simp [Val.countBorrowShrRes, hv_bs])).mpr hz₁_bs
          have hn_bs' : ¬ Ω'_l.containsBorrowShrRes ℓ_l := isZeroOf_countBorrowShrRes_iff.mp hz'_bs
          by_cases hlm' : Ω'_l.containsLoanMut ℓ_l
          · exact Or.inl (Or.inl ⟨hlm', atMostOneBorrowMut_iff.mpr (AtMostOneOf.of_zero hz'_bm), hn_ls', hn_bs'⟩)
          · exact Or.inr (State.freshLoan_of_not_parts hlm' hn_bm' hn_ls' hn_bs')
        · exact False.elim (hn_lm hlm_l)
      · have hneq_sym : (ℓ_old == ℓ_l) = Bool.false := beq_false_of_ne (Ne.symm hEqOld)
        have huniq_bor : h_borrow.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
        obtain ⟨Ω_mid, hupd_loan, _⟩ := State.update_lookup_self hloan_l_raw v_b
        obtain ⟨Ω₁₂, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_loan_bor.symm hupd₁_l hupd_loan
        rw [hupd₂_l] at hc₁; cases hc₁
        exact Or.inl (hvalid_old.of_relocate_disjoint hdisj_loan_bor hbor_l_raw hloan_l_raw hupd_loan hc₂
          huniq_bor huniq_l rfl (by simp [Val.containsLoan, Ne.symm hEqOld])
          (by simp [Val.countLoanMut]) (by simp [Val.countBorrowMut, hneq_sym])
          (by simp [Val.countLoanShr]) (by simp [Val.countBorrowShrRes]))
    have hstep_sub : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
        ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.substLoan ℓ_new ℓ_old) ρ'_l) := by
      rcases hpost with hvalid' | hf_old
      · exact .substLoan hfresh_new' hvalid'
      · rw [State.substLoan_eq_self_of_freshLoan hf_old]; exact .refl _
    have hno_abs : ∀ {Ω₀ : State} {B : RegionAbs} {a : AbsId},
        Ω₀.FreshLoan ℓ_new → Ω₀.findAbs? a = some B → ∀ p ∈ B.loansMutTyped, p.1 ≠ ℓ_new :=
      fun {_ B _} hf hfb p hp e => by
        obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
        exact hf (Or.inr ⟨B, (State.mem_abs_of_findAbs? hfb).1,
          List.any_eq_true.mpr ⟨w, hw, e ▸ Val.containsLoan_of_mem_activeLoansMutTyped hpw⟩⟩)
    have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
      intro b
      by_cases hb : ∃ idx, h_loan.root = .abs b idx
      · obtain ⟨idx, hr⟩ := hb; subst hℓ_l
        cases happly_l with
        | envRoot hnot_l _ => exact False.elim (hnot_l _ _ hr)
        | absNone hr_l' hn_l =>
          rw [hr] at hr_l'; cases hr_l'
          cases happly_r with
          | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr)
          | absNone _ _ => rfl
          | absSome hr_r' hA_r hA'_r _ _ =>
            rw [hr] at hr_r'; cases hr_r'
            rcases hn_l with h | h
            · dsimp [S_r] at hA_r; rw [State.findAbs?_substLoan, h] at hA_r; cases hA_r
            · rw [State.findAbs?_substLoan, h] at hA'_r; cases hA'_r
        | absSome hr_l' hA_l hA'_l hev_l _ =>
          rw [hr] at hr_l'; cases hr_l'
          cases happly_r with
          | envRoot hnot_r _ => exact False.elim (hnot_r _ _ hr)
          | absNone hr_r' hn_r =>
            rw [hr] at hr_r'; cases hr_r'
            rcases hn_r with h | h
            · dsimp [S_r] at h; rw [State.findAbs?_substLoan, hA_l] at h; cases h
            · rw [State.findAbs?_substLoan, hA'_l] at h; cases h
          | absSome hr_r' hA_r hA'_r hev_r _ =>
            rw [hr] at hr_r'; cases hr_r'
            dsimp [S_r] at hA_r
            rw [State.findAbs?_substLoan, hA_l, Option.map_some, Option.some.injEq] at hA_r; subst hA_r
            rw [State.findAbs?_substLoan, hA'_l, Option.map_some, Option.some.injEq] at hA'_r; subst hA'_r
            have hplain_vb : v_b.isPlainVal = Bool.true :=
              (Val.hasPlainTy_iff.mp (hplain_l (Hole.insideAbs_eq_true_of_root_abs hr))).1
            have hv_nl : v_b.containsLoan ℓ_old = Bool.false := by
              have haux : ∀ w : Val, w.isPlainVal = Bool.true → w.containsLoan ℓ_old = Bool.false :=
                fun w hw => by induction w <;> simp_all [Val.isPlainVal, Val.containsLoan]
              exact haux v_b hplain_vb
            have hev_r' := Val.substLoan_eq_self_of_containsLoan_false hv_nl ▸ hev_r
            obtain ⟨hv_v, rfl, hevp_l⟩ := hS_l.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hbor_l_raw hev_l
            have hev_vr := (EvalVal.of_evalValWithPrev_isPlainVal hplain_vb hevp_l).of_isPlainVal
              (Ω₂ := (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old)).Ω) hplain_vb fun _ _ => rfl
            cases EvalHoleOrVal.of_evalVal_some hev_vr hev_r'
            dsimp only [EnvState.stepTo]
            simp only [HLLCEnv.lookup?_set, ↓reduceIte,
              mkReorgEndMutClosureBody_substLoan b _ _ ℓ_new ℓ_old ℓ_l τ_l (.val hv_v)
                hne_l_new (hno_abs hfresh_new hA_l) (hno_abs hfresh_new' hA'_l)]
      · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
            happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
        rfl
    exact ⟨_, hs_l, hstep_sub.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
      (hstep_sub.preserves_wf hS'_l) hS'_r
      (fun σ _ => by dsimp [EnvState.stepTo, S_r]; rw [happly_l.lookup?_symVar, happly_r.lookup?_symVar]; rfl)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback_eq B.absId, hf₁] at hf₀
        injection hf₀ with e; subst e; exact .refl _))⟩

private theorem FreshMutLoanRel.abs_eq {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) : Ω_r.abs = Ω_l.abs := by
  obtain ⟨_, hnotAbs, _, _, _, _, hupd, _, _, _, rfl⟩ := hm
  exact (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotAbs hupd).2

private theorem Hole.root_unwrapIdBorrowMut_eq_abs_iff {target : Ident} {rep h : Hole} {b : AbsId} {idx : Nat}
    (hnotAbs : rep.insideAbs = Bool.false) :
    (h.unwrapIdBorrowMut target rep).root = .abs b idx ↔ h.root = .abs b idx := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.unwrapIdBorrowMut, Hole.root]
    split
    · rename_i hc
      exact ⟨fun hr => (by rw [Hole.insideAbs_eq_true_of_root_abs hr] at hnotAbs; cases hnotAbs),
             fun hr => (by rw [hc.1] at hr; cases hr)⟩
    · exact ih

theorem endMutBorrow_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u S_l.Ω S_r.Ω)
    (hsym : ∀ σ, S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ))
    (hback : ∀ b, S_l.ρ.lookup? (backVar b) = S_r.ρ.lookup? (backVar b))
    (hstep : IsZeroOrOneEndMutBorrowEnv S_r S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let Ω_r := S_r.Ω
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize, hplain_abs, huniq, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, hm.toStateRelMEnv hS_l hS_r (fun σ _ => hsym σ)
      (fun A _ f₀ f₁ hf₀ hf₁ => by rw [hback A.absId, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)⟩
  · have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq hty)
    dsimp only [EnvState.lookup, Ω_r] at hloan hbor
    have hty_v : EqUpToRegions v_r.ty τ := eqUpToRegions_stateValTy_iff.mp hty
    have hnotShr := hm.1
    have hnotAbs := hm.2.1
    have hfreshL := hm.2.2.1
    obtain ⟨v_m, Ω₁, hlook_m, hupd_m, hfreshU, hsize_m, hty_m, hΩ_r_eq⟩ := hm.2.2.2
    have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
        some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
    change S_r.Ω.lookup _ = _ at hbor hloan
    change S_r.Ω.update _ _ = _ at hupd₁
    by_cases heq_u : h_borrow = .id (.unnamed u)
    · subst heq_u
      rw [hΩ_r_eq, hlook_u] at hbor
      injection hbor with hbor_eq; injection hbor_eq with hℓ_eq hv_eq; subst hℓ_eq hv_eq
      have hroot_loan : h_loan.root ≠ .id (.unnamed u) := by
        intro hr; obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
        rw [hr, Hole.ofRoot] at h_eq
        have hl := hloan; rw [hΩ_r_eq, h_eq, State.lookup_append hlook_u] at hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Val.lookup] at hl
        · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
          have hc := hfreshL.containsLoan_false_of_lookup (h := h_m.append vh')
            (by rw [State.lookup_append hlook_m vh']; exact hl)
          simp [Val.containsLoan] at hc
      have hloan_1 : Ω₁.lookup h_loan = some (.loanMut ℓ_m τ) := by
        have hl := hloan; rw [hΩ_r_eq] at hl
        rwa [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ_m v_m) hroot_loan] at hl
      have hloan_eq_m : h_loan = h_m := by
        rcases Hole.trichotomy_of_lookup_isAtomic (State.lookup_of_update hupd_m) (Val.isAtomic_loanMut ℓ_m) hloan_1 with
          ⟨vh, heq⟩ | hd
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at heq; exact heq.symm
          · have hm_look := State.lookup_of_update hupd_m
            rw [heq, State.lookup_append hloan_1, Val.lookup_prepend] at hm_look
            cases δ <;> simp [Val.lookup] at hm_look
        · have hl : Ω_l.lookup h_loan = some (.loanMut ℓ_m τ) := by
            rwa [State.lookup_of_update_disjoint hd hupd_m] at hloan_1
          have hc := hfreshL.containsLoan_false_of_lookup hl; simp [Val.containsLoan] at hc
      have hupd₁' : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).update (.id (.unnamed u)) (.bot (.refMut 0 v_m.ty)) =
          some (Ω₁.set (.unnamed u) (.bot (.refMut 0 v_m.ty))) := by simp [State.update, State.set_set_self]
      rw [hΩ_r_eq, hupd₁'] at hupd₁; injection hupd₁ with h1; subst h1
      rw [hloan_eq_m] at hroot_loan hupd₂ happly_r
      rw [State.update_set_ne_root Ω₁ (.bot (.refMut 0 v_m.ty)) v_m hroot_loan] at hupd₂
      have hupd_m_self : Ω₁.update h_m v_m = some Ω_l := by
        rw [State.update_idem hupd_m]
        exact State.update_self_of_lookup_uniqueAbsIn (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hlook_m
      rw [hupd_m_self] at hupd₂; injection hupd₂ with h2; subst h2
      have hfreshU_l : S_l (.unnamed u) = Option.none := by
        change Ω_l (.unnamed u) = _; rw [← State.update_apply_ne_root hupd_m hroot_loan]; exact hfreshU
      have hstep_an : StateRelMEnv 0 S_l
          (S_l.stepTo (Ω_l.set (.unnamed u) (.bot (.refMut 0 v_m.ty)))
            (S_l.ρ.setOpt (anonVar u) (some (defaultHLLCVal (.refMut 0 v_m.ty))))) :=
        .anonValue hfreshU_l rfl (.bot (.refMut 0 v_m.ty))
      exact ⟨S_l, .inl rfl, hstep_an.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
        (hstep_an.preserves_wf hS_l) hS'_r
        (fun σ _ => by
          dsimp [EnvState.stepTo]
          simp [(anonVar_ne_symVar u σ).symm, happly_r.lookup?_symVar, hsym])
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [EnvState.stepTo] at hf₀ hf₁
          simp only [HLLCEnv.lookup?_set,
            (anonVar_ne_backVar u B.absId).symm, ↓reduceIte, hback B.absId] at hf₀
          rw [happly_r.lookup?_backVar_of_ne (fun idx hr => by
            rw [Hole.insideAbs_eq_true_of_root_abs hr] at hnotAbs; cases hnotAbs)] at hf₁
          rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))⟩
    · have hne_loan_u : h_loan ≠ .id (.unnamed u) := by
        rintro rfl; rw [hΩ_r_eq] at hloan; simp [State.lookup] at hloan
      have hne_bor_u : h_borrow ≠ .id (.unnamed u) := heq_u
      have hlm_bor : ∀ vh, (Val.borrowMut ℓ v_r).lookup vh = some (.loanMut ℓ_m τ_m) →
          vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
        intro vh hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · cases hl
        · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
          have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc
      have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
        rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hdisj
        · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
          · have hln := hloan; rw [State.lookup_append hbor, Val.lookup_prepend] at hln
            cases δ <;> try (simp [Val.lookup] at hln)
            have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
            simp [Val.canEndMutBor] at hc
        · exact hdisj
      have hroot_bor : h_borrow.root ≠ .id (.unnamed u) := by
        intro hr; obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_borrow
        rw [hr, Hole.ofRoot] at h_eq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact hne_bor_u h_eq
        · have hl := hbor; rw [hΩ_r_eq, h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [h_eq, Hole.append_prepend, Hole.insideBorrowedValue_step_borrowMut_append] at hnotInBor
          cases hnotInBor
      obtain ⟨Ω₁_l, hbor_l, hupd₁_l, hm₁⟩ := hm.step_pullback hbor hupd₁ hne_bor_u hlm_bor rfl rfl (.refl _)
      have hc := hm.2.2.1.containsLoan_false_of_lookup hbor_l
      have hne_m : ℓ ≠ ℓ_m := by
        intro heq; rw [heq] at hc
        have hcl : (Val.borrowMut ℓ_m v_r).containsLoan ℓ_m = Bool.true := by simp [Val.containsLoan]
        rw [hc] at hcl; cases hcl
      have hvr_no_m : v_r.containsLoan ℓ_m = Bool.false := by
        have hcl : (Val.borrowMut ℓ v_r).containsLoan ℓ_m = ((ℓ_m == ℓ) || v_r.containsLoan ℓ_m) := rfl
        rw [hc] at hcl; cases h : v_r.containsLoan ℓ_m
        · rfl
        · rw [h, Bool.or_true] at hcl; cases hcl
      have hlm_loan : ∀ vh, (Val.loanMut ℓ τ).lookup vh = some (.loanMut ℓ_m τ_m) →
          vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
        intro vh hl; obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl
        cases hEq; exact False.elim (hne_m rfl)
      have hloan_l := hm.lookup_pullback hloan hne_loan_u hlm_loan
      have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
      obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₁.step_pullback hloan_1r hupd₂ hne_loan_u hlm_loan hsize hvr_no_m hty_v
      have hbor_notInBor_l : (h_borrow.unwrapIdBorrowMut (.unnamed u) h_m).insideBorrowedValue = Bool.false := by
        rw [Hole.unwrapIdBorrowMut_eq_self hroot_bor, hnotInBor]
      have hbor_notInAbs_l : (h_borrow.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.false := by
        rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1, hnotInAbs]
      have hplain_abs_l : (h_loan.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
        rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1]; exact hplain_abs
      obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l
        (h_loan.unwrapIdBorrowMut (.unnamed u) h_m) τ hbor_l
      have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
        .inr ⟨Ω₁_l, Ω'_l, h_loan.unwrapIdBorrowMut (.unnamed u) h_m, h_borrow.unwrapIdBorrowMut (.unnamed u) h_m,
          ℓ, τ, v_r, ρ'_l, hloan_l, hbor_l, hbor_notInBor_l, hbor_notInAbs_l, hvalid,
          hupd₁_l, hupd₂_l, happly_l, hsize, hplain_abs_l, hm.uniqueAbsIn huniq,
          eqUpToRegions_stateValTy_iff.mpr hty_v, rfl⟩
      have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
      have hback' : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
        intro b
        by_cases hb : ∃ idx, h_loan.root = .abs b idx
        · obtain ⟨idx, hr⟩ := hb
          have hr_l : (h_loan.unwrapIdBorrowMut (.unnamed u) h_m).root = .abs b idx :=
            (Hole.root_unwrapIdBorrowMut_eq_abs_iff hm.2.1).mpr hr
          exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hbor_notInAbs_l
            happly_l happly_r hr_l hr rfl
            (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr))).1
            (fun σ _ => hsym σ) (hback b)
            (by simp [State.findAbs?, hm.abs_eq]) (by simp [State.findAbs?, hm'.abs_eq])
            (fun _ _ h₁ h₂ => by simp only [State.findAbs?, hm.abs_eq] at h₁ h₂; rw [h₁] at h₂; cases h₂; rfl)
            (fun _ _ h₁ h₂ => by simp only [State.findAbs?, hm'.abs_eq] at h₁ h₂; rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
        · rw [happly_l.lookup?_backVar_of_ne (fun idx hl => hb ⟨idx, (Hole.root_unwrapIdBorrowMut_eq_abs_iff hm.2.1).mp hl⟩),
              happly_r.lookup?_backVar_of_ne (fun idx hr => hb ⟨idx, hr⟩)]
          exact hback b
      exact ⟨_, hs_l, hm'.toStateRelMEnv hS'_l hS'_r
        (fun σ _ => by dsimp [EnvState.stepTo]; rw [happly_l.lookup?_symVar, happly_r.lookup?_symVar, hsym])
        (fun A _ f₀ f₁ hf₀ hf₁ => by
          dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback' A.absId, hf₁] at hf₀
          injection hf₀ with e; subst e; exact .refl _)⟩

theorem endMutBorrow_comm_freshSharedLoan
    {S_l S'_r : EnvState} {Ω_r : State} {h_s : Hole} {v_s : Val} {ℓ_s : Loan}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_s = some v_s)
    (hfreshLoan : S_l.FreshLoan ℓ_s)
    (hupd : S_l.Ω.update h_s (.loanShr ℓ_s v_s) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v_s ≠ .loanShr ℓ₀ w)
    (huniq : h_s.UniqueAbsIn S_l.Ω)
    (hnotStepShr : ∀ h', h_s ≠ .step h' .loanShr)
    (hcan : v_s.canTakeImmBor = Bool.true)
    (hstep : IsZeroOrOneEndMutBorrowEnv (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let S_r := S_l.stepTo Ω_r S_l.ρ
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan⟩
  · have hS_r : S_r.WF := (StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hbor hupd₁ happly_r
    have hlook_s_r : Ω_r.lookup h_s = some (.loanShr ℓ_s v_s) := State.lookup_of_update hupd
    have hdisj_bor : h_s.Disjoint h_borrow := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_s_r] at hbor; cases hbor
        · have hl := hbor
          rw [heq, State.lookup_append hlook_s_r, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hins := Hole.insideBorrowedValue_step_loanShr_append h_s vh'
          rw [← Hole.append_prepend, ← heq, hnotInBor] at hins
          cases hins
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_s_r] at hbor; cases hbor
        · have hl := hlook_s_r
          rw [heq, State.lookup_append hbor, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hv_look : v_r.lookup vh' = some (.loanShr ℓ_s v_s) := by simpa [Val.lookup] using hl
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan
          rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    have hlook_1s_r : Ω₁_r.lookup h_s = some (.loanShr ℓ_s v_s) := State.lookup_of_update hc₂
    have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_1r hatom hlook_1s_r with ⟨vh, heq_loan⟩ | hdisj_loan_s
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at heq_loan; subst heq_loan
        rw [hlook_1s_r] at hloan_1r; cases hloan_1r
      · rw [heq_loan, State.lookup_append hlook_1s_r, Val.lookup_prepend] at hloan_1r
        cases δ <;> simp [Val.lookup] at hloan_1r
        have hc := Val.canTakeImmBor_of_lookup hcan hloan_1r
        simp [Val.canTakeImmBor] at hc
    · have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_s.symm hc₂, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan_s.symm hc₂ hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with heq₂; subst heq₂
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
      have hplain_abs_l : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := hplain_abs
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan
      have hlook_s_1l : Ω₁_l.lookup h_s = some v_s := by
        rw [State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l]; exact hlook
      have hlook'_s : Ω'_l.lookup h_s = some v_s := by
        rw [State.lookup_of_update_disjoint hdisj_loan_s hupd₂_l, hlook_s_1l]
      have hlook_step_bor : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by
        simp [State.lookup, hbor_l]
      have hvr_noLoan : v_r.containsLoan ℓ_s = Bool.false :=
        hfreshLoan.containsLoan_false_of_lookup hlook_step_bor
      have hfreshLoan_1 : Ω₁_l.FreshLoan ℓ_s := State.FreshLoan.of_update hfreshLoan hupd₁_l (by simp [Val.containsLoan])
      have hfreshLoan' : Ω'_l.FreshLoan ℓ_s := State.FreshLoan.of_update hfreshLoan_1 hupd₂_l hvr_noLoan
      have huniq'_s : h_s.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
      obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
      have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
        .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_r, ρ'_l,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
          hsize_r, hplain_abs_l, huniq_loan_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
      have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
      have hstep_fsl : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
          ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_r ρ'_l) :=
        .freshSharedLoan hlook'_s hfreshLoan' hd₂ hnotLoanShr huniq'_s hnotStepShr hcan
      have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
        intro b
        by_cases hb : ∃ idx, h_loan.root = .abs b idx
        · obtain ⟨idx, hr⟩ := hb
          exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs
            happly_l happly_r hr hr rfl
            (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr))).1
            (fun _ _ => rfl) rfl
            (State.findAbs?_loansMut_of_update hlook hupd rfl rfl b).1.symm
            (State.findAbs?_loansMut_of_update hlook'_s hd₂ rfl rfl b).1.symm
            (fun _ _ h₁ h₂ => ((State.findAbs?_loansMut_of_update hlook hupd rfl rfl b).2 _ _ h₁ h₂).2.symm)
            (fun _ _ h₁ h₂ => ⟨((State.findAbs?_loansMut_of_update hlook'_s hd₂ rfl rfl b).2 _ _ h₁ h₂).1.symm,
              ((State.findAbs?_loansMut_of_update hlook'_s hd₂ rfl rfl b).2 _ _ h₁ h₂).2.symm⟩)
        · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
              happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
      exact ⟨_, hs_l, hstep_fsl.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
        (hstep_fsl.preserves_wf hS'_l) hS'_r
        (fun σ _ => by dsimp [EnvState.stepTo, S_r]; rw [happly_l.lookup?_symVar, happly_r.lookup?_symVar])
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback_eq B.absId, hf₁] at hf₀
          injection hf₀ with e; subst e; exact .refl _))⟩

theorem endMutBorrow_comm_reborrowMutBorrow
    {S_l S'_r : EnvState} {Ω₁ : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ_m : Ty} {u : Unnamed}
    {hv?_m : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval_m : EvalHoleOrVal S_l.Ω S_l.ρ h_m v_m hv?_m)
    (hsize : v_m.sizeof = τ_m.sizeof)
    (huniq : h_m.UniqueAbsIn S_l.Ω)
    (hty_m : EqUpToRegions (stateValTy S_l.Ω v_m) τ_m)
    (hstep : IsZeroOrOneEndMutBorrowEnv
      (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))) (S_l.ρ.setOpt (anonVar u) hv?_m)) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)
  let S_r := S_l.stepTo (Ω₁.set (.unnamed u) w_u) (S_l.ρ.setOpt (anonVar u) hv?_m)
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval_m hsize huniq hty_m⟩
  · have hS_r : S_r.WF :=
      (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval_m hsize huniq hty_m).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
    dsimp only [EnvState.lookup, EnvState.stepTo, Ω_l, w_u] at hlook hloan hbor hupd₁ happly_r
    have hlook_wu : (Ω₁.set (.unnamed u) w_u).lookup (.id (.unnamed u)) = some w_u :=
      State.set_self Ω₁ (.unnamed u) w_u
    have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
      rw [hr, Hole.ofRoot] at heq
      have hl := hbor; rw [heq, State.lookup_append hlook_wu] at hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup, w_u] at hl; obtain ⟨rfl, rfl⟩ := hl; cases hvalid
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup, w_u] at hl
        have hins := Hole.insideBorrowedValue_step_borrowMut_append (.id (.unnamed u)) vh'
        rw [← Hole.append_prepend, ← heq, hnotInBor] at hins; cases hins
    have hbor_1 : Ω₁.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rwa [State.lookup_set_ne_root Ω₁ w_u hne_bor] at hbor
    rw [State.update_set_ne_root Ω₁ w_u (.bot (.refMut 0 v_r.ty)) hne_bor] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_1, hupd₁_1, rfl⟩
    by_cases hroot_loan : h_loan.root = .id (.unnamed u)
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      rw [hroot_loan, Hole.ofRoot] at h_eq
      have hl := hloan; rw [h_eq, State.lookup_append hlook_wu] at hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl; dsimp [w_u] at hl
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', vh'', rfl⟩
        · simp [Val.lookup] at hl; obtain ⟨rfl, rfl⟩ := hl
          change h_loan = (Hole.id (.unnamed u)).step .borrowMut at h_eq
          have ⟨heq_m, heq_v⟩ := borrowMut_eq_of_lookup_update_freshLoan hlook hfreshLoan hupd hbor_1 hnotInBor
          subst heq_m heq_v
          have hupd_m_bot : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_1 :=
            (State.update_idem hupd (.bot (.refMut 0 v_r.ty))).symm.trans hupd₁_1
          have hfresh_1 : Ω₁_1 (.unnamed u) = none := by
            rw [State.update_apply_ne_root hupd₁_1 hne_bor]; exact hfreshAnon
          have hupd_loan_step : (Ω₁_1.set (.unnamed u) w_u).update ((Hole.id (.unnamed u)).step .borrowMut) v_r =
              some (Ω₁_1.set (.unnamed u) (.borrowMut ℓ₀ v_r)) := by
            simp [State.update, State.lookup, w_u, State.set_set_self]
          rw [h_eq, hupd_loan_step] at hupd₂; injection hupd₂ with hΩ'_eq
          have hm_rel : MoveValueRel h_borrow u (.refMut 0 v_r.ty) S_l.Ω (S_r.stepTo Ω'_r ρ'_r).Ω :=
            ⟨hnotInBor, hnotInAbs, .borrowMut ℓ₀ v_r, Ω₁_1, hlook, rfl, hupd_m_bot, hfresh_1, rfl, .refl _, hΩ'_eq.symm⟩
          exact ⟨S_l, .inl rfl, hm_rel.toStateRelMEnv hS_l hS'_r
            (fun σ _ => by
              dsimp [EnvState.stepTo, S_r]
              rw [happly_r.lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm])
            (fun A _ f₀ f₁ hf₀ hf₁ => by
              dsimp [EnvState.stepTo, S_r] at hf₁
              rw [happly_r.lookup?_backVar_of_ne (fun idx hr => by rw [h_eq] at hr; cases hr),
                  HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u A.absId).symm, hf₀] at hf₁
              injection hf₁ with e; subst e; exact .refl _)⟩
        · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
    · have hloan_1 : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
        rwa [State.lookup_set_ne_root Ω₁ w_u hroot_loan] at hloan
      rw [State.update_set_ne_root Ω₁_1 w_u v_r hroot_loan] at hupd₂
      rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'_1, hupd₂_1, rfl⟩
      have hfreshAnon' : Ω'_1 (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₂_1 hroot_loan,
            State.update_apply_ne_root hupd₁_1 hne_bor, hfreshAnon]
      have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd
      have huniq_loan_1 : h_loan.UniqueAbsIn Ω₁ := (Hole.uniqueAbsIn_set h_loan Ω₁ (.unnamed u) w_u).mp huniq_loan
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan_1
      have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
        rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
          ⟨vh, rfl⟩ | hdisj
        · exfalso
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
          · have hln := hloan
            rw [State.lookup_append hbor, Val.lookup_prepend] at hln
            cases δ <;> try (simp [Val.lookup] at hln)
            have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
            have hc := Val.canEndMutBor_of_lookup hvalid hv_look
            simp [Val.canEndMutBor] at hc
        · exact hdisj
      have hunary : ∀ δ, δ ≠ ValStep.borrowMut → (Val.borrowMut ℓ₁ v_m : Val).lookup (ValHole.step .here δ) = none := by
        rintro (_ | _ | _ | _ | _ | _) h <;> first | contradiction | rfl
      rcases Hole.trichotomy_of_lookup_unary hlook_m₁ hunary hbor_1 with ⟨vh, heq_m⟩ | ⟨vh, heq_b⟩ | hdisj_m_bor
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp only [Hole.append_here] at heq_m; subst heq_m
          have heq_val : some (Val.borrowMut ℓ v_r) = some (Val.borrowMut ℓ₁ v_m) := hbor_1.symm.trans hlook_m₁
          injection heq_val with heq_val'
          injection heq_val' with heq_ℓ _
          have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
            rwa [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd] at hloan_1
          have hc := hfreshLoan.containsLoan_false_of_lookup hloan_l
          rw [heq_ℓ] at hc
          simp [Val.containsLoan] at hc
        · cases hbor_l_opt : Ω_l.lookup h_borrow with
          | none =>
            rw [heq_m, State.lookup_append_none hbor_l_opt] at hlook
            cases hlook
          | some w_l =>
            have hupd_app : Ω_l.update (h_borrow.append (Hole.ValHole.prepend δ vh')) (.borrowMut ℓ₁ v_m) = some Ω₁ := by
              rwa [← heq_m]
            obtain ⟨w_1, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt (Hole.ValHole.prepend δ vh') hupd_app
            have hw_1_eq : w_1 = .borrowMut ℓ v_r :=
              Option.some.inj ((State.lookup_of_update hupd_bor_r).symm.trans hbor_1)
            subst hw_1_eq
            rw [Val.update_prepend] at hw_upd
            cases δ <;> cases w_l <;> simp at hw_upd
            rename_i ℓ_b v_l
            obtain ⟨hv_upd, heq_ℓb⟩ := hw_upd
            cases heq_ℓb.symm
            have hv_look : v_l.lookup vh' = some (.borrowMut ℓ₀ v_m) := by
              have hl := hlook; rw [heq_m] at hl; rwa [State.lookup_append hbor_l_opt, Val.lookup_prepend] at hl
            have hvm_can : v_m.canEndMutBor = Bool.true := by
              have hc := Val.canEndMutBor_of_lookup hvalid (Val.lookup_of_update hv_upd)
              simpa [Val.canEndMutBor] using hc
            have hvalid_l := Val.canEndMutBor_of_lookup_update hv_look (by simp [Val.canEndMutBor, hvm_can]) hv_upd hvalid
            have hsize_l : v_l.sizeof = τ.sizeof := by
              have heq := Val.update_sizeof_eq hv_look hv_upd rfl; omega
            have hv_ty_eq : v_r.ty = v_l.ty := Val.update_ty_eq hv_look hv_upd rfl
            have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
              intro habs
              have hplain_b := Val.isPlainVal_of_lookup (Val.isPlainVal_of_hasPlainTy (hplain_abs habs)) (Val.lookup_of_update hv_upd)
              simp [Val.isPlainVal] at hplain_b
            have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd_bor_r] at hloan_1
            obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
            have hΩ₁_eq : Ω₁_1 = Ω₁_l := by
              rw [hv_ty_eq] at hupd₁_1
              have h1 : Ω₁.update h_borrow (.bot (.refMut 0 v_l.ty)) = Ω_l.update h_borrow (.bot (.refMut 0 v_l.ty)) :=
                State.update_idem hupd_bor_r (.bot (.refMut 0 v_l.ty))
              rw [hupd₁_1, hupd₁_l] at h1; exact Option.some.inj h1
            have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
            obtain ⟨Ω'_l, hupd₂_l, hlook_loan'_l⟩ := State.update_lookup_self hloan_1l v_l
            have hlook_final_m : Ω'_l.lookup (h_loan.append vh') = some (.borrowMut ℓ₀ v_m) := by
              rw [State.lookup_append hlook_loan'_l]; exact hv_look
            have hupd_final_m : Ω'_l.update (h_loan.append vh') (.borrowMut ℓ₁ v_m) = some Ω'_1 := by
              have h1 : Ω'_l.update (h_loan.append vh') (.borrowMut ℓ₁ v_m) = Ω'_l.update h_loan v_r :=
                State.update_append hlook_loan'_l vh' hv_upd
              rw [h1, State.update_idem hupd₂_l v_r, ← hΩ₁_eq]; exact hupd₂_1
            have hf₁ : Ω₁_l.FreshLoan ℓ₁ := State.FreshLoan.of_update hfreshLoan hupd₁_l rfl
            have hlook_step : Ω_l.lookup (.step h_borrow .borrowMut) = some v_l := by simp [State.lookup, hbor_l_opt]
            have hvl_no_1 : v_l.containsLoan ℓ₁ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_step
            have hfresh'₁ : Ω'_l.FreshLoan ℓ₁ := State.FreshLoan.of_update hf₁ hupd₂_l hvl_no_1
            have huniq'_m : (h_loan.append vh').UniqueAbsIn Ω'_l := by
              have habs_eq : (h_loan.append vh').absId? = h_loan.absId? := by
                simp only [Hole.absId?_eq_root_absId?, Hole.root_append]
              unfold Hole.UniqueAbsIn; rw [habs_eq]
              exact (huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l
            have hty_vl : EqUpToRegions (stateValTy Ω_l v_l) τ := by
              have ht := eqUpToRegions_stateValTy_iff.mp hty
              rw [hv_ty_eq] at ht
              exact eqUpToRegions_stateValTy_iff.mpr ht
            have hnot_abs_loan : ∀ b idx, h_loan.root ≠ .abs b idx := fun b idx hr => by
              have hplain_b := Val.isPlainVal_of_lookup
                (Val.isPlainVal_of_hasPlainTy (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr)))
                (Val.lookup_of_update hv_upd)
              simp [Val.isPlainVal] at hplain_b
            obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l_opt
            have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
              .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_l, ρ'_l,
                hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l, happly_l,
                hsize_l, hplain_abs_l, huniq_loan_l, hty_vl, rfl⟩
            have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
            obtain ⟨hv?'_m, heval'_m⟩ := EvalHoleOrVal.exists_of_wf hS'_l (v := v_m) (h_loan.append vh') fun ℓ' hc =>
              containsBorrowShrRes_of_lookup hlook_final_m (by simpa [Val.containsBorrowShrRes] using hc)
            have hstep_rb : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
                ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_1.set (.unnamed u) w_u) (ρ'_l.setOpt (anonVar u) hv?'_m)) :=
              .reborrowMutBorrow hlook_final_m hfresh'₁ hupd_final_m hfreshAnon' heval'_m hsize huniq'_m
                (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty_m))
            exact ⟨_, hs_l, hstep_rb.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
              (hstep_rb.preserves_wf hS'_l) hS'_r
              (fun σ _ => by
                dsimp [EnvState.stepTo, S_r]
                simp [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm,
                      happly_l.lookup?_symVar, happly_r.lookup?_symVar])
              (fun B _ f₀ f₁ hf₀ hf₁ => by
                dsimp [EnvState.stepTo, S_r] at hf₀ hf₁
                rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm,
                    happly_l.lookup?_backVar_of_ne (hnot_abs_loan B.absId)] at hf₀
                rw [happly_r.lookup?_backVar_of_ne (hnot_abs_loan B.absId),
                    HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, hf₀] at hf₁
                injection hf₁ with e; subst e; exact .refl _))⟩
      · have hins := Hole.insideBorrowedValue_step_borrowMut_append h_m vh
        rw [← heq_b, hnotInBor] at hins
        cases hins
      · have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁ :=
          ⟨huniq, hfreshLoan, v_m, hlook, hupd, hsize, eqUpToRegions_stateValTy_iff.mp hty_m⟩
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rwa [State.lookup_of_update_disjoint hdisj_m_bor hupd] at hbor_1
        obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
        obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_m_bor hupd hupd₁_l
        rw [hupd₁_1] at hc₁; injection hc₁ with e1; subst e1
        have hlook_m₁_l : Ω₁_l.lookup h_m = some (.borrowMut ℓ₀ v_m) := by
          rw [State.lookup_of_update_disjoint hdisj_m_bor.symm hupd₁_l, hlook]
        have hm₁ : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω₁_l Ω₁_1 :=
          ⟨huniq.of_update hupd₁_l, State.FreshLoan.of_update hfreshLoan hupd₁_l rfl,
           v_m, hlook_m₁_l, hc₂, hsize, eqUpToRegions_stateValTy_iff.mp hty_m⟩
        have hloan_1_1 : Ω₁_1.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_1, hloan_1]
        have hp_loan : ¬ h_loan.IsPrefixOf h_m := by
          intro hp
          obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
          rw [heq, State.lookup_append hloan_1 vh] at hlook_m₁
          obtain ⟨_, hc⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_m₁
          cases hc
        have hlook_step : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor_l]
        have hvr_no_1 : v_r.containsLoan ℓ₁ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_step
        obtain ⟨Ω'_l, hloan_1l, hupd₂_l, hm'⟩ :=
          hm₁.step_pullback hloan_1_1 hupd₂_1 hp_loan hsize_r hvr_no_1 (eqUpToRegions_stateValTy_iff.mp hty)
        obtain ⟨huniq'_m, hfresh'₁, v'_m, hlook'_m, hupd'_m, hsize'_m, hty'_m⟩ := hm'
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
        obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
        have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
          .inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_r, ρ'_l,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
            hsize_r, hplain_abs, huniq_loan_l,
            eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
        have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
        obtain ⟨hv?'_m, heval'_m⟩ := EvalHoleOrVal.exists_of_wf hS'_l (v := v'_m) h_m fun ℓ' hc =>
          containsBorrowShrRes_of_lookup hlook'_m (by simpa [Val.containsBorrowShrRes] using hc)
        have hstep_rb : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
            ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_1.set (.unnamed u) w_u) (ρ'_l.setOpt (anonVar u) hv?'_m)) :=
          .reborrowMutBorrow hlook'_m hfresh'₁ hupd'_m hfreshAnon' heval'_m hsize'_m huniq'_m
            (eqUpToRegions_stateValTy_iff.mpr hty'_m)
        have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
          intro b
          by_cases hb : ∃ idx, h_loan.root = .abs b idx
          · obtain ⟨idx, hr⟩ := hb
            exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs
              happly_l happly_r hr hr rfl
              (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr))).1
              (fun σ _ => (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?_m).symm)
              (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u b).symm hv?_m).symm
              (by dsimp [S_r]; exact (State.findAbs?_loansMut_of_update hlook hupd rfl rfl b).1.symm)
              (by rw [State.findAbs?_set]; exact (State.findAbs?_loansMut_of_update hlook'_m hupd'_m rfl rfl b).1.symm)
              (fun _ _ h₁ h₂ => by
                dsimp [S_r] at h₂
                exact ((State.findAbs?_loansMut_of_update hlook hupd rfl rfl b).2 _ _ h₁ h₂).2.symm)
              (fun _ _ h₁ h₂ => by
                rw [State.findAbs?_set] at h₂
                exact ⟨((State.findAbs?_loansMut_of_update hlook'_m hupd'_m rfl rfl b).2 _ _ h₁ h₂).1.symm,
                  ((State.findAbs?_loansMut_of_update hlook'_m hupd'_m rfl rfl b).2 _ _ h₁ h₂).2.symm⟩)
          · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
                happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
            exact (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u b).symm hv?_m).symm
        exact ⟨_, hs_l, hstep_rb.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
          (hstep_rb.preserves_wf hS'_l) hS'_r
          (fun σ _ => by
            dsimp [EnvState.stepTo, S_r]
            simp [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm,
                  happly_l.lookup?_symVar, happly_r.lookup?_symVar])
          (fun B _ f₀ f₁ hf₀ hf₁ => by
            dsimp [EnvState.stepTo] at hf₀ hf₁
            simp only [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, hback_eq B.absId] at hf₀
            rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))⟩

private theorem endMutBorrow_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_b τ : Ty} {v_ref : Val}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀ τ_b))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁ τ_b) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndMutBorrowStep h_loan ℓ τ v_ref Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀ τ_b) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁ τ_b) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_borrow, v_r, Ω₁_r, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty, hv_eq⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁ τ_b) := State.lookup_of_update hupd_b
  have hatom_b : (Val.borrowShr ℓ₁ τ_b).IsAtomic := Val.isAtomic_borrowShr ℓ₁
  have hatom_loan : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
  have hdisj_b_loan : h_b.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hloan with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hloan] at hlook_b_r
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic hatom_loan hlook_b_r; cases heq'
    · exact hdisj
  have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan hatom_loan hbor with ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan
        rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hbor with ⟨vh, heq_bor⟩ | hdisj_b_bor
  · rw [heq_bor] at hlook_b hupd_b
    cases hbor_l_opt : Ω_l.lookup h_borrow with
    | none => rw [State.lookup_append_none hbor_l_opt] at hlook_b; cases hlook_b
    | some w_l =>
      obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_b
      have hw_r_eq : w_r = .borrowMut ℓ v_r :=
        Option.some.inj ((State.lookup_of_update hupd_bor_r).symm.trans hbor)
      subst hw_r_eq
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        have hl := hlook_b
        rwa [State.lookup_append hbor_l_opt] at hl
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.borrowMut_of_update_ne_borrowMut hw_look hw_upd (by rintro ⟨⟩)
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look rfl hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd rfl
        omega
      have hv_ty_eq : v_r.ty = v_l.ty := Val.update_ty_eq hv_look hv_upd rfl
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        have hdisj_bor_loan : h_borrow.Disjoint h_loan := hdisj_loan_bor.symm
        rwa [State.lookup_of_update_disjoint hdisj_bor_loan hupd_bor_r] at hloan
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
      have hΩ₁_eq : Ω₁_r = Ω₁_l := by
        rw [hv_ty_eq] at hupd₁
        have h1 : Ω_r.update h_borrow (.bot (.refMut 0 v_l.ty)) = Ω_l.update h_borrow (.bot (.refMut 0 v_l.ty)) :=
          State.update_idem hupd_bor_r (.bot (.refMut 0 v_l.ty))
        rw [hupd₁, hupd₁_l] at h1
        injection h1
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, hlook_loan'_l⟩ := State.update_lookup_self hloan_1l v_l
      have hlook_final_b : Ω'_l.lookup (h_loan.append vh') = some (.borrowShr ℓ₀ τ_b) := by
        rw [State.lookup_append hlook_loan'_l]; exact hv_look
      have hupd_final_b : Ω'_l.update (h_loan.append vh') (.borrowShr ℓ₁ τ_b) = some Ω'_r := by
        have h1 : Ω'_l.update (h_loan.append vh') (.borrowShr ℓ₁ τ_b) = Ω'_l.update h_loan v_r :=
          State.update_append hlook_loan'_l vh' hv_upd
        rw [h1, State.update_idem hupd₂_l v_r]
        rw [← hΩ₁_eq]
        exact hupd₂
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
      have huniq'_b : (h_loan.append vh').UniqueAbsIn Ω'_l := by
        have habs_eq : (h_loan.append vh').absId? = h_loan.absId? := by
          simp only [Hole.absId?_eq_root_absId?, Hole.root_append]
        unfold Hole.UniqueAbsIn
        rw [habs_eq]
        exact (huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l
      have hnotAbs_loan : h_loan.insideAbs ≠ Bool.true := by
        intro habs
        have hplain_b := Val.isPlainVal_of_lookup (Val.isPlainVal_of_hasPlainTy (hplain_abs habs)) (Val.lookup_of_update hv_upd)
        simp [Val.isPlainVal] at hplain_b
      have hty_vl : EqUpToRegions (stateValTy Ω_l v_l) τ := by
        have ht := eqUpToRegions_stateValTy_iff.mp hty
        rw [hv_ty_eq] at ht
        exact eqUpToRegions_stateValTy_iff.mpr ht
      exact ⟨Ω'_l,
        ⟨h_borrow, v_l, Ω₁_l, hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l,
          hsize_l, (fun h => False.elim (hnotAbs_loan h)), huniq_loan_l, hty_vl,
          (fun h => False.elim (hnotAbs_loan h))⟩,
        h_loan.append vh', hlook_final_b, hupd_final_b, huniq'_b⟩
  · have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_b_loan hupd_b, hloan]
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_b_bor hupd_b, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_b_bor hupd_b hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with e1; subst e1
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_b_loan hc₂ hupd₂_l
    rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook'_b : Ω'_l.lookup h_b = some (.borrowShr ℓ₀ τ_b) := by
      rw [State.lookup_of_update_disjoint hdisj_b_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_b_bor.symm hupd₁_l, hlook_b]
    have huniq'_b : h_b.UniqueAbsIn Ω'_l := (huniq_b.of_update hupd₁_l).of_update hupd₂_l
    have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
    exact ⟨Ω'_l,
      ⟨h_borrow, v_r, Ω₁_l, hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), hv_eq⟩,
      h_b, hlook'_b, hd₂, huniq'_b⟩

private theorem endMutBorrow_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_b τ : Ty} {v_ref : Val}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀ τ_b))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁ τ_b) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndMutBorrowStep h_loan ℓ τ v_ref Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀ τ_b) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁ τ_b) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_borrow, v_r, Ω₁_r, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty, hv_eq⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁ τ_b) := State.lookup_of_update hupd_b
  have hatom_b : (Val.borrowRes ℓ₁ τ_b).IsAtomic := Val.isAtomic_borrowRes ℓ₁
  have hatom_loan : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
  have hdisj_b_loan : h_b.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hloan with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hloan] at hlook_b_r
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic hatom_loan hlook_b_r; cases heq'
    · exact hdisj
  have hdisj_b_bor : h_b.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hbor with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · rw [Hole.append] at heq; subst heq; rw [hlook_b_r] at hbor; cases hbor
      · rw [heq, State.lookup_append hbor, Val.lookup_prepend] at hlook_b_r
        cases δ <;> simp [Val.lookup] at hlook_b_r
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ₁ τ_b) := by simpa [Val.lookup] using hlook_b_r
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan hatom_loan hbor with ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan
        rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [← State.lookup_of_update_disjoint hdisj_b_loan hupd_b, hloan]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
    rw [← State.lookup_of_update_disjoint hdisj_b_bor hupd_b, hbor]
  obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
  obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_b_bor hupd_b hupd₁_l
  rw [hupd₁] at hc₁; injection hc₁ with e1; subst e1
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
  obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
  obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_b_loan hc₂ hupd₂_l
  rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
  have hlook'_b : Ω'_l.lookup h_b = some (.borrowRes ℓ₀ τ_b) := by
    rw [State.lookup_of_update_disjoint hdisj_b_loan.symm hupd₂_l,
        State.lookup_of_update_disjoint hdisj_b_bor.symm hupd₁_l, hlook_b]
  have huniq'_b : h_b.UniqueAbsIn Ω'_l := (huniq_b.of_update hupd₁_l).of_update hupd₂_l
  have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
  exact ⟨Ω'_l,
    ⟨h_borrow, v_r, Ω₁_l, hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), hv_eq⟩,
    h_b, hlook'_b, hd₂, huniq'_b⟩

private theorem endMutBorrow_comm_rewriteBorrowShr
    {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ : Ty} {v_ref : Val} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hstep : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndMutBorrowStep h_loan ℓ τ v_ref Ω₁ Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endMutBorrow_comm_borrowShrStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .step hrew' hlook' hupd' huniq'⟩

private theorem endMutBorrow_comm_rewriteBorrowShrRes
    {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ : Ty} {v_ref : Val} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hstep : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndMutBorrowStep h_loan ℓ τ v_ref Ω₁ Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endMutBorrow_comm_borrowShrStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endMutBorrow_comm_borrowResStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepRes hrew' hlook' hupd' huniq'⟩

private theorem endMutBorrow_comm_rewriteBorrowShrList
    {splits : List (Loan × Loan)} {h_loan : Hole} {ℓ : Loan} {τ : Ty} {v_ref : Val} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hstep : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndMutBorrowStep h_loan ℓ τ v_ref Ω₁ Ω'₁ ∧ RewriteBorrowShrList splits Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | nil _ => exact ⟨Ω'₂, hstep, .nil Ω'₂⟩
  | cons hrew_one _ ih =>
    obtain ⟨Ω'_mid, hstep_mid, hrew_rest'⟩ := ih hstep
    obtain ⟨Ω'₁, hstep₁, hrew_one'⟩ := endMutBorrow_comm_rewriteBorrowShr hrew_one hstep_mid
    exact ⟨Ω'₁, hstep₁, .cons hrew_one' hrew_rest'⟩

private theorem RewriteBorrowShrList.preserves_freshAbsId_priv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  induction hrew with
  | nil _ => exact hf
  | cons hrew_one _ ih => exact ih (RewriteBorrowShr.preserves_freshAbsId hrew_one hf)

private theorem endMutBorrow_preserves_freshSym {h_loan : Hole} {ℓ : Loan} {τ : Ty} {v_ref : Val} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω Ω') {σ : SymId} (hf : Ω.FreshSym σ) : Ω'.FreshSym σ := by
  obtain ⟨h_borrow, v_r, Ω₁, _, hbor, _, _, _, hupd₁, hupd₂, _, _, _, _, _⟩ := hs
  have hlook_step_bor : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by
    simp [State.lookup, hbor]
  have hvr_no : v_r.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup hlook_step_bor
  have hf₁ := State.FreshSym.of_update hf hupd₁ (by simp [Val.containsSym])
  exact State.FreshSym.of_update hf₁ hupd₂ hvr_no

private theorem endMutBorrow_preserves_freshLoan {h_loan : Hole} {ℓ ℓ' : Loan} {τ : Ty} {v_ref : Val} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω Ω') (hf : Ω.FreshLoan ℓ') : Ω'.FreshLoan ℓ' := by
  obtain ⟨h_borrow, v_r, Ω₁, _, hbor, _, _, _, hupd₁, hupd₂, _, _, _, _, _⟩ := hs
  have hlook_step_bor : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by
    simp [State.lookup, hbor]
  have hvr_no : v_r.containsLoan ℓ' = Bool.false :=
    hf.containsLoan_false_of_lookup hlook_step_bor
  have hf₁ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan])
  exact State.FreshLoan.of_update hf₁ hupd₂ hvr_no

private theorem endMutBorrow_preserves_freshAbsId {h_loan : Hole} {ℓ : Loan} {τ : Ty} {v_ref : Val} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep h_loan ℓ τ v_ref Ω Ω') {absId : AbsId} (hf : Ω.FreshAbsId absId) : Ω'.FreshAbsId absId := by
  obtain ⟨_, _, Ω₁, _, _, _, _, _, hupd₁, hupd₂, _, _, _, _, _⟩ := hs
  exact State.freshAbsId_of_update (State.freshAbsId_of_update hf hupd₁) hupd₂

theorem Hole.uniqueAbsIn_pushAbsList_of_ne_absId {Ω : State} {As : List RegionAbs} {h : Hole}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    h.UniqueAbsIn (Ω.pushAbsList As) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases ha : h.absId? with
  | none => rfl
  | some a =>
    have hne_a : ∀ B ∈ As, a ≠ B.absId := fun B hB e => hne B hB (ha ▸ congrArg some e)
    exact State.uniqueAbsAt_pushAbsList_of_ne hne_a

private theorem Val.activeLoansMut_eq_nil_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.activeLoansMut = [] ∧ v.activeLoansMutTyped = [] := by
  induction v with
  | lit _ | sym _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.activeLoansMut, Val.activeLoansMutTyped, (ih₀ h.1).1, (ih₀ h.1).2, (ih₁ h.2).1, (ih₁ h.2).2]
  | _ => cases h

private theorem SharedReborrowVal.activeLoansMut_eq_nil {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    v.activeLoansMut = [] ∧ v.activeLoansMutTyped = [] ∧
    v_k.activeLoansMut = [] ∧ v_k.activeLoansMutTyped = [] ∧
    v_f.activeLoansMut = [] ∧ v_f.activeLoansMutTyped = [] := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sym hplain _ _ _ =>
    obtain ⟨h1, h2⟩ := Val.activeLoansMut_eq_nil_of_isPlainVal hplain
    exact ⟨h1, h2, h1, h2, rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp [Val.activeLoansMut, Val.activeLoansMutTyped,
      iha.1, iha.2.1, iha.2.2.1, iha.2.2.2.1, iha.2.2.2.2.1, iha.2.2.2.2.2,
      ihb.1, ihb.2.1, ihb.2.2.1, ihb.2.2.2.1, ihb.2.2.2.2.1, ihb.2.2.2.2.2]

private theorem SharedReborrowVal.freshSym_of_containsSym_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) {σ : SymId}
    (hc : v_f.containsSym σ = Bool.true) : Ω.FreshSym σ := by
  induction h with
  | lit _ | borrowShr _ _ => cases hc
  | sym _ hf _ _ => simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hc
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with h₁ | h₂
    · exact iha h₁
    · exact ihb h₂

private theorem RewriteBorrowShr.findAbs?_loansMut {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (b : AbsId) :
    (Ω₁.findAbs? b).isSome = (Ω₂.findAbs? b).isSome ∧
    (∀ A₁ A₂, Ω₁.findAbs? b = some A₁ → Ω₂.findAbs? b = some A₂ →
      A₁.numLoansMut = A₂.numLoansMut ∧ A₁.loansMutTyped = A₂.loansMutTyped) := by
  induction hrew with
  | refl => exact ⟨rfl, fun _ _ h₁ h₂ => by rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩⟩
  | @step Ω_m _ _ _ _ hlook hupd _ ih =>
    have hs := State.findAbs?_loansMut_of_update hlook hupd rfl rfl b
    refine ⟨ih.1.trans hs.1.symm, fun A₁ A₂ h₁ h₂ => ?_⟩
    cases hm : Ω_m.findAbs? b with
    | none => rw [h₁, hm] at ih; cases ih.1
    | some A_m =>
      exact ⟨(ih.2 _ _ h₁ hm).1.trans (hs.2 _ _ hm h₂).1.symm,
             (ih.2 _ _ h₁ hm).2.trans (hs.2 _ _ hm h₂).2.symm⟩

private theorem RewriteBorrowShrRes.findAbs?_loansMut {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (b : AbsId) :
    (Ω₁.findAbs? b).isSome = (Ω₂.findAbs? b).isSome ∧
    (∀ A₁ A₂, Ω₁.findAbs? b = some A₁ → Ω₂.findAbs? b = some A₂ →
      A₁.numLoansMut = A₂.numLoansMut ∧ A₁.loansMutTyped = A₂.loansMutTyped) := by
  induction hrew with
  | refl => exact ⟨rfl, fun _ _ h₁ h₂ => by rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩⟩
  | @stepShr Ω_m _ _ _ _ hlook hupd _ ih | @stepRes Ω_m _ _ _ _ hlook hupd _ ih =>
    have hs := State.findAbs?_loansMut_of_update hlook hupd rfl rfl b
    refine ⟨ih.1.trans hs.1.symm, fun A₁ A₂ h₁ h₂ => ?_⟩
    cases hm : Ω_m.findAbs? b with
    | none => rw [h₁, hm] at ih; cases ih.1
    | some A_m =>
      exact ⟨(ih.2 _ _ h₁ hm).1.trans (hs.2 _ _ hm h₂).1.symm,
             (ih.2 _ _ h₁ hm).2.trans (hs.2 _ _ hm h₂).2.symm⟩

private theorem RewriteBorrowShrList.findAbs?_loansMut {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (b : AbsId) :
    (Ω₁.findAbs? b).isSome = (Ω₂.findAbs? b).isSome ∧
    (∀ A₁ A₂, Ω₁.findAbs? b = some A₁ → Ω₂.findAbs? b = some A₂ →
      A₁.numLoansMut = A₂.numLoansMut ∧ A₁.loansMutTyped = A₂.loansMutTyped) := by
  induction hrew with
  | nil => exact ⟨rfl, fun _ _ h₁ h₂ => by rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩⟩
  | @cons _ _ _ _ Ω_m _ h₁ _ ih =>
    have hs := h₁.findAbs?_loansMut b
    refine ⟨hs.1.trans ih.1, fun A₁ A₂ hA₁ hA₂ => ?_⟩
    cases hm : Ω_m.findAbs? b with
    | none => rw [hA₁, hm] at hs; cases hs.1
    | some A_m => exact ⟨(hs.2 _ _ hA₁ hm).1.trans (ih.2 _ _ hm hA₂).1, (hs.2 _ _ hA₁ hm).2.trans (ih.2 _ _ hm hA₂).2⟩

private theorem lookup?_bindValSymsEnv_symVar_congr (v : Val) (hv : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hsym : ∀ σ, ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    ∀ σ, (bindValSymsEnv v hv ρ₁).lookup? (symVar σ) = (bindValSymsEnv v hv ρ₂).lookup? (symVar σ) := by
  induction v generalizing hv ρ₁ ρ₂ with
  | sym σ' _ =>
    intro σ
    by_cases he : σ = σ'
    · subst he; simp [bindValSymsEnv]
    · simp [bindValSymsEnv, mt symVar_inj.mp he, hsym σ]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact ih₁ hv₁ (ih₀ hv₀ hsym)
    | _ => exact ih₁ _ (ih₀ _ hsym)
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' hsym
    | _ => exact ih _ hsym
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' hsym
    | _ => exact ih _ hsym
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv hsym
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hsym

private theorem lookup?_bindValSymsEnv_symVar_of_not_containsSym (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv)
    {σ : SymId} (hno : v.containsSym σ = Bool.false) :
    (bindValSymsEnv v hv ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction v generalizing hv ρ with
  | sym σ' _ =>
    have hne : σ ≠ σ' := fun he => by subst he; simp [Val.containsSym] at hno
    simp [bindValSymsEnv, mt symVar_inj.mp hne]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hno
    cases hv with
    | pair hv₀ hv₁ => exact (ih₁ hv₁ _ hno.2).trans (ih₀ hv₀ _ hno.1)
    | _ => exact (ih₁ _ _ hno.2).trans (ih₀ _ _ hno.1)
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' ρ hno
    | _ => exact ih _ ρ hno
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' ρ hno
    | _ => exact ih _ ρ hno
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv ρ hno
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem evalVal_congr_find_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {w : Val} {hv? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ w hv?)
    (hw_bor : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω₂.containsBorrowShrRes ℓ)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ w hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h]))
                (ih₁ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h]))
  | left τ _ ih => exact .left τ (ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | right τ _ ih => exact .right τ (ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | @borrowShr ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    exact .borrowShr τ hf₂ (ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h)
  | @borrowRes ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    exact .borrowRes τ hf₂ (ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h)
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem endMutBorrow_evalHoleOrVal_loanShr {S_l : EnvState} {Ω'_l : State} {ρ'_l : HLLCEnv}
    {h_l h_s : Hole} {ℓ ℓ₀ : Loan} {τ : Ty} {v_ref v : Val} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF) (hwf_l : (S_l.stepTo Ω'_l ρ'_l).WF)
    (hs_l : IsEndMutBorrowStep h_l ℓ τ v_ref S_l.Ω Ω'_l)
    (hlook : S_l.lookup h_s = some (.loanShr ℓ₀ v)) (huniq : h_s.UniqueAbsIn S_l.Ω)
    (hlook' : Ω'_l.lookup h_s = some (.loanShr ℓ₀ v))
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_s v hv?)
    (hsym_l : ∀ σ, ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) :
    ∃ hv_v, hv? = some hv_v ∧ EvalHoleOrVal Ω'_l ρ'_l h_s v (some hv_v) := by
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hlook huniq
  obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  obtain ⟨h_b₁, v₁_r, Ω₁_l, hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, _, _, huniq_l, _, _⟩ := hs_l
  obtain ⟨_, _, _, _, _, hf₁, hf₂⟩ := reorg_endMutBorrow_loanShr
    hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr hS_l.loanShrClean
    hloan_l hbor_l hnotInBor₁ hnotInAbs₁ hvalid₁ hupd₁_l hupd₂_l huniq_l
  obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_l h_s fun ℓ' hc =>
    containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc)
  have hev_v' : EvalVal Ω'_l ρ'_l v (some hv_v) := evalVal_congr_find_sym hev_v
    (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc))
    (fun ℓ' _ => (hf₂ ℓ').trans (hf₁ ℓ')) hsym_l
  cases EvalHoleOrVal.of_evalVal_some hev_v' heval'
  exact ⟨hv_v, rfl, heval'⟩

private def SameFindAbsLoansMut (Ω₁ Ω₂ : State) (b : AbsId) : Prop :=
  (Ω₁.findAbs? b).isSome = (Ω₂.findAbs? b).isSome ∧
  (∀ A₁ A₂, Ω₁.findAbs? b = some A₁ → Ω₂.findAbs? b = some A₂ →
    A₁.numLoansMut = A₂.numLoansMut ∧ A₁.loansMutTyped = A₂.loansMutTyped)

private theorem SameFindAbsLoansMut.trans {Ω₁ Ω₂ Ω₃ : State} {b : AbsId}
    (h₁₂ : SameFindAbsLoansMut Ω₁ Ω₂ b) (h₂₃ : SameFindAbsLoansMut Ω₂ Ω₃ b) :
    SameFindAbsLoansMut Ω₁ Ω₃ b := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun A₁ A₃ f₁ f₃ => ?_⟩
  cases f₂ : Ω₂.findAbs? b with
  | none => have h := h₁₂.1; rw [f₁, f₂] at h; cases h
  | some A₂ => exact ⟨(h₁₂.2 _ _ f₁ f₂).1.trans (h₂₃.2 _ _ f₂ f₃).1, (h₁₂.2 _ _ f₁ f₂).2.trans (h₂₃.2 _ _ f₂ f₃).2⟩

private theorem SameFindAbsLoansMut.pushAbs_ne (Ω : State) (A : RegionAbs) {b : AbsId} (hne : b ≠ A.absId) :
    SameFindAbsLoansMut Ω (Ω.pushAbs A) b := by
  refine ⟨by rw [State.findAbs?_pushAbs_ne Ω hne], fun A₁ A₂ h₁ h₂ => ?_⟩
  rw [State.findAbs?_pushAbs_ne Ω hne, h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩

private theorem SameFindAbsLoansMut.of_update {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hlm : u.activeLoansMut = w.activeLoansMut)
    (hlmt : u.activeLoansMutTyped = w.activeLoansMutTyped) (b : AbsId) :
    SameFindAbsLoansMut Ω Ω' b :=
  let hs := State.findAbs?_loansMut_of_update hlook hupd hlm.symm hlmt.symm b
  ⟨hs.1.symm, fun A₁ A₂ h₁ h₂ => ⟨(hs.2 A₁ A₂ h₁ h₂).1.symm, (hs.2 A₁ A₂ h₁ h₂).2.symm⟩⟩

theorem endMutBorrow_comm_reborrowSharedBorrow
    {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hstep : IsZeroOrOneEndMutBorrowEnv
      (S_l.stepTo
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  let S_r := S_l.stepTo (Ω_r.pushAbs A)
    ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_l, h_b, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .reborrowSharedBorrow hlook hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · have hS_r : S_r.WF := (StateRelEnv.reborrowSharedBorrow hlook hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
    dsimp only [EnvState.lookup, EnvState.stepTo, A] at hloan hbor hupd₁ happly_r
    have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
    have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShr.preserves_freshAbsId hrew hfreshAbs₁
    have hfreshAbs_r : Ω_r.FreshAbsId absId := RewriteBorrowShrList.preserves_freshAbsId_priv hrewSplits hfreshAbs₂
    have hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false := by
      intro idx v₀ hget
      have hmem : v₀ ∈ A.vals := List.mem_of_getElem? hget
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · simp only [Val.containsLoanMut, SharedReborrowVal.containsLoanMut_fresh hpart ℓ]
    have hne_abs_l : h_l.absId? ≠ some A.absId := lookup_loanMut_pushAbs_ne hloan hfreshAbs_r hnoA
    have hne_abs_b : h_b.absId? ≠ some A.absId := by
      have hnone : h_b.absId? = none := Hole.absId?_eq_none_of_insideAbs_false hnotInAbs
      rw [hnone]
      intro h; cases h
    have hlook_b_r : Ω_r.lookup h_b = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_b, hbor]
    have hlook_l_r : Ω_r.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_l, hloan]
    rw [State.update_pushAbs_of_absId?_ne Ω_r A (.bot (.refMut 0 v_r.ty)) hne_abs_b] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_mid, hupd₁_r, rfl⟩
    rw [State.update_pushAbs_of_absId?_ne Ω₁_mid A v_r hne_abs_l] at hupd₂
    rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'_r_mid, hupd₂_r, rfl⟩
    have huniq_l_r : h_l.UniqueAbsIn Ω_r := Hole.uniqueAbsIn_of_pushAbs huniq_loan
    have hstep_r : IsEndMutBorrowStep h_l ℓ τ v_r Ω_r Ω'_r_mid :=
      ⟨h_b, v_r, Ω₁_mid, hlook_l_r, hlook_b_r, hnotInBor, hnotInAbs, hvalid, hupd₁_r, hupd₂_r, hsize_r, hplain_abs, huniq_l_r,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), fun _ => rfl⟩
    obtain ⟨Ω'₂, hstep₂, hrewSplits'⟩ := endMutBorrow_comm_rewriteBorrowShrList hrewSplits hstep_r
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endMutBorrow_comm_rewriteBorrowShr hrew hstep₂
    rcases hstep₁ with ⟨h_b₁, v₁_r, Ω₁_mid₁,
      hloan₁, hbor₁, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_1, hupd₂_1, hsize₁, hplain_abs₁, huniq_loan₁, hty₁, hv₁_eq⟩
    have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
    have hdisj_bor : h_loan.Disjoint h_b₁ := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hbor₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hins := Hole.insideBorrowedValue_step_loanShr_append h_loan vh'
          rw [← Hole.append_prepend, ← heq, hnotInBor₁] at hins
          cases hins
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hlook_loan_1
          rw [heq, State.lookup_append hbor₁, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hv_look : v₁_r.lookup vh' = some (.loanShr ℓ₀ v_keep) := by simpa [Val.lookup] using hl
          have hc := Val.canEndMutBor_of_lookup hvalid₁ hv_look
          simp [Val.canEndMutBor] at hc
    have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
    have hdisj_loan : h_loan.Disjoint h_l := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hloan₁; cases hloan₁
        · have hl := hloan₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hno := SharedReborrowVal.containsLoanMut_keep hpart ℓ
          have hcon := Val.containsLoanMut_false_of_lookup hl hno
          simp only [Val.containsLoanMut, beq_self_eq_true] at hcon
          cases hcon
      · exact hdisj.symm
    have hdisj_l₁_b₁ : h_l.Disjoint h_b₁ := disjoint_loan_bor_of_endMutBorrow hloan₁ hbor₁ hvalid₁
    have hbor_l : Ω_l.lookup h_b₁ = some (.borrowMut ℓ v₁_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor₁]
    have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_loan hupd, hloan₁]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v₁_r.ty))
    obtain ⟨Ω₁_mid'₁, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_l₁_b₁.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v₁_r
    obtain ⟨Ω'_target, hc₃, hc₄⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂_1] at hc₃; injection hc₃ with heq₂; subst heq₂
    have huniq_loan_l : h_l.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan₁
    have hty_l : EqUpToRegions (stateValTy Ω_l v₁_r) τ :=
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty₁)
    have hstep_l : IsEndMutBorrowStep h_l ℓ τ v_r Ω_l Ω'_l :=
      ⟨h_b₁, v₁_r, Ω₁_l, hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l, hty_l, hv₁_eq⟩
    have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l]; exact hlook
    have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
      hpart.mono_freshSym (fun _ hf => endMutBorrow_preserves_freshSym hstep_l hf)
    have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
      endMutBorrow_preserves_freshLoan hstep_l hfreshLoan
    have hfreshAbs' : Ω'_l.FreshAbsId absId :=
      endMutBorrow_preserves_freshAbsId hstep_l hfreshAbs
    have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
      fun p hp => endMutBorrow_preserves_freshLoan hstep_l (hfreshSplits p hp)
    have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
    have hlook_step_bor : Ω_l.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
      simp [State.lookup, hbor_l]
    have hvr_no_bm : ∀ ℓ' ∈ v.allLoansShr, v₁_r.containsBorrowMut ℓ' = Bool.false := by
      intro ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hbor_c : Ω_c.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
        rw [State.lookup_of_update_disjoint (hdisj_bor.step_right .borrowMut) hupd_c, hlook_step_bor]
      exact Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hbor_c hno.2.2
    have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
      intro Ω'_c hupd_c' ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      obtain ⟨Ω_c1, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hupd₁_l
      obtain ⟨Ω_c2, hc3, hc4⟩ := State.update_comm_of_disjoint hdisj_loan hc2 hupd₂_l
      rw [hupd_c'] at hc4; injection hc4 with e; subst e
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hno1 := not_contains_of_update_bot hc1 hno
      exact not_contains_of_update_canEndMutBor hc3 hvalid₁ (hvr_no_bm ℓ' hmem) hno1
    obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_l τ hbor_l
    have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .inr ⟨Ω₁_l, Ω'_l, h_l, h_b₁, ℓ, τ, v₁_r, ρ'_l,
        hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, happly_l,
        hsize₁, hplain_abs₁, huniq_loan_l, hty_l, rfl⟩
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    obtain ⟨hv_v, rfl, heval'⟩ := endMutBorrow_evalHoleOrVal_loanShr hS_l hS'_l hstep_l hlook huniq
      hlook'_loan heval happly_l.lookup?_symVar
    have hstep_sb : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
        ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_r_mid.pushAbs A)
          ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
      .reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₄ hrew' heval'
        hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
    have hpart_nil := hpart.activeLoansMut_eq_nil
    have hback_ne : ∀ b, b ≠ absId → ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
      intro b hne_b
      by_cases hb : ∃ idx, h_l.root = .abs b idx
      · obtain ⟨idx, hr⟩ := hb
        have hin : h_l.insideAbs = Bool.true := Hole.insideAbs_eq_true_of_root_abs hr
        have hlm₀ : SameFindAbsLoansMut S_l.Ω S_r.Ω b :=
          SameFindAbsLoansMut.trans
            (SameFindAbsLoansMut.of_update hlook hupd
              (by simp [Val.activeLoansMut, hpart_nil.1, hpart_nil.2.2.1])
              (by simp [Val.activeLoansMutTyped, hpart_nil.2.1, hpart_nil.2.2.2.1]) b)
            (SameFindAbsLoansMut.trans (hrew.findAbs?_loansMut b)
              (SameFindAbsLoansMut.trans (hrewSplits.findAbs?_loansMut b)
                (SameFindAbsLoansMut.pushAbs_ne Ω_r A hne_b)))
        have hlm' : SameFindAbsLoansMut Ω'_l (Ω'_r_mid.pushAbs A) b :=
          SameFindAbsLoansMut.trans
            (SameFindAbsLoansMut.of_update hlook'_loan hc₄
              (by simp [Val.activeLoansMut, hpart_nil.1, hpart_nil.2.2.1])
              (by simp [Val.activeLoansMutTyped, hpart_nil.2.1, hpart_nil.2.2.2.1]) b)
            (SameFindAbsLoansMut.trans (hrew'.findAbs?_loansMut b)
              (SameFindAbsLoansMut.trans (hrewSplits'.findAbs?_loansMut b)
                (SameFindAbsLoansMut.pushAbs_ne Ω'_r_mid A hne_b)))
        exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs₁
          happly_l happly_r hr hr (hv₁_eq hin)
          (Val.hasPlainTy_iff.mp (hplain_abs hin)).1
          (fun σ hc => by
            have hvf_no : v_fresh.containsSym σ = Bool.false := by
              cases hvf : v_fresh.containsSym σ with
              | false => rfl
              | true =>
                have hfs := hpart.freshSym_of_containsSym_fresh hvf
                have hc' := hfs.containsSym_false_of_lookup hlook_step_bor
                rw [hv₁_eq hin, hc] at hc'; cases hc'
            dsimp [S_r, bindValSymsOptEnv]
            rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId),
                lookup?_bindValSymsEnv_symVar_of_not_containsSym v_fresh hv_v S_l.ρ hvf_no])
          (by
            dsimp [S_r, bindValSymsOptEnv]
            rw [HLLCEnv.lookup?_set_ne (mt backVar_inj.mp hne_b),
                HLLCEnv.lookup?_bindValSymsEnv_backVar])
          hlm₀.1 hlm'.1 (fun _ _ h₁ h₂ => (hlm₀.2 _ _ h₁ h₂).2) hlm'.2
      · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
            happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
        dsimp [S_r, bindValSymsOptEnv]
        rw [HLLCEnv.lookup?_set_ne (mt backVar_inj.mp hne_b),
            HLLCEnv.lookup?_bindValSymsEnv_backVar]
    refine ⟨_, hs_l, hstep_sb.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
      (hstep_sb.preserves_wf hS'_l) hS'_r (fun σ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
    · dsimp [EnvState.stepTo, S_r, bindValSymsOptEnv]
      rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId), happly_r.lookup?_symVar,
          HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId)]
      exact lookup?_bindValSymsEnv_symVar_congr v_fresh hv_v happly_l.lookup?_symVar σ
    · dsimp [EnvState.stepTo, S_r, bindValSymsOptEnv] at hf₀ hf₁
      by_cases hb : B.absId = absId
      · subst hb
        have hnot_abs : ∀ idx, h_l.root ≠ .abs B.absId idx := fun idx hr =>
          hne_abs_l ((Hole.absId?_eq_root_absId? h_l).trans (by rw [hr]; rfl))
        rw [happly_r.lookup?_backVar_of_ne hnot_abs] at hf₁
        simp only [HLLCEnv.lookup?_set, ↓reduceIte] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
      · simp only [HLLCEnv.lookup?_set_ne (mt backVar_inj.mp hb),
                   HLLCEnv.lookup?_bindValSymsEnv_backVar, hback_ne B.absId hb] at hf₀
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

theorem endMutBorrow_comm_reborrowSharedLoan
    {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hstep : IsZeroOrOneEndMutBorrowEnv
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  let S_r := S_l.stepTo (Ω₃.pushAbs A)
    ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_l, h_b, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval
      hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · have hS_r : S_r.WF := (StateRelEnv.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval
      hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
    dsimp only [EnvState.lookup, EnvState.stepTo, A] at hloan hbor hupd₁ happly_r
    have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
    have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShrRes.preserves_freshAbsId hrew hfreshAbs₁
    have hfreshAbs₃ : Ω₃.FreshAbsId absId := RewriteBorrowShrList.preserves_freshAbsId_priv hrewSplits hfreshAbs₂
    have hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false := by
      intro idx v₀ hget
      have hmem : v₀ ∈ A.vals := List.mem_of_getElem? hget
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · simp only [Val.containsLoanMut, SharedReborrowVal.containsLoanMut_keep hpart ℓ]
    have hne_abs_l : h_l.absId? ≠ some A.absId := lookup_loanMut_pushAbs_ne hloan hfreshAbs₃ hnoA
    have hne_abs_b : h_b.absId? ≠ some A.absId := by
      have hnone : h_b.absId? = none := Hole.absId?_eq_none_of_insideAbs_false hnotInAbs
      rw [hnone]
      intro h; cases h
    have hlook_b_3 : Ω₃.lookup h_b = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_b, hbor]
    have hlook_l_3 : Ω₃.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_l, hloan]
    rw [State.update_pushAbs_of_absId?_ne Ω₃ A (.bot (.refMut 0 v_r.ty)) hne_abs_b] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_mid, hupd₁_3, rfl⟩
    rw [State.update_pushAbs_of_absId?_ne Ω₁_mid A v_r hne_abs_l] at hupd₂
    rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'₃, hupd₂_3, rfl⟩
    have huniq_l_3 : h_l.UniqueAbsIn Ω₃ := Hole.uniqueAbsIn_of_pushAbs huniq_loan
    have hstep₃ : IsEndMutBorrowStep h_l ℓ τ v_r Ω₃ Ω'₃ :=
      ⟨h_b, v_r, Ω₁_mid, hlook_l_3, hlook_b_3, hnotInBor, hnotInAbs, hvalid, hupd₁_3, hupd₂_3, hsize_r, hplain_abs, huniq_l_3,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), fun _ => rfl⟩
    obtain ⟨Ω'₂, hstep₂, hrewSplits'⟩ := endMutBorrow_comm_rewriteBorrowShrList hrewSplits hstep₃
    have hex₁ : ∃ Ω'₁, IsEndMutBorrowStep h_l ℓ τ v_r Ω₁ Ω'₁ ∧
        RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
        (Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) := by
      rcases hnoMut with rfl | hfresh_imp
      · exact ⟨Ω'₂, hstep₂, .refl Ω'₂, Or.inl rfl⟩
      · obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endMutBorrow_comm_rewriteBorrowShrRes hrew hstep₂
        refine ⟨Ω'₁, hstep₁, hrew', Or.inr fun hn' => ?_⟩
        have hstep₂_copy := hstep₂
        rcases hstep₂ with ⟨h_b₂, v₂_r, Ω₁_mid₂,
          hlook_l_2, hlook_b_2, _, hnotInAbs₂, hvalid₂, hupd₁_2, hupd₂_2, _, _, huniq_l_2, _, _⟩
        have huniq_b_2 : h_b₂.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs₂
        have hdisj_l_b : h_l.Disjoint h_b₂ := disjoint_loan_bor_of_endMutBorrow hlook_l_2 hlook_b_2 hvalid₂
        obtain ⟨Ω_mid', hupd₁', _⟩ := State.update_lookup_self hlook_l_2 v₂_r
        obtain ⟨Ω_end', hc₁', hc₂'⟩ := State.update_comm_of_disjoint hdisj_l_b.symm hupd₁_2 hupd₁'
        rw [hupd₂_2] at hc₁'; injection hc₁' with he; subst he
        have hbs_iff := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countBorrowShrRes ℓ₀)
          hdisj_l_b hlook_b_2 hlook_l_2 hupd₁' hc₂' huniq_b_2 huniq_l_2
          rfl rfl (by simp [Val.countBorrowShrRes])
        rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hbs_iff
        exact endMutBorrow_preserves_freshLoan hstep₂_copy (hfresh_imp (hbs_iff.mp hn'))
    obtain ⟨Ω'₁, hstep₁, hrew', hnoMut'⟩ := hex₁
    rcases hstep₁ with ⟨h_b₁, v₁_r, Ω₁_mid₁,
      hloan₁, hbor₁, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_1, hupd₂_1, hsize₁, hplain_abs₁, huniq_loan₁, hty₁, hv₁_eq⟩
    have hnoLoanShr_mid : ¬ Ω₁_mid₁.containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_of_update_any hupd₁_1 hnoLoanShr rfl
    have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_of_update_any hupd₂_1 hnoLoanShr_mid (Val.containsLoanShr_of_canEndMutBor hvalid₁ ℓ₀)
    have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
    have hdisj_bor : h_loan.Disjoint h_b₁ := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hbor₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hins := Hole.insideBorrowedValue_step_loanShr_append h_loan vh'
          rw [← Hole.append_prepend, ← heq, hnotInBor₁] at hins
          cases hins
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hlook_loan_1
          rw [heq, State.lookup_append hbor₁, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hv_look : v₁_r.lookup vh' = some (.loanShr ℓ₁ v_fresh) := by simpa [Val.lookup] using hl
          have hc := Val.canEndMutBor_of_lookup hvalid₁ hv_look
          simp [Val.canEndMutBor] at hc
    have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
    have hdisj_loan : h_loan.Disjoint h_l := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hloan₁; cases hloan₁
        · have hl := hloan₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hno := SharedReborrowVal.containsLoanMut_fresh hpart ℓ
          have hcon := Val.containsLoanMut_false_of_lookup hl hno
          simp only [Val.containsLoanMut, beq_self_eq_true] at hcon
          cases hcon
      · exact hdisj.symm
    have hdisj_l₁_b₁ : h_l.Disjoint h_b₁ := disjoint_loan_bor_of_endMutBorrow hloan₁ hbor₁ hvalid₁
    have hbor_l : Ω_l.lookup h_b₁ = some (.borrowMut ℓ v₁_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor₁]
    have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_loan hupd, hloan₁]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v₁_r.ty))
    obtain ⟨Ω₁_mid'₁, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_l₁_b₁.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v₁_r
    obtain ⟨Ω'_target, hc₃, hc₄⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂_1] at hc₃; injection hc₃ with heq₂; subst heq₂
    have huniq_loan_l : h_l.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan₁
    have hty_l : EqUpToRegions (stateValTy Ω_l v₁_r) τ :=
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty₁)
    have hstep_l : IsEndMutBorrowStep h_l ℓ τ v_r Ω_l Ω'_l :=
      ⟨h_b₁, v₁_r, Ω₁_l, hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l, hty_l, hv₁_eq⟩
    have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l]; exact hlook
    have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
      hpart.mono_freshSym (fun _ hf => endMutBorrow_preserves_freshSym hstep_l hf)
    have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
      endMutBorrow_preserves_freshLoan hstep_l hfreshLoan
    have hfreshAbs' : Ω'_l.FreshAbsId absId :=
      endMutBorrow_preserves_freshAbsId hstep_l hfreshAbs
    have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
      fun p hp => endMutBorrow_preserves_freshLoan hstep_l (hfreshSplits p hp)
    have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
    have hlook_step_bor : Ω_l.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
      simp [State.lookup, hbor_l]
    have hvr_no_bm : ∀ ℓ' ∈ v.allLoansShr, v₁_r.containsBorrowMut ℓ' = Bool.false := by
      intro ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hbor_c : Ω_c.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
        rw [State.lookup_of_update_disjoint (hdisj_bor.step_right .borrowMut) hupd_c, hlook_step_bor]
      exact Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hbor_c hno.2.2
    have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
      intro Ω'_c hupd_c' ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      obtain ⟨Ω_c1, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hupd₁_l
      obtain ⟨Ω_c2, hc3, hc4⟩ := State.update_comm_of_disjoint hdisj_loan hc2 hupd₂_l
      rw [hupd_c'] at hc4; injection hc4 with e; subst e
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hno1 := not_contains_of_update_bot hc1 hno
      exact not_contains_of_update_canEndMutBor hc3 hvalid₁ (hvr_no_bm ℓ' hmem) hno1
    obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_l τ hbor_l
    have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .inr ⟨Ω₁_l, Ω'_l, h_l, h_b₁, ℓ, τ, v₁_r, ρ'_l,
        hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, happly_l,
        hsize₁, hplain_abs₁, huniq_loan_l, hty_l, rfl⟩
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    obtain ⟨hv_v, rfl, heval'⟩ := endMutBorrow_evalHoleOrVal_loanShr hS_l hS'_l hstep_l hlook huniq
      hlook'_loan heval happly_l.lookup?_symVar
    have hstep_sl : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
        ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'₃.pushAbs A)
          ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
      .reborrowSharedLoan hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₄ hnoLoanShr' hrew' heval'
        hnoMut' hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
    have hpart_nil := hpart.activeLoansMut_eq_nil
    have hback_ne : ∀ b, b ≠ absId → ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
      intro b hne_b
      by_cases hb : ∃ idx, h_l.root = .abs b idx
      · obtain ⟨idx, hr⟩ := hb
        have hin : h_l.insideAbs = Bool.true := Hole.insideAbs_eq_true_of_root_abs hr
        have hlm₀ : SameFindAbsLoansMut S_l.Ω S_r.Ω b :=
          SameFindAbsLoansMut.trans
            (SameFindAbsLoansMut.of_update hlook hupd
              (by simp [Val.activeLoansMut, hpart_nil.1, hpart_nil.2.2.2.2.1])
              (by simp [Val.activeLoansMutTyped, hpart_nil.2.1, hpart_nil.2.2.2.2.2]) b)
            (SameFindAbsLoansMut.trans (hrew.findAbs?_loansMut b)
              (SameFindAbsLoansMut.trans (hrewSplits.findAbs?_loansMut b)
                (SameFindAbsLoansMut.pushAbs_ne Ω₃ A hne_b)))
        have hlm' : SameFindAbsLoansMut Ω'_l (Ω'₃.pushAbs A) b :=
          SameFindAbsLoansMut.trans
            (SameFindAbsLoansMut.of_update hlook'_loan hc₄
              (by simp [Val.activeLoansMut, hpart_nil.1, hpart_nil.2.2.2.2.1])
              (by simp [Val.activeLoansMutTyped, hpart_nil.2.1, hpart_nil.2.2.2.2.2]) b)
            (SameFindAbsLoansMut.trans (hrew'.findAbs?_loansMut b)
              (SameFindAbsLoansMut.trans (hrewSplits'.findAbs?_loansMut b)
                (SameFindAbsLoansMut.pushAbs_ne Ω'₃ A hne_b)))
        exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs₁
          happly_l happly_r hr hr (hv₁_eq hin)
          (Val.hasPlainTy_iff.mp (hplain_abs hin)).1
          (fun σ hc => by
            have hvf_no : v_fresh.containsSym σ = Bool.false := by
              cases hvf : v_fresh.containsSym σ with
              | false => rfl
              | true =>
                have hfs := hpart.freshSym_of_containsSym_fresh hvf
                have hc' := hfs.containsSym_false_of_lookup hlook_step_bor
                rw [hv₁_eq hin, hc] at hc'; cases hc'
            dsimp [S_r, bindValSymsOptEnv]
            rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId),
                lookup?_bindValSymsEnv_symVar_of_not_containsSym v_fresh hv_v S_l.ρ hvf_no])
          (by
            dsimp [S_r, bindValSymsOptEnv]
            rw [HLLCEnv.lookup?_set_ne (mt backVar_inj.mp hne_b),
                HLLCEnv.lookup?_bindValSymsEnv_backVar])
          hlm₀.1 hlm'.1 (fun _ _ h₁ h₂ => (hlm₀.2 _ _ h₁ h₂).2) hlm'.2
      · rw [happly_l.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩),
            happly_r.lookup?_backVar_of_ne (fun idx h => hb ⟨idx, h⟩)]
        dsimp [S_r, bindValSymsOptEnv]
        rw [HLLCEnv.lookup?_set_ne (mt backVar_inj.mp hne_b),
            HLLCEnv.lookup?_bindValSymsEnv_backVar]
    refine ⟨_, hs_l, hstep_sl.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
      (hstep_sl.preserves_wf hS'_l) hS'_r (fun σ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
    · dsimp [EnvState.stepTo, S_r, bindValSymsOptEnv]
      rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId), happly_r.lookup?_symVar,
          HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId)]
      exact lookup?_bindValSymsEnv_symVar_congr v_fresh hv_v happly_l.lookup?_symVar σ
    · dsimp [EnvState.stepTo, S_r, bindValSymsOptEnv] at hf₀ hf₁
      by_cases hb : B.absId = absId
      · subst hb
        have hnot_abs : ∀ idx, h_l.root ≠ .abs B.absId idx := fun idx hr =>
          hne_abs_l ((Hole.absId?_eq_root_absId? h_l).trans (by rw [hr]; rfl))
        rw [happly_r.lookup?_backVar_of_ne hnot_abs] at hf₁
        simp only [HLLCEnv.lookup?_set, ↓reduceIte] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
      · simp only [HLLCEnv.lookup?_set_ne (mt backVar_inj.mp hb),
                   HLLCEnv.lookup?_bindValSymsEnv_backVar, hback_ne B.absId hb] at hf₀
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

theorem Hole.insideAbs_eq_of_isPrefixOf {h₁ h₂ : Hole} (h : h₁.IsPrefixOf h₂) :
    h₁.insideAbs = h₂.insideAbs := by
  induction h₂ with
  | id _ => cases h; rfl
  | abs _ _ => cases h; rfl
  | step h₂ δ ih =>
    rcases h with rfl | hpre
    · rfl
    · exact (ih hpre).trans (by rfl)

theorem Hole.Disjoint.of_insideAbs_neq {h₁ h₂ : Hole} (h₁_abs : h₁.insideAbs = Bool.true) (h₂_abs : h₂.insideAbs = Bool.false) :
    h₁.Disjoint h₂ := by
  constructor
  · intro hpre
    have heq := Hole.insideAbs_eq_of_isPrefixOf hpre
    rw [h₁_abs, h₂_abs] at heq
    contradiction
  · intro hpre
    have heq := Hole.insideAbs_eq_of_isPrefixOf hpre
    rw [h₁_abs, h₂_abs] at heq
    contradiction

private theorem Hole.absId?_eq_some_iff {h : Hole} {b : AbsId} :
    h.absId? = some b ↔ ∃ idx, h.root = .abs b idx := by
  rw [Hole.absId?_eq_root_absId?]
  cases h.root <;> simp [HoleRoot.absId?, eq_comm]

/-! ## Pure Closed Evaluation Helpers (`PureEvalVal`) for `ClosureEquiv` -/

private def PureEvalVal (e : HLLC.Expr) (v : HLLC.Val) : Prop :=
  ∃ n, HLLC.StepEval [] n e (.val v)

private theorem evalPureHLLC_some_iff {e : HLLC.Expr} {v : HLLC.Val} :
    EvalPureHLLC e (some v) ↔ PureEvalVal e v := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => .val h⟩
  cases h with | val hs => exact ⟨_, hs⟩

private theorem evalPureHLLC_none_iff {e : HLLC.Expr} :
    EvalPureHLLC e none ↔ ∀ v, ¬ PureEvalVal e v := by
  refine ⟨fun h v ⟨n, hs⟩ => ?_, fun h => .fail fun n v hs => h v ⟨n, hs⟩⟩
  cases h with | fail hn => exact hn n v hs

private theorem ClosureEquiv.of_pureEvalVal_app_iff {f₁ f₂ : HLLC.Val}
    (h : ∀ arg v, PureEvalVal (.app (.val f₁) (.val arg)) v ↔
                  PureEvalVal (.app (.val f₂) (.val arg)) v) :
    ClosureEquiv f₁ f₂ := by
  intro arg out
  cases out with
  | some v => simp [evalPureHLLC_some_iff, h arg v]
  | none => simp [evalPureHLLC_none_iff, h arg]

@[simp] private theorem pureEvalVal_val {w v : HLLC.Val} :
    PureEvalVal (.val w) v ↔ w = v :=
  ⟨fun ⟨_, hs⟩ => by cases hs; rfl, fun h => h ▸ ⟨1, .val 0 w⟩⟩

@[simp] private theorem pureEvalVal_panic {v : HLLC.Val} :
    PureEvalVal .panic v ↔ False := by
  refine ⟨?_, False.elim⟩
  rintro ⟨_, hs⟩; cases hs

private theorem pureEvalVal_app_lam_val {x : Var} {b : HLLC.Expr} {arg v : HLLC.Val} :
    PureEvalVal (.app (.val (.lam x b)) (.val arg)) v ↔ PureEvalVal (b.subst x arg) v := by
  refine ⟨?_, fun ⟨n, hb⟩ => ⟨n + 1, .appVal (.val n _) (.val n _) hb⟩⟩
  rintro ⟨_, hs⟩
  cases hs with
  | appVal hf ha hb => cases hf; cases ha; exact ⟨_, hb⟩
  | appAbortFn _ ha | appAbortArg _ _ ha => cases ha

private theorem ClosureEquiv.of_lam_subst_iff {x₁ x₂ : Var} {b₁ b₂ : HLLC.Expr}
    (h : ∀ arg v, PureEvalVal (b₁.subst x₁ arg) v ↔ PureEvalVal (b₂.subst x₂ arg) v) :
    ClosureEquiv (.lam x₁ b₁) (.lam x₂ b₂) :=
  ClosureEquiv.of_pureEvalVal_app_iff fun arg v => by
    rw [pureEvalVal_app_lam_val, pureEvalVal_app_lam_val]; exact h arg v

private theorem lift_two_fuels {e₁ e₂ : HLLC.Expr} {v₁ v₂ : HLLC.Val}
    (h₁ : PureEvalVal e₁ v₁) (h₂ : PureEvalVal e₂ v₂) :
    ∃ m, HLLC.StepEval [] (m + 1) e₁ (.val v₁) ∧ HLLC.StepEval [] (m + 1) e₂ (.val v₂) := by
  obtain ⟨n₁, hs₁⟩ := h₁; obtain ⟨n₂, hs₂⟩ := h₂
  exact ⟨max n₁ n₂, hs₁.mono_fuel (by omega) nofun, hs₂.mono_fuel (by omega) nofun⟩

private theorem pureEvalVal_letIn {x : Var} {e₁ e₂ : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.letIn x e₁ e₂) v ↔ ∃ v₁, PureEvalVal e₁ v₁ ∧ PureEvalVal (e₂.subst x v₁) v := by
  refine ⟨?_, fun ⟨_, h₁, h₂⟩ => let ⟨m, hm₁, hm₂⟩ := lift_two_fuels h₁ h₂; ⟨m + 1, .letVal hm₁ hm₂⟩⟩
  rintro ⟨_, hs⟩
  cases hs with
  | letVal h₁ h₂ => exact ⟨_, ⟨_, h₁⟩, ⟨_, h₂⟩⟩
  | letAbort _ ha => cases ha

private theorem pureEvalVal_pair {e₀ e₁ : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.pair e₀ e₁) v ↔ ∃ v₀ v₁, v = .pair v₀ v₁ ∧ PureEvalVal e₀ v₀ ∧ PureEvalVal e₁ v₁ := by
  constructor
  · rintro ⟨_, hs⟩
    generalize hres : HLLC.Result.val v = res at hs
    cases hs with
    | pairVal h₀ h₁ => injection hres with hv; exact ⟨_, _, hv, ⟨_, h₀⟩, ⟨_, h₁⟩⟩
    | zero => cases hres
    | pairAbortLeft _ ha | pairAbortRight _ _ ha => subst hres; cases ha
  · rintro ⟨_, _, rfl, h₀, h₁⟩
    obtain ⟨m, hm₀, hm₁⟩ := lift_two_fuels h₀ h₁
    exact ⟨m + 1, .pairVal hm₀ hm₁⟩

private theorem pureEvalVal_fst {e : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.fst e) v ↔ ∃ v₁, PureEvalVal e (.pair v v₁) := by
  refine ⟨?_, fun ⟨_, n, h⟩ => ⟨n + 1, .fstVal (h.mono_fuel (by omega) nofun)⟩⟩
  rintro ⟨_, hs⟩; cases hs with | fstVal h => exact ⟨_, _, h⟩ | fstAbort _ ha => cases ha

private theorem pureEvalVal_snd {e : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.snd e) v ↔ ∃ v₀, PureEvalVal e (.pair v₀ v) := by
  refine ⟨?_, fun ⟨_, n, h⟩ => ⟨n + 1, .sndVal (h.mono_fuel (by omega) nofun)⟩⟩
  rintro ⟨_, hs⟩; cases hs with | sndVal h => exact ⟨_, _, h⟩ | sndAbort _ ha => cases ha

private theorem pureEvalVal_inl {e : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.inl e) v ↔ ∃ v₀, v = .inl v₀ ∧ PureEvalVal e v₀ := by
  constructor
  · rintro ⟨_, hs⟩
    generalize hres : HLLC.Result.val v = res at hs
    cases hs with
    | inlVal h => injection hres with hv; exact ⟨_, hv, _, h⟩
    | zero => cases hres
    | inlAbort _ ha => subst hres; cases ha
  · rintro ⟨_, rfl, n, h⟩
    exact ⟨n + 1, .inlVal (h.mono_fuel (by omega) nofun)⟩

private theorem pureEvalVal_inr {e : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.inr e) v ↔ ∃ v₀, v = .inr v₀ ∧ PureEvalVal e v₀ := by
  constructor
  · rintro ⟨_, hs⟩
    generalize hres : HLLC.Result.val v = res at hs
    cases hs with
    | inrVal h => injection hres with hv; exact ⟨_, hv, _, h⟩
    | zero => cases hres
    | inrAbort _ ha => subst hres; cases ha
  · rintro ⟨_, rfl, n, h⟩
    exact ⟨n + 1, .inrVal (h.mono_fuel (by omega) nofun)⟩

private theorem pureEvalVal_matchSum {e : HLLC.Expr} {x₀ : Var} {e₀ : HLLC.Expr}
    {x₁ : Var} {e₁ : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.matchSum e x₀ e₀ x₁ e₁) v ↔
      (∃ w, PureEvalVal e (.inl w) ∧ PureEvalVal (e₀.subst x₀ w) v) ∨
      (∃ w, PureEvalVal e (.inr w) ∧ PureEvalVal (e₁.subst x₁ w) v) := by
  constructor
  · rintro ⟨_, hs⟩
    cases hs with
    | matchInl he hb => exact .inl ⟨_, ⟨_, he⟩, ⟨_, hb⟩⟩
    | matchInr he hb => exact .inr ⟨_, ⟨_, he⟩, ⟨_, hb⟩⟩
    | matchAbort _ ha => cases ha
  · rintro (⟨_, he, hb⟩ | ⟨_, he, hb⟩)
    · obtain ⟨m, hm₁, hm₂⟩ := lift_two_fuels he hb; exact ⟨m + 1, .matchInl hm₁ hm₂⟩
    · obtain ⟨m, hm₁, hm₂⟩ := lift_two_fuels he hb; exact ⟨m + 1, .matchInr hm₁ hm₂⟩

private theorem pureEvalVal_app_val {f : HLLC.Val} {ea : HLLC.Expr} {v : HLLC.Val} :
    PureEvalVal (.app (.val f) ea) v ↔
      ∃ va, PureEvalVal ea va ∧ PureEvalVal (.app (.val f) (.val va)) v := by
  constructor
  · rintro ⟨_, hs⟩
    cases hs with
    | appVal hf ha hb =>
      cases hf
      exact ⟨_, ⟨_, ha⟩, ⟨_ + 1, .appVal (.val _ _) (.val _ _) hb⟩⟩
    | appAbortFn _ ha | appAbortArg _ _ ha => cases ha
  · rintro ⟨va, ⟨n₁, ha⟩, ⟨_, happ⟩⟩
    cases happ with
    | @appVal m₂ _ _ _ _ _ _ hf ha' hb =>
      cases hf; cases ha'
      let k := max n₁ (m₂ + 1)
      exact ⟨k + 1, .appVal (.val k _) (ha.mono_fuel (by omega) nofun) (hb.mono_fuel (by omega) nofun)⟩
    | appAbortFn _ h | appAbortArg _ _ h => cases h

mutual
private theorem hllc_subst_comm {x y : Var} (hne : x ≠ y) (u w : HLLC.Val) :
    ∀ (e : HLLC.Expr), (e.subst x u).subst y w = (e.subst y w).subst x u
  | .val _ | .panic => rfl
  | .var z => by
    simp only [HLLC.Expr.subst]
    by_cases hx : (z == x) = Bool.true
    · have hy : (z == y) = Bool.false := beq_false_of_ne (fun h => hne ((eq_of_beq hx).symm.trans h))
      simp [hx, hy, HLLC.Expr.subst]
    · by_cases hy : (z == y) = Bool.true <;> simp [hx, hy, HLLC.Expr.subst]
  | .unop op e => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w e]
  | .binop op a b => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w a, hllc_subst_comm hne u w b]
  | .pair a b => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w a, hllc_subst_comm hne u w b]
  | .fst e => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w e]
  | .snd e => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w e]
  | .inl e => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w e]
  | .inr e => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w e]
  | .matchSum e x₀ e₀ x₁ e₁ => by
    simp only [HLLC.Expr.subst, hllc_subst_comm hne u w e]
    congr 1 <;> (split <;> split <;> first | rfl | exact hllc_subst_comm hne u w _)
  | .ite a b c => by
    simp [HLLC.Expr.subst, hllc_subst_comm hne u w a, hllc_subst_comm hne u w b, hllc_subst_comm hne u w c]
  | .letIn z a b => by
    simp only [HLLC.Expr.subst, hllc_subst_comm hne u w a]
    congr 1; split <;> split <;> first | rfl | exact hllc_subst_comm hne u w b
  | .lam z b => by
    simp only [HLLC.Expr.subst]; congr 1
    split <;> split <;> first | rfl | exact hllc_subst_comm hne u w b
  | .app a b => by simp [HLLC.Expr.subst, hllc_subst_comm hne u w a, hllc_subst_comm hne u w b]
  | .call fn args => by simp [HLLC.Expr.subst, hllc_substList_comm hne u w args]
  | .loop a z b => by
    simp only [HLLC.Expr.subst, hllc_subst_comm hne u w a]; congr 1
    split <;> split <;> first | rfl | exact hllc_subst_comm hne u w b

private theorem hllc_substList_comm {x y : Var} (hne : x ≠ y) (u w : HLLC.Val) :
    ∀ (es : List HLLC.Expr),
      HLLC.Expr.substList y w (HLLC.Expr.substList x u es) =
      HLLC.Expr.substList x u (HLLC.Expr.substList y w es)
  | [] => rfl
  | e :: es => by simp [HLLC.Expr.substList, hllc_subst_comm hne u w e, hllc_substList_comm hne u w es]
end

private theorem HLLCEnv.erase_eq_self_of_lookup?_none {σ : HLLCEnv} {x : Var}
    (hn : σ.lookup? x = none) : σ.erase x = σ := by
  induction σ with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLCEnv.lookup?] at hn
    by_cases hkx : k = x
    · simp [hkx] at hn
    · simp [HLLCEnv.erase, hkx, ih (by simpa [hkx] using hn)]

private theorem subst_substMany_erase (e : HLLC.Expr) (σ : HLLCEnv) (x : Var) (v : HLLC.Val) :
    (e.substMany (σ.erase x)).subst x v = e.substMany (σ.set x v) := by
  suffices h : ∀ (ρ : HLLCEnv) (a : HLLC.Expr), (∀ p ∈ ρ, p.1 ≠ x) →
      (a.substMany ρ).subst x v = (a.subst x v).substMany ρ from
    h (σ.erase x) e fun p hp => by
      induction σ with
      | nil => cases hp
      | cons q tl ih =>
        simp only [HLLCEnv.erase] at hp
        split at hp
        · exact ih hp
        · rcases List.mem_cons.mp hp with rfl | hm
          · assumption
          · exact ih hm
  intro ρ
  induction ρ with
  | nil => intros; rfl
  | cons p tl ih =>
    intro a hall
    change ((a.subst p.1 p.2).substMany tl).subst x v = ((a.subst x v).subst p.1 p.2).substMany tl
    rw [ih _ (fun q hq => hall q (.tail _ hq)), hllc_subst_comm (hall p (.head _)) p.2 v a]

private theorem subst_substMany_of_lookup?_none {e : HLLC.Expr} {σ : HLLCEnv} {x : Var}
    (hn : σ.lookup? x = none) (v : HLLC.Val) :
    (e.substMany σ).subst x v = e.substMany (σ.set x v) := by
  have h := subst_substMany_erase e σ x v
  rwa [HLLCEnv.erase_eq_self_of_lookup?_none hn] at h

private theorem SubstOn.mono {P Q : Var → Prop} {e : HLLC.Expr}
    (himp : ∀ y, P y → Q y) (h : HLLC.Expr.SubstOn P e) : HLLC.Expr.SubstOn Q e :=
  fun ρ₁ ρ₂ hq => h ρ₁ ρ₂ fun y hy => hq y (himp y hy)

private theorem SubstOn.letIn_bind {P : Var → Prop} {x : Var} {e₁ e₂ : HLLC.Expr}
    (h₁ : HLLC.Expr.SubstOn P e₁) (h₂ : HLLC.Expr.SubstOn (fun y => P y ∨ y = x) e₂) :
    HLLC.Expr.SubstOn P (.letIn x e₁ e₂) := fun ρ₁ ρ₂ h => by
  rw [HLLC.Expr.substMany_letIn, HLLC.Expr.substMany_letIn, h₁ ρ₁ ρ₂ h,
      h₂ (ρ₁.erase x) (ρ₂.erase x) (fun y hy => by
        rcases hy with hp | rfl
        · simp [h y hp]
        · simp)]

private theorem SubstOn.letTuple_precise :
    ∀ {P : Var → Prop} {xs : List Var} {e_tup body : HLLC.Expr} (tmpBase : Nat),
      HLLC.Expr.SubstOn P e_tup →
      HLLC.Expr.SubstOn (fun y => P y ∨ y ∈ xs) body →
      HLLC.Expr.SubstOn P (letTuple xs e_tup body tmpBase)
  | _, [], _, _, _, he, hb =>
    SubstOn.letIn_bind he (SubstOn.mono (fun _ hy => .inl (hy.resolve_right List.not_mem_nil)) hb)
  | _, [x], _, _, _, he, hb =>
    SubstOn.letIn_bind he (SubstOn.mono (fun _ hy => by
      rcases hy with hp | hm
      · exact .inl hp
      · simp only [List.mem_singleton] at hm; exact .inr hm) hb)
  | P, x :: x' :: rest, _, _, tmpBase, he, hb =>
    SubstOn.letIn_bind he <|
      SubstOn.letIn_bind
        (fun ρ₁ ρ₂ h => by simp [HLLC.Expr.substMany_fst, HLLC.Expr.substMany_var, h _ (.inr rfl)]) <|
        SubstOn.letTuple_precise (tmpBase + 1)
          (fun ρ₁ ρ₂ h => by simp [HLLC.Expr.substMany_snd, HLLC.Expr.substMany_var, h _ (.inl (.inr rfl))])
          (SubstOn.mono (fun _ hy => by
            rcases hy with hp | hm
            · exact .inl (.inl (.inl hp))
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact .inl (.inr rfl)
              · exact .inr hm') hb)

private theorem mkTupleVal_inj_of_length_eq :
    ∀ {vs₁ vs₂ : List HLLC.Val}, vs₁.length = vs₂.length →
      mkTupleVal vs₁ = mkTupleVal vs₂ → vs₁ = vs₂
  | [], [], _, _ => rfl
  | [_], [_], _, h => congrArg (· :: []) h
  | _ :: _ :: _, _ :: _ :: _, hlen, h => by
    simp only [mkTupleVal, HLLC.Val.pair.injEq] at h
    rw [h.1, mkTupleVal_inj_of_length_eq (Nat.succ.inj hlen) h.2]

private theorem pureEvalVal_mkTupleExpr_vals :
    ∀ (ws : List HLLC.Val) (u : HLLC.Val),
      PureEvalVal (mkTupleExpr (ws.map HLLC.Expr.val)) u ↔ u = mkTupleVal ws
  | [], _ => pureEvalVal_val.trans eq_comm
  | [_], _ => pureEvalVal_val.trans eq_comm
  | w :: w' :: rest, u => by
    change PureEvalVal (.pair (.val w) (mkTupleExpr ((w' :: rest).map HLLC.Expr.val))) u ↔
      u = .pair w (mkTupleVal (w' :: rest))
    simp only [pureEvalVal_pair, pureEvalVal_val, pureEvalVal_mkTupleExpr_vals (w' :: rest)]
    exact ⟨fun ⟨_, _, h, rfl, rfl⟩ => h, fun h => ⟨w, mkTupleVal (w' :: rest), h, rfl, rfl⟩⟩

private theorem pureEvalVal_letIn_substMany {y : Var} {a b : HLLC.Expr} {σ : HLLCEnv} {v : HLLC.Val} :
    PureEvalVal ((HLLC.Expr.letIn y a b).substMany σ) v ↔
      ∃ u, PureEvalVal (a.substMany σ) u ∧ PureEvalVal (b.substMany (σ.set y u)) v := by
  rw [HLLC.Expr.substMany_letIn, pureEvalVal_letIn]
  simp only [subst_substMany_erase]

private def UnpacksTuple (k : Nat) (w : HLLC.Val) (vs : List HLLC.Val) : Prop :=
  vs.length = k ∧ (k ≠ 0 → w = mkTupleVal vs)

private theorem unpacksTuple_mkTupleVal (ws vs : List HLLC.Val) :
    UnpacksTuple ws.length (mkTupleVal ws) vs ↔ vs = ws := by
  unfold UnpacksTuple
  refine ⟨fun ⟨hlen, hk⟩ => ?_, fun h => h ▸ ⟨rfl, fun _ => rfl⟩⟩
  cases ws with
  | nil => exact List.length_eq_zero_iff.mp hlen
  | cons _ _ => exact (mkTupleVal_inj_of_length_eq hlen.symm (hk (by simp))).symm

private def setVarsEnv (σ : HLLCEnv) : List Var → List HLLC.Val → HLLCEnv
  | x :: xs, v :: vs => setVarsEnv (σ.set x v) xs vs
  | _, _ => σ

private theorem setVarsEnv_lookup?_congr {σ₁ σ₂ : HLLCEnv} :
    ∀ (xs : List Var) (vs : List HLLC.Val) {y : Var},
      σ₁.lookup? y = σ₂.lookup? y →
      (setVarsEnv σ₁ xs vs).lookup? y = (setVarsEnv σ₂ xs vs).lookup? y
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | x :: xs, v :: vs, y, h =>
    setVarsEnv_lookup?_congr xs vs (by by_cases hy : y = x <;> simp [hy, h])

private theorem lookup?_setVarsEnv_of_not_mem (σ : HLLCEnv) :
    ∀ (xs : List Var) (vs : List HLLC.Val) {y : Var},
      y ∉ xs → (setVarsEnv σ xs vs).lookup? y = σ.lookup? y
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, v :: vs, _, hy => by
    simp only [List.mem_cons, not_or] at hy
    simp [setVarsEnv, lookup?_setVarsEnv_of_not_mem _ xs vs hy.2, hy.1]

private theorem lookup?_setVarsEnv_zip :
    ∀ (xs : List Var) (vs : List HLLC.Val) (σ : HLLCEnv),
      xs.Nodup → xs.length = vs.length →
      ∀ {x : Var} {v : HLLC.Val}, (x, v) ∈ xs.zip vs → (setVarsEnv σ xs vs).lookup? x = some v
  | [], [], _, _, _, _, _, h => by cases h
  | x₀ :: xs, v₀ :: vs, σ, hnd, hlen, _, _, hmem => by
    simp only [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hhd | htl
    · rcases Prod.mk.inj hhd with ⟨rfl, rfl⟩
      rw [setVarsEnv, lookup?_setVarsEnv_of_not_mem _ xs vs hnd.1, HLLCEnv.lookup?_set]
      simp
    · exact lookup?_setVarsEnv_zip xs vs (σ.set x₀ v₀) hnd.2 (Nat.succ.inj hlen) htl

private theorem pureEvalVal_letTuple_substMany :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) (σ : HLLCEnv) (v : HLLC.Val),
      (∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j) →
      HLLC.Expr.SubstOn (fun z => ∀ j, tmpBase ≤ j → z ≠ tmpVar j) body →
      (PureEvalVal ((letTuple xs e_tup body tmpBase).substMany σ) v ↔
        ∃ w vs, PureEvalVal (e_tup.substMany σ) w ∧ UnpacksTuple xs.length w vs ∧
          PureEvalVal (body.substMany (setVarsEnv σ xs vs)) v)
  | [], e_tup, body, tmpBase, σ, v, _, hbody => by
    simp only [letTuple, pureEvalVal_letIn_substMany]
    have heq (w : HLLC.Val) : body.substMany (σ.set (tmpVar tmpBase) w) = body.substMany σ :=
      hbody _ _ fun z hz => by simp [hz tmpBase (Nat.le_refl _)]
    simp only [heq]
    constructor
    · rintro ⟨w, hw, hb⟩; exact ⟨w, [], hw, ⟨rfl, fun h => absurd rfl h⟩, hb⟩
    · rintro ⟨w, vs, hw, ⟨hlen, _⟩, hb⟩
      cases List.length_eq_zero_iff.mp hlen; exact ⟨w, hw, hb⟩
  | [x], e_tup, body, _, σ, v, _, _ => by
    simp only [letTuple, pureEvalVal_letIn_substMany]
    constructor
    · rintro ⟨w, hw, hb⟩; exact ⟨w, [w], hw, ⟨rfl, fun _ => rfl⟩, hb⟩
    · rintro ⟨w, vs, hw, ⟨hlen, hk⟩, hb⟩
      cases vs with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | nil =>
          have hwu : w = u := hk (by simp)
          subst hwu; exact ⟨w, hw, hb⟩
        | cons _ _ => cases hlen
  | x :: x' :: rest, e_tup, body, tmpBase, σ, v, hxs, hbody => by
    simp only [letTuple, pureEvalVal_letIn_substMany]
    have hxt : x ≠ tmpVar tmpBase := hxs x (.head _) tmpBase (Nat.le_refl _)
    have hxs' : ∀ y ∈ x' :: rest, ∀ j, tmpBase + 1 ≤ j → y ≠ tmpVar j :=
      fun y hy j hj => hxs y (.tail _ hy) j (by omega)
    have hbody' : HLLC.Expr.SubstOn (fun z => ∀ j, tmpBase + 1 ≤ j → z ≠ tmpVar j) body :=
      SubstOn.mono (fun z hz j hj => hz j (by omega)) hbody
    constructor
    · rintro ⟨w, hw, v₀, hv₀, hrest⟩
      have hfst : PureEvalVal (.fst (.val w)) v₀ := by
        simpa [HLLC.Expr.substMany_fst, HLLC.Expr.substMany_var] using hv₀
      obtain ⟨w₁, hw₁⟩ := pureEvalVal_fst.mp hfst
      cases pureEvalVal_val.mp hw₁
      rw [pureEvalVal_letTuple_substMany (x' :: rest) _ _ (tmpBase + 1) _ _ hxs' hbody'] at hrest
      obtain ⟨u_rest, vs_rest, hu_rest, ⟨hlen, hk⟩, hb⟩ := hrest
      have hsnd : PureEvalVal (.snd (.val (.pair v₀ w₁))) u_rest := by
        simpa [HLLC.Expr.substMany_snd, HLLC.Expr.substMany_var, hxt.symm] using hu_rest
      obtain ⟨v₀', hv₀'⟩ := pureEvalVal_snd.mp hsnd
      rcases HLLC.Val.pair.inj (pureEvalVal_val.mp hv₀') with ⟨_, rfl⟩
      have hw₁_eq : w₁ = mkTupleVal vs_rest := hk (by simp)
      have hb_eq : body.substMany (setVarsEnv ((σ.set (tmpVar tmpBase) (.pair v₀ w₁)).set x v₀) (x' :: rest) vs_rest) =
          body.substMany (setVarsEnv (σ.set x v₀) (x' :: rest) vs_rest) :=
        hbody _ _ fun z hz => setVarsEnv_lookup?_congr (x' :: rest) vs_rest (by
          by_cases hzx : z = x <;> simp [hzx, hz tmpBase (Nat.le_refl _)])
      refine ⟨.pair v₀ w₁, v₀ :: vs_rest, hw, ⟨by simp [hlen], fun _ => ?_⟩, hb_eq ▸ hb⟩
      cases vs_rest with
      | nil => simp at hlen
      | cons _ _ => simp [mkTupleVal, hw₁_eq]
    · rintro ⟨w, vs, hw, ⟨hlen, hk⟩, hb⟩
      cases vs with
      | nil => simp at hlen
      | cons v₀ vs_rest =>
        have hlen' : vs_rest.length = (x' :: rest).length := Nat.succ.inj hlen
        have hw_eq : w = .pair v₀ (mkTupleVal vs_rest) := by
          have := hk (by simp)
          cases vs_rest with
          | nil => simp at hlen'
          | cons _ _ => simpa [mkTupleVal] using this
        subst hw_eq
        refine ⟨.pair v₀ (mkTupleVal vs_rest), hw, v₀, ?_, ?_⟩
        · simp [HLLC.Expr.substMany_fst, HLLC.Expr.substMany_var, pureEvalVal_fst, pureEvalVal_val]
        · rw [pureEvalVal_letTuple_substMany (x' :: rest) _ _ (tmpBase + 1) _ _ hxs' hbody']
          have hb_eq : body.substMany (setVarsEnv (σ.set x v₀) (x' :: rest) vs_rest) =
              body.substMany (setVarsEnv ((σ.set (tmpVar tmpBase) (.pair v₀ (mkTupleVal vs_rest))).set x v₀) (x' :: rest) vs_rest) :=
            hbody _ _ fun z hz => setVarsEnv_lookup?_congr (x' :: rest) vs_rest (by
              by_cases hzx : z = x <;> simp [hzx, hz tmpBase (Nat.le_refl _)])
          refine ⟨mkTupleVal vs_rest, vs_rest, ?_, ⟨hlen', fun _ => rfl⟩, hb_eq ▸ hb⟩
          simp [HLLC.Expr.substMany_snd, HLLC.Expr.substMany_var, hxt.symm, pureEvalVal_snd, pureEvalVal_val]

private def lookupLoanVal (vtable : List ((Loan × HLLC.Ty) × HLLC.Val)) (p : Loan × HLLC.Ty) : HLLC.Val :=
  match vtable.findSome? (fun (q, v) => if q == p then some v else none) with
  | some v => v
  | none => defaultValOfHLLCTy p.2

private theorem lookupLoanExpr_substMany :
    ∀ (table : List ((Loan × HLLC.Ty) × HLLC.Expr)) (p : Loan × HLLC.Ty) (σ : HLLCEnv),
      (lookupLoanExpr table p).substMany σ =
        lookupLoanExpr (table.map (fun (q, e) => (q, e.substMany σ))) p
  | [], _, _ => by simp [lookupLoanExpr, HLLC.Expr.substMany_val]
  | (q, e) :: rest, p, σ => by
    unfold lookupLoanExpr
    simp only [List.map_cons, List.findSome?_cons]
    by_cases hqp : q == p
    · simp only [hqp, ↓reduceIte]
    · simp only [hqp]; exact lookupLoanExpr_substMany rest p σ

private theorem lookupLoanExpr_map_val :
    ∀ (vtable : List ((Loan × HLLC.Ty) × HLLC.Val)) (p : Loan × HLLC.Ty),
      lookupLoanExpr (vtable.map (fun (q, v) => (q, HLLC.Expr.val v))) p = .val (lookupLoanVal vtable p)
  | [], _ => rfl
  | (q, v) :: rest, p => by
    unfold lookupLoanExpr lookupLoanVal
    simp only [List.map_cons, List.findSome?_cons]
    by_cases hqp : q == p
    · simp only [hqp, ↓reduceIte]
    · simp only [hqp]; exact lookupLoanExpr_map_val rest p

private theorem zip_map_substMany_eq :
    ∀ (ps : List (Loan × HLLC.Ty)) (xs : List Var) (vs : List HLLC.Val) (σ : HLLCEnv),
      ps.length = xs.length → xs.length = vs.length →
      (∀ x v, (x, v) ∈ xs.zip vs → σ.lookup? x = some v) →
      ((ps.zip xs).map (fun (q, x) => (q, (HLLC.Expr.var x).substMany σ))) =
        (ps.zip vs).map (fun (q, v) => (q, HLLC.Expr.val v))
  | [], [], [], _, _, _, _ => rfl
  | _ :: ps, x :: xs, v :: vs, σ, h₁, h₂, hlook => by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons]
    dsimp only
    rw [HLLC.Expr.substMany_var, hlook x v (.head _)]
    exact congrArg _ (zip_map_substMany_eq ps xs vs σ (Nat.succ.inj h₁) (Nat.succ.inj h₂)
      fun x' v' hm => hlook x' v' (.tail _ hm))

private theorem lookupLoanVarExpr_zip_substMany
    {ps : List (Loan × HLLC.Ty)} {xs : List Var} {vs : List HLLC.Val} {σ : HLLCEnv}
    (h₁ : ps.length = xs.length) (h₂ : xs.length = vs.length)
    (hlook : ∀ x v, (x, v) ∈ xs.zip vs → σ.lookup? x = some v) (q : Loan × HLLC.Ty) :
    (lookupLoanVarExpr (ps.zip xs) q).substMany σ = .val (lookupLoanVal (ps.zip vs) q) := by
  unfold lookupLoanVarExpr
  rw [lookupLoanExpr_substMany, List.map_map]
  change lookupLoanExpr ((ps.zip xs).map (fun (q, x) => (q, (HLLC.Expr.var x).substMany σ))) q = _
  rw [zip_map_substMany_eq ps xs vs σ h₁ h₂ hlook, lookupLoanExpr_map_val]

private theorem lookupLoanVal_of_mem_nodup :
    ∀ {vtable : List ((Loan × HLLC.Ty) × HLLC.Val)} {p : Loan × HLLC.Ty} {v : HLLC.Val},
      (vtable.map Prod.fst).Nodup → (p, v) ∈ vtable → lookupLoanVal vtable p = v
  | [], _, _, _, hm => by cases hm
  | (q, _) :: rest, p, _, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold lookupLoanVal; simp only [List.findSome?_cons]
    rcases List.mem_cons.mp hm with hhd | htl
    · rcases Prod.mk.inj hhd with ⟨rfl, rfl⟩; simp
    · have hqp : (q == p) = Bool.false := beq_false_of_ne fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      simp only [hqp]; exact lookupLoanVal_of_mem_nodup hnd.2 htl

private theorem lookupLoanVal_of_not_mem_fst :
    ∀ (vtable : List ((Loan × HLLC.Ty) × HLLC.Val)) (p : Loan × HLLC.Ty),
      p ∉ vtable.map Prod.fst → lookupLoanVal vtable p = defaultValOfHLLCTy p.2
  | [], _, _ => rfl
  | (q, _) :: rest, p, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hqp : (q == p) = Bool.false := beq_false_of_ne (Ne.symm hnot.1)
    unfold lookupLoanVal; simp only [List.findSome?_cons, hqp]
    exact lookupLoanVal_of_not_mem_fst rest p hnot.2

private theorem lookupLoanVal_congr_of_nodup
    {vt₁ vt₂ : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (hnd₁ : (vt₁.map Prod.fst).Nodup) (hnd₂ : (vt₂.map Prod.fst).Nodup)
    (heq : ∀ q v, (q, v) ∈ vt₁ ↔ (q, v) ∈ vt₂) (p : Loan × HLLC.Ty) :
    lookupLoanVal vt₁ p = lookupLoanVal vt₂ p := by
  by_cases hm : ∃ v, (p, v) ∈ vt₁
  · obtain ⟨v, hv⟩ := hm
    rw [lookupLoanVal_of_mem_nodup hnd₁ hv, lookupLoanVal_of_mem_nodup hnd₂ ((heq p v).mp hv)]
  · have hn₁ : p ∉ vt₁.map Prod.fst := by
      rintro hp; obtain ⟨⟨q, v⟩, hqv, rfl⟩ := List.mem_map.mp hp; exact hm ⟨v, hqv⟩
    have hn₂ : p ∉ vt₂.map Prod.fst := by
      rintro hp; obtain ⟨⟨q, v⟩, hqv, rfl⟩ := List.mem_map.mp hp; exact hm ⟨v, (heq q v).mpr hqv⟩
    rw [lookupLoanVal_of_not_mem_fst vt₁ p hn₁, lookupLoanVal_of_not_mem_fst vt₂ p hn₂]

private theorem lookupLoanVal_append_of_not_mem :
    ∀ (vt₁ vt₂ : List ((Loan × HLLC.Ty) × HLLC.Val)) (p : Loan × HLLC.Ty),
      p ∉ vt₁.map Prod.fst → lookupLoanVal (vt₁ ++ vt₂) p = lookupLoanVal vt₂ p
  | [], _, _, _ => rfl
  | (q, _) :: rest, vt₂, p, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hqp : (q == p) = Bool.false := beq_false_of_ne (Ne.symm hnot.1)
    unfold lookupLoanVal; simp only [List.cons_append, List.findSome?_cons, hqp]
    exact lookupLoanVal_append_of_not_mem rest vt₂ p hnot.2

private theorem nodup_map_range_tmpVar (base : Nat) :
    ∀ (k : Nat), ((List.range k).map (fun i => tmpVar (base + i))).Nodup
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨nodup_map_range_tmpVar base k, by simp, fun _ hx _ hy hxy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_singleton] at hy; subst hy
    have hik : i < k := List.mem_range.mp hi
    have := tmpVar_inj.mp hxy; omega

private theorem mkTupleExpr_substMany :
    ∀ (es : List HLLC.Expr) (σ : HLLCEnv),
      (mkTupleExpr es).substMany σ = mkTupleExpr (es.map (·.substMany σ))
  | [], _ => by simp [mkTupleExpr, HLLC.Expr.substMany_val]
  | [_], _ => rfl
  | e :: e' :: rest, σ => by
    simp [mkTupleExpr, HLLC.Expr.substMany_pair, mkTupleExpr_substMany (e' :: rest) σ]

private theorem activeLoansMutTyped_length :
    ∀ (w : Val), w.activeLoansMutTyped.length = w.activeLoansMut.length
  | .lit _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ | .loanMut _ _ => rfl
  | .left w _ | .right w _ | .borrowMut _ w | .loanShr _ w => activeLoansMutTyped_length w
  | .pair w₀ w₁ => by
    simp [Val.activeLoansMutTyped, Val.activeLoansMut,
      activeLoansMutTyped_length w₀, activeLoansMutTyped_length w₁]

private theorem loansMutTyped_length (A : RegionAbs) :
    A.loansMutTyped.length = A.numLoansMut := by
  unfold RegionAbs.loansMutTyped RegionAbs.numLoansMut RegionAbs.loansMut
  induction A.vals with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, activeLoansMutTyped_length w, ih]

private theorem pureEvalVal_mkReorgEndMutClosureBody_subst
    {absId : AbsId} {A A' : RegionAbs} {ℓ : Loan} {τ : Ty} {hv_v g arg v : HLLC.Val} {ρ : HLLCEnv}
    (hno : ρ.NoTmpVars) (hback : ρ.lookup? (backVar absId) = some g) :
    PureEvalVal (((mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv_v)).substMany ρ).subst (tmpVar 0) arg) v ↔
      ∃ vs, UnpacksTuple A'.loansMutTyped.length arg vs ∧
        PureEvalVal (.app (.val g) (.val (mkTupleVal
          (A.loansMutTyped.map (lookupLoanVal (((ℓ, eraseTySharp τ), hv_v) :: A'.loansMutTyped.zip vs)))))) v := by
  rw [subst_substMany_of_lookup?_none (hno 0) arg]
  unfold mkReorgEndMutClosureBody
  let m' := A'.numLoansMut
  let remVars := (List.range m').map (fun j => tmpVar (1 + j))
  have hrem_ne : ∀ x ∈ remVars, ∀ j, 1 + m' ≤ j → x ≠ tmpVar j := by
    intro x hx j hj hEq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
  have hbody_sub : HLLC.Expr.SubstOn (fun z => ∀ j, 1 + m' ≤ j → z ≠ tmpVar j)
      (.app (.var (backVar absId))
        (mkTupleExpr (A.loansMutTyped.map (lookupLoanExpr
          (((ℓ, eraseTySharp τ), .val hv_v) :: (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, .var x))))))) := by
    intro ρa ρb h
    simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var,
      h (backVar absId) (fun j _ => backVar_ne_tmpVar absId j)]
    congr 1
    refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    refine HLLC.Expr.SubstOn.lookupLoanExpr p fun q e' hm => ?_
    rcases List.mem_cons.mp hm with hhd | htl
    · rcases Prod.mk.inj hhd with ⟨_, rfl⟩; exact fun _ _ _ => by simp
    · obtain ⟨⟨_, x⟩, hqx, hEq⟩ := List.mem_map.mp htl
      rcases Prod.mk.inj hEq with ⟨_, rfl⟩
      exact fun ρc ρd h' => by
        simp [HLLC.Expr.substMany_var, h' x (hrem_ne x (List.of_mem_zip hqx).2)]
  rw [pureEvalVal_letTuple_substMany remVars _ _ (1 + m') _ _ hrem_ne hbody_sub]
  have harg : ∀ (P : HLLC.Val → List HLLC.Val → Prop),
      (∃ w vs, PureEvalVal ((HLLC.Expr.var (tmpVar 0)).substMany (ρ.set (tmpVar 0) arg)) w ∧ P w vs) ↔
        ∃ vs, P arg vs := by
    intro P; simp [HLLC.Expr.substMany_var, pureEvalVal_val]
  rw [harg]
  have hlen_rem : remVars.length = A'.loansMutTyped.length := by
    simp [remVars, m', loansMutTyped_length]
  rw [hlen_rem]
  refine exists_congr fun vs => and_congr_right fun ⟨hlen_vs, _⟩ => ?_
  let σ' := setVarsEnv (ρ.set (tmpVar 0) arg) remVars vs
  have hback' : σ'.lookup? (backVar absId) = some g := by
    have hnot : backVar absId ∉ remVars := by
      intro hm; obtain ⟨i, _, hEq⟩ := List.mem_map.mp hm; exact backVar_ne_tmpVar absId _ hEq.symm
    rw [lookup?_setVarsEnv_of_not_mem _ _ _ hnot, HLLCEnv.lookup?_set_ne (backVar_ne_tmpVar absId 0), hback]
  have hfull : ∀ p, (lookupLoanExpr (((ℓ, eraseTySharp τ), .val hv_v) ::
      (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, .var x))) p).substMany σ' =
      .val (lookupLoanVal (((ℓ, eraseTySharp τ), hv_v) :: A'.loansMutTyped.zip vs) p) := by
    intro p
    rw [lookupLoanExpr_substMany, List.map_cons]
    dsimp only
    rw [HLLC.Expr.substMany_val, List.map_map]
    change lookupLoanExpr (((ℓ, eraseTySharp τ), .val hv_v) ::
      (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, (HLLC.Expr.var x).substMany σ'))) p = _
    rw [zip_map_substMany_eq A'.loansMutTyped remVars vs σ' hlen_rem.symm (hlen_rem.trans hlen_vs.symm)
      (fun x v => lookup?_setVarsEnv_zip remVars vs _ (nodup_map_range_tmpVar 1 m') (hlen_rem.trans hlen_vs.symm))]
    exact lookupLoanExpr_map_val (((ℓ, eraseTySharp τ), hv_v) :: A'.loansMutTyped.zip vs) p
  simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, mkTupleExpr_substMany, List.map_map]
  change (setVarsEnv (ρ.set (tmpVar 0) arg) remVars vs).lookup? (backVar absId) = some g at hback'
  rw [hback']
  have hmap_eq : A.loansMutTyped.map ((fun x => x.substMany σ') ∘
      lookupLoanExpr (((ℓ, eraseTySharp τ), .val hv_v) ::
        (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, .var x)))) =
      (A.loansMutTyped.map (lookupLoanVal (((ℓ, eraseTySharp τ), hv_v) :: A'.loansMutTyped.zip vs))).map HLLC.Expr.val := by
    rw [List.map_map]; exact List.map_congr_left fun p _ => hfull p
  rw [hmap_eq]
  constructor
  · intro hev
    obtain ⟨u, hu, hap⟩ := pureEvalVal_app_val.mp hev
    rwa [(pureEvalVal_mkTupleExpr_vals _ u).mp hu] at hap
  · intro hap
    exact pureEvalVal_app_val.mpr ⟨_, (pureEvalVal_mkTupleExpr_vals _ _).mpr rfl, hap⟩

private theorem list_flatMap_set_eq {α β : Type} (f : α → List β) :
    ∀ (xs : List α) {n : Nat} {u w : α},
      xs[n]? = some u → f w = f u → (xs.set n w).flatMap f = xs.flatMap f
  | [], _, _, _, hg, _ => by simp at hg
  | _ :: xs, 0, _, _, hg, hEq => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
    simp [List.set_cons_zero, List.flatMap_cons, hEq]
  | x :: xs, n + 1, _, _, hg, hEq => by
    simp only [List.getElem?_cons_succ] at hg
    simp [List.set_cons_succ, List.flatMap_cons, list_flatMap_set_eq f xs hg hEq]

private theorem list_flatMap_set_perm_cons {α β : Type} (f : α → List β) (c : β) :
    ∀ (xs : List α) (n : Nat) (u w : α),
      xs[n]? = some u → (c :: f w).Perm (f u) →
      (c :: (xs.set n w).flatMap f).Perm (xs.flatMap f)
  | [], _, _, _, hg, _ => by simp at hg
  | _ :: xs, 0, _, w, hg, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
    simpa [List.set_cons_zero, List.flatMap_cons] using hp.append_right (xs.flatMap f)
  | x :: xs, n + 1, u, w, hg, hp => by
    simp only [List.getElem?_cons_succ] at hg
    simp only [List.set_cons_succ, List.flatMap_cons]
    exact List.perm_middle.symm.trans ((list_flatMap_set_perm_cons f c xs n u w hg hp).append_left (f x))

private theorem abs_endMut_loans_borrows_aux {Ω₁ Ω₂ : State} {h : Hole} {u w : Val}
    {p₀ : Loan × HLLC.Ty} {absId : AbsId} {idx : Nat}
    (hr : h.root = .abs absId idx)
    (hlook : Ω₁.lookup h = some u) (hupd : Ω₁.update h w = some Ω₂)
    (hty : w.ty = u.ty)
    (hbm : w.activeBorrowsMutTyped = u.activeBorrowsMutTyped)
    (hlm : (p₀ :: w.activeLoansMutTyped).Perm u.activeLoansMutTyped) :
    ∀ A₁ A₂, Ω₁.findAbs? absId = some A₁ → Ω₂.findAbs? absId = some A₂ →
      A₂.borrowsMutTyped = A₁.borrowsMutTyped ∧
      (p₀ :: A₂.loansMutTyped).Perm A₁.loansMutTyped := by
  induction h generalizing u w Ω₂ with
  | id _ => cases hr
  | abs a i =>
    cases hr
    simp only [State.lookup, State.update] at hlook hupd
    intro A₁ A₂ h₁ h₂
    simp only [h₁] at hlook hupd
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    rw [State.findAbs?_updateAbsVals_self h₁] at h₂
    cases h₂
    exact ⟨list_flatMap_set_eq Val.activeBorrowsMutTyped A₁.vals hlook hbm,
      list_flatMap_set_perm_cons Val.activeLoansMutTyped p₀ A₁.vals idx u w hlook hlm⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd <;>
      split at hlook <;> try contradiction
    · rename_i v₀ v₁ hm; rw [hm] at hupd; cases hlook
      exact ih hr hm hupd (by simp [Val.ty, hty])
        (by simp [Val.activeBorrowsMutTyped, hbm])
        (by simpa [Val.activeLoansMutTyped] using hlm.append_right v₁.activeLoansMutTyped)
    · rename_i v₀ v₁ hm; rw [hm] at hupd; cases hlook
      exact ih hr hm hupd (by simp [Val.ty, hty])
        (by simp [Val.activeBorrowsMutTyped, hbm])
        (by simpa [Val.activeLoansMutTyped] using
          List.perm_middle.symm.trans (hlm.append_left v₀.activeLoansMutTyped))
    · rename_i v₀ τ₁ hm; rw [hm] at hupd; cases hlook
      exact ih hr hm hupd (by simp [Val.ty, hty]) hbm hlm
    · rename_i v₀ τ₀ hm; rw [hm] at hupd; cases hlook
      exact ih hr hm hupd (by simp [Val.ty, hty]) hbm hlm
    · rename_i ℓ' v₀ hm; rw [hm] at hupd; cases hlook
      exact ih hr hm hupd (by simp [Val.ty, hty])
        (by simp [Val.activeBorrowsMutTyped, hty]) hlm
    · rename_i ℓ' v₀ hm; rw [hm] at hupd; cases hlook
      exact ih hr hm hupd (by simp [Val.ty, hty]) hbm hlm

private theorem plain_activeLoans_borrows_nil {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.activeLoansMutTyped = [] ∧ v.activeBorrowsMutTyped = [] := by
  induction v <;> simp_all [Val.isPlainVal, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]

private theorem abs_endMut_loans_borrows {Ω₁ Ω₂ : State} {h : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    {absId : AbsId} {idx : Nat} {A₁ A₂ : RegionAbs}
    (hr : h.root = .abs absId idx)
    (hlook : Ω₁.lookup h = some (.loanMut ℓ τ)) (hupd : Ω₁.update h v_r = some Ω₂)
    (hplain_ty : v_r.hasPlainTy τ = Bool.true)
    (h₁ : Ω₁.findAbs? absId = some A₁) (h₂ : Ω₂.findAbs? absId = some A₂) :
    A₂.borrowsMutTyped = A₁.borrowsMutTyped ∧
    ((ℓ, eraseTySharp τ) :: A₂.loansMutTyped).Perm A₁.loansMutTyped := by
  obtain ⟨hp, hty⟩ := Val.hasPlainTy_iff.mp hplain_ty
  obtain ⟨hlm_nil, hbm_nil⟩ := plain_activeLoans_borrows_nil hp
  exact abs_endMut_loans_borrows_aux hr hlook hupd hty hbm_nil
    (by simp [hlm_nil, Val.activeLoansMutTyped]) A₁ A₂ h₁ h₂

private theorem mem_iff_count_pos {α : Type} [DecidableEq α] (a : α) :
    ∀ (xs : List α), a ∈ xs ↔ 1 ≤ xs.count a
  | [] => by simp
  | x :: xs => by
    simp only [List.mem_cons, List.count_cons, mem_iff_count_pos a xs]
    by_cases h : x = a
    · subst h; simp
    · simp [h, Ne.symm h]

private theorem nodup_of_forall_count_le_one {α : Type} [DecidableEq α] :
    ∀ (xs : List α), (∀ a, xs.count a ≤ 1) → xs.Nodup
  | [], _ => .nil
  | x :: xs, hc => List.nodup_cons.mpr ⟨fun hm => by
      have h0 := hc x; have h1 := (mem_iff_count_pos x xs).mp hm
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at h0; omega,
    nodup_of_forall_count_le_one xs fun a => by
      have h0 := hc a; simp only [List.count_cons] at h0; split at h0 <;> omega⟩

private theorem nodup_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), nodup_of_nodup_map f h.2⟩

private theorem nat_mem_le_sum : ∀ (ns : List Nat) {n : Nat}, n ∈ ns → n ≤ ns.sum
  | [], _, hm => nomatch hm
  | _ :: ns, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have := nat_mem_le_sum ns hm; simp; omega

private theorem sum_two_distinct_le {As : List RegionAbs} {A₀ A₁ : RegionAbs} (f : RegionAbs → Nat)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (h₀ : A₀ ∈ As) (h₁ : A₁ ∈ As) (hne : A₀.absId ≠ A₁.absId) :
    f A₀ + f A₁ ≤ (As.map f).sum := by
  induction As with
  | nil => nomatch h₀
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.sum_cons] at hnodup ⊢
    rcases List.mem_cons.mp h₀ with rfl | h₀'
    · rcases List.mem_cons.mp h₁ with rfl | h₁'
      · exact False.elim (hne rfl)
      · have := nat_mem_le_sum (Bs.map f) (List.mem_map_of_mem h₁'); omega
    · rcases List.mem_cons.mp h₁ with rfl | h₁'
      · have := nat_mem_le_sum (Bs.map f) (List.mem_map_of_mem h₀'); omega
      · have := ih hnodup.2 h₀' h₁'; omega

private theorem count_activeLoansMutTyped_fst (ℓ : Loan) :
    ∀ (v : Val), (v.activeLoansMutTyped.map Prod.fst).count ℓ = v.countLoanMut ℓ
  | .lit _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => count_activeLoansMutTyped_fst ℓ v
  | .pair v₀ v₁ => by
    simp [Val.activeLoansMutTyped, Val.countLoanMut, List.count_append,
      count_activeLoansMutTyped_fst ℓ v₀, count_activeLoansMutTyped_fst ℓ v₁]
  | .loanMut ℓ' τ => by
    simp only [Val.activeLoansMutTyped, List.map_cons, List.map_nil, List.count_cons,
      List.count_nil, Val.countLoanMut]
    by_cases h : ℓ == ℓ'
    · simp [eq_of_beq h]
    · simp [h, beq_false_of_ne (fun e : ℓ' = ℓ => by simp [e] at h)]

private theorem count_loansMutTyped_fst (ℓ : Loan) (A : RegionAbs) :
    (A.loansMutTyped.map Prod.fst).count ℓ = A.countLoanMut ℓ := by
  rcases A with ⟨_, _, vals⟩
  simp only [RegionAbs.loansMutTyped, RegionAbs.countLoanMut]
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    simp [List.flatMap_cons, List.map_append, List.count_append,
      count_activeLoansMutTyped_fst ℓ v, ih]

private theorem nodup_loansMutTyped_fst_of_wf {Ω : State} {A : RegionAbs}
    (hΩ : Ω.WF) (hA : A ∈ Ω.abs) : (A.loansMutTyped.map Prod.fst).Nodup :=
  nodup_of_forall_count_le_one _ fun ℓ => by
    rw [count_loansMutTyped_fst]
    exact Nat.le_trans (nat_mem_le_sum _ (List.mem_map_of_mem hA)) (hΩ.uniqueLoanMut ℓ).2.2.1

private theorem count_activeBorrowsMutTyped_fst_le (ℓ : Loan) :
    ∀ (v : Val), (v.activeBorrowsMutTyped.map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ =>
    Nat.zero_le _
  | .left v _ | .right v _ | .loanShr _ v => count_activeBorrowsMutTyped_fst_le ℓ v
  | .pair v₀ v₁ => by
    simp only [Val.activeBorrowsMutTyped, Val.countBorrowMut, List.map_append, List.count_append]
    exact Nat.add_le_add (count_activeBorrowsMutTyped_fst_le ℓ v₀)
      (count_activeBorrowsMutTyped_fst_le ℓ v₁)
  | .borrowMut ℓ' v => by
    simp only [Val.activeBorrowsMutTyped, List.map_cons, List.map_nil, List.count_cons,
      List.count_nil, Val.countBorrowMut]
    by_cases h : ℓ == ℓ'
    · simp [eq_of_beq h]
    · simp [h, beq_false_of_ne (fun e : ℓ' = ℓ => by simp [e] at h)]

private theorem count_borrowsMutTyped_fst_le (ℓ : Loan) (A : RegionAbs) :
    (A.borrowsMutTyped.map Prod.fst).count ℓ ≤ A.countBorrowMut ℓ := by
  rcases A with ⟨_, _, vals⟩
  simp only [RegionAbs.borrowsMutTyped, RegionAbs.countBorrowMut]
  induction vals with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (count_activeBorrowsMutTyped_fst_le ℓ v) ih

private theorem nodup_borrowsMutTyped_fst_of_wf {Ω : State} {A : RegionAbs}
    (hΩ : Ω.WF) (hA : A ∈ Ω.abs) : (A.borrowsMutTyped.map Prod.fst).Nodup :=
  nodup_of_forall_count_le_one _ fun ℓ =>
    Nat.le_trans (count_borrowsMutTyped_fst_le ℓ A)
      (Nat.le_trans (nat_mem_le_sum _ (List.mem_map_of_mem hA)) (hΩ.uniqueBorrowMut ℓ).2.2.1)

private theorem lookupLoanVal_zip_map_self {ps : List (Loan × HLLC.Ty)}
    (f : Loan × HLLC.Ty → HLLC.Val) (hnodup : ps.Nodup) {p : Loan × HLLC.Ty} (hp : p ∈ ps) :
    lookupLoanVal (ps.zip (ps.map f)) p = f p := by
  have hmem : ∀ (qs : List (Loan × HLLC.Ty)), p ∈ qs → (p, f p) ∈ qs.zip (qs.map f) := by
    intro qs hq; induction qs with
    | nil => nomatch hq
    | cons q qs ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hq)
  have hfst : ∀ (qs : List (Loan × HLLC.Ty)), (qs.zip (qs.map f)).map Prod.fst = qs := by
    intro qs; induction qs with
    | nil => rfl
    | cons q qs ih => exact congrArg (q :: ·) ih
  exact lookupLoanVal_of_mem_nodup (by rwa [hfst]) (hmem ps hp)

private theorem mem_flatMap_of_perm {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) (b : β) : b ∈ xs.flatMap f ↔ b ∈ ys.flatMap f := by
  simp only [List.mem_flatMap]; exact exists_congr fun _ => and_congr_left fun _ => hp.mem_iff

private theorem substOn_mkTupleExpr_lookupLoanVarExpr {P : Var → Prop}
    (ps : List (Loan × HLLC.Ty)) (table : List ((Loan × HLLC.Ty) × Var))
    (ht : ∀ qx ∈ table, P qx.2) :
    HLLC.Expr.SubstOn P (mkTupleExpr (ps.map (lookupLoanVarExpr table))) := by
  refine HLLC.Expr.SubstOn.mkTupleExpr fun e he => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  refine HLLC.Expr.SubstOn.lookupLoanExpr p fun q e' hm => ?_
  obtain ⟨⟨_, x⟩, hqx, hEq⟩ := List.mem_map.mp hm
  rcases Prod.mk.inj hEq with ⟨_, rfl⟩
  exact fun _ _ h => by simp [HLLC.Expr.substMany_var, h x (ht _ hqx)]

private theorem eval_mkTupleExpr_lookupLoanVarExpr_zip
    (ps qs : List (Loan × HLLC.Ty)) (xs : List Var) (vs : List HLLC.Val) (σ : HLLCEnv)
    (h₁ : qs.length = xs.length) (h₂ : xs.length = vs.length)
    (hlook : ∀ x v, (x, v) ∈ xs.zip vs → σ.lookup? x = some v) :
    (mkTupleExpr (ps.map (lookupLoanVarExpr (qs.zip xs)))).substMany σ =
      mkTupleExpr ((ps.map (lookupLoanVal (qs.zip vs))).map HLLC.Expr.val) := by
  rw [mkTupleExpr_substMany, List.map_map, List.map_map]
  exact congrArg mkTupleExpr (List.map_congr_left fun p _ => lookupLoanVarExpr_zip_substMany h₁ h₂ hlook p)

private theorem pureEvalVal_app_mkTupleExpr_vals (g : HLLC.Val) (zs : List HLLC.Val) (u : HLLC.Val) :
    PureEvalVal (.app (.val g) (mkTupleExpr (zs.map HLLC.Expr.val))) u ↔
      PureEvalVal (.app (.val g) (.val (mkTupleVal zs))) u :=
  ⟨fun h => by obtain ⟨w, hw, hap⟩ := pureEvalVal_app_val.mp h; rwa [(pureEvalVal_mkTupleExpr_vals zs w).mp hw] at hap,
   fun hap => pureEvalVal_app_val.mpr ⟨_, (pureEvalVal_mkTupleExpr_vals zs _).mpr rfl, hap⟩⟩

private theorem pureEvalVal_applyAbsPermHLLC_app
    {A : RegionAbs} {vals' : List Val} {ρ : HLLCEnv} {f g arg v : HLLC.Val}
    (hno : ρ.NoTmpVars)
    (hf : (applyAbsPermHLLC A vals' ρ).lookup? (backVar A.absId) = some f)
    (hg : ρ.lookup? (backVar A.absId) = some g) :
    PureEvalVal (.app (.val f) (.val arg)) v ↔
      let A' : RegionAbs := { A with vals := vals' }
      ∃ vs, UnpacksTuple A'.loansMutTyped.length arg vs ∧
        ∃ u ws, PureEvalVal (.app (.val g) (.val (mkTupleVal
            (A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip vs)))))) u ∧
          UnpacksTuple A.borrowsMutTyped.length u ws ∧
          v = mkTupleVal (A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip ws))) := by
  unfold applyAbsPermHLLC at hf
  rw [HLLCEnv.lookup?_set_self] at hf
  injection hf with hf_eq; subst hf_eq
  rw [pureEvalVal_app_lam_val, subst_substMany_of_lookup?_none (hno 0) arg]
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length
  let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let tmpScratch := 1 + m' + n + 1
  have hin_ne : ∀ x ∈ inVars', ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj hEq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
  have hout_ne : ∀ x ∈ outVars, ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro x hx j hj hEq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
  have hinner_sub : HLLC.Expr.SubstOn (fun z => ∀ j, tmpScratch ≤ j → z ≠ tmpVar j)
      (mkTupleExpr (A'.borrowsMutTyped.map (lookupLoanVarExpr (A.borrowsMutTyped.zip outVars)))) :=
    substOn_mkTupleExpr_lookupLoanVarExpr _ _ fun _ hqx => hout_ne _ (List.of_mem_zip hqx).2
  have hcall_sub : HLLC.Expr.SubstOn (fun z => ∀ j, tmpScratch ≤ j → z ≠ tmpVar j)
      (.app (.var (backVar A.absId))
        (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))))) := by
    intro ρa ρb h
    simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var,
      h (backVar A.absId) (fun j _ => backVar_ne_tmpVar A.absId j)]
    exact congrArg _ (substOn_mkTupleExpr_lookupLoanVarExpr _ _
      (fun _ hqx => hin_ne _ (List.of_mem_zip hqx).2) ρa ρb h)
  have houter_sub := SubstOn.letTuple_precise (xs := outVars) (tmpScratch + inVars'.length) hcall_sub
    (SubstOn.mono (fun _ => Or.inl) hinner_sub)
  rw [pureEvalVal_letTuple_substMany inVars' _ _ tmpScratch _ _ hin_ne houter_sub]
  have harg : ∀ (P : HLLC.Val → List HLLC.Val → Prop),
      (∃ w vs, PureEvalVal ((HLLC.Expr.var (tmpVar 0)).substMany (ρ.set (tmpVar 0) arg)) w ∧ P w vs) ↔
        ∃ vs, P arg vs := by
    intro P; simp [HLLC.Expr.substMany_var, pureEvalVal_val]
  rw [harg]
  have hlen_in : inVars'.length = A'.loansMutTyped.length := by simp [inVars', m']
  have hlen_out : outVars.length = A.borrowsMutTyped.length := by simp [outVars, n]
  rw [hlen_in]
  refine exists_congr fun vs => and_congr_right fun ⟨hlen_vs, _⟩ => ?_
  let σ₁ := setVarsEnv (ρ.set (tmpVar 0) arg) inVars' vs
  have hback₁ : σ₁.lookup? (backVar A.absId) = some g := by
    have hnot : backVar A.absId ∉ inVars' := by
      intro hm; obtain ⟨i, _, hEq⟩ := List.mem_map.mp hm; exact backVar_ne_tmpVar A.absId _ hEq.symm
    rw [lookup?_setVarsEnv_of_not_mem _ _ _ hnot, HLLCEnv.lookup?_set_ne (backVar_ne_tmpVar A.absId 0), hg]
  rw [pureEvalVal_letTuple_substMany outVars _ _ _ σ₁ v
    (fun x hx j hj => hout_ne x hx j (by omega))
    (SubstOn.mono (fun _ hz j hj => hz j (by omega)) hinner_sub), hlen_out]
  refine exists_congr fun u => exists_congr fun ws => ?_
  have hcall_eq : PureEvalVal ((HLLC.Expr.app (.var (backVar A.absId))
      (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr (A'.loansMutTyped.zip inVars'))))).substMany σ₁) u ↔
      PureEvalVal (.app (.val g) (.val (mkTupleVal
        (A.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip vs)))))) u := by
    simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var]
    change (setVarsEnv (ρ.set (tmpVar 0) arg) inVars' vs).lookup? (backVar A.absId) = some g at hback₁
    rw [hback₁, eval_mkTupleExpr_lookupLoanVarExpr_zip A.loansMutTyped A'.loansMutTyped inVars' vs σ₁
      hlen_in.symm (hlen_in.trans hlen_vs.symm)
      (fun x w => lookup?_setVarsEnv_zip inVars' vs _ (nodup_map_range_tmpVar 1 m') (hlen_in.trans hlen_vs.symm)),
      pureEvalVal_app_mkTupleExpr_vals]
  rw [hcall_eq]
  refine and_congr_right fun _ => and_congr_right fun ⟨hlen_ws, _⟩ => ?_
  rw [eval_mkTupleExpr_lookupLoanVarExpr_zip A'.borrowsMutTyped A.borrowsMutTyped outVars ws
    (setVarsEnv σ₁ outVars ws) hlen_out.symm (hlen_out.trans hlen_ws.symm)
    (fun x w => lookup?_setVarsEnv_zip outVars ws _ (nodup_map_range_tmpVar (1 + m') n)
      (hlen_out.trans hlen_ws.symm)), pureEvalVal_mkTupleExpr_vals]

private theorem unpacksTuple_mkTupleVal_map {α : Type} (xs : List α) (f : α → HLLC.Val) (vs : List HLLC.Val) :
    UnpacksTuple xs.length (mkTupleVal (xs.map f)) vs ↔ vs = xs.map f := by
  rw [← List.length_map (f := f) (as := xs), unpacksTuple_mkTupleVal]

private theorem ApplyReorgEndMutEnv.evalVal_of_absSome
    {S : EnvState} {Ω' : State} {h_loan h_bor : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val} {ρ' : HLLCEnv}
    {absId : AbsId} {idx : Nat} {A A' : RegionAbs}
    (hS : S.WF) (hbor : S.lookup h_bor = some (.borrowMut ℓ v_r)) (hnotInAbs : h_bor.insideAbs = Bool.false)
    (happly : ApplyReorgEndMutEnv S.Ω Ω' h_loan h_bor ℓ τ v_r S.ρ ρ')
    (hr : h_loan.root = .abs absId idx) (hA : S.Ω.findAbs? absId = some A) (hA' : Ω'.findAbs? absId = some A')
    (hplain : v_r.isPlainVal = Bool.true) :
    ∃ hv_v, EvalVal S.Ω S.ρ v_r (some hv_v) ∧
      ρ'.lookup? (backVar absId) = some (.lam (tmpVar 0)
        ((mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv_v)).substMany S.ρ)) := by
  cases happly with
  | envRoot hnot _ => exact False.elim (hnot _ _ hr)
  | absNone hr' hn =>
    rw [hr] at hr'; cases hr'
    rcases hn with h | h <;> simp_all
  | absSome hr' hA₀ hA'₀ hev _ =>
    rw [hr] at hr'; cases hr'
    rw [hA] at hA₀; rw [hA'] at hA'₀; cases hA₀; cases hA'₀
    obtain ⟨hv_v, rfl, hevp⟩ := hS.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hbor hev
    exact ⟨hv_v, EvalVal.of_evalValWithPrev_isPlainVal hplain hevp, HLLCEnv.lookup?_set_self _ _ _⟩

theorem endMutBorrow_comm_absPerm
    {S_l S'_r : EnvState} {A : RegionAbs} {vals' : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals')
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndMutBorrowEnv (S_l.permAbsVals A vals') S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let S_r := S_l.permAbsVals A vals'
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .absPerm hA hperm huniq⟩
  · have hS_r : S_r.WF := (StateRelEnv.absPerm hA hperm huniq).preserves_wf hS_l
    have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
    let Ω_r := Ω_l.updateAbsVals A.absId vals'
    change Ω_r.lookup _ = _ at hloan hbor
    change Ω_r.update _ _ = _ at hupd₁
    change h_loan.UniqueAbsIn Ω_r at huniq_loan
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId vals' := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
    have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := vals' } := by
      rw [hΩ₁_r_eq]
      exact State.findAbs?_updateAbsVals_self hA vals'
    have hperm' : ({ A with vals := vals' } : RegionAbs).vals.Perm A.vals := hperm.symm
    obtain ⟨h_loan_l, habs_eq, hin_eq, _, _, hsame, hlook_l_r, hupd_rel⟩ :=
      State.lookup_update_of_perm_absVals hA₁_r hperm' hloan_1r
    have hΩ₁_l_eq : Ω₁_r.updateAbsVals A.absId A.vals = Ω₁_l := by
      rw [hΩ₁_r_eq]
      change (Ω₁_l.updateAbsVals A.absId vals').updateAbsVals A.absId A.vals = Ω₁_l
      rw [State.updateAbsVals_updateAbsVals, State.updateAbsVals_self_of_findAbs? hA₁ huniq]
    rw [hΩ₁_l_eq] at hlook_l_r
    obtain ⟨A₁, vals₁', hA₁_upd, hperm₁, hupd_l_eq⟩ := hupd_rel v_r Ω'_r hupd₂
    rw [hΩ₁_l_eq] at hupd_l_eq
    let Ω'_l := Ω'_r.updateAbsVals A.absId vals₁'
    have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := hupd_l_eq
    have hdisj_l : h_loan_l.Disjoint h_borrow := by
      by_cases hin : h_loan.insideAbs = Bool.true
      · have hin_l : h_loan_l.insideAbs = Bool.true := by rwa [hin_eq]
        exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
      · have hnot : h_loan.insideAbs = Bool.false := by
          cases hc : h_loan.insideAbs <;> simp at hc ⊢ <;> contradiction
        have h_eq : h_loan_l = h_loan := hsame hnot
        rw [h_eq]; exact hdisj
    have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hlook_l_r]
    have huniq_l : h_loan_l.UniqueAbsIn Ω_l := by
      unfold Hole.UniqueAbsIn at huniq_loan ⊢
      rw [habs_eq]
      cases habs : h_loan.absId? with
      | none => trivial
      | some a =>
        rw [habs] at huniq_loan
        dsimp only at huniq_loan ⊢
        rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
    have hplain_abs_l : h_loan_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
      intro hin
      rw [hin_eq] at hin
      exact hplain_abs hin
    have huniq_r : Ω'_r.UniqueAbsAt A.absId := by
      unfold State.UniqueAbsAt
      rw [State.countP_absId_eq_of_update A.absId hupd₂]
      rw [hΩ₁_r_eq]
      exact (State.uniqueAbsAt_updateAbsVals Ω₁_l A.absId vals' A.absId).mpr huniq
    have hA₁_id : A₁.absId = A.absId := (State.mem_abs_of_findAbs? hA₁_upd).2
    obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan_l τ hbor_l
    have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .inr ⟨Ω₁_l, Ω'_l, h_loan_l, h_borrow, ℓ, τ, v_r, ρ'_l,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, happly_l,
        hsize_r, hplain_abs_l, huniq_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    have hfind_upd : Ω'_l.findAbs? A.absId = some { A₁ with vals := vals₁' } :=
      State.findAbs?_updateAbsVals_self hA₁_upd vals₁'
    have huniq_upd : Ω'_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω'_r A.absId vals₁' A.absId).mpr huniq_r
    have hfind_upd' : Ω'_l.findAbs? { A₁ with vals := vals₁' }.absId = some { A₁ with vals := vals₁' } := by
      simpa [← hA₁_id] using hfind_upd
    have huniq_upd' : Ω'_l.UniqueAbsAt { A₁ with vals := vals₁' }.absId := by
      change Ω'_l.UniqueAbsAt A₁.absId; rw [hA₁_id]; exact huniq_upd
    have hupd_eq : Ω'_l.updateAbsVals { A₁ with vals := vals₁' }.absId A₁.vals = Ω'_r := by
      change (Ω'_r.updateAbsVals A.absId vals₁').updateAbsVals A₁.absId A₁.vals = Ω'_r
      rw [hA₁_id, State.updateAbsVals_updateAbsVals]
      have hA₁_upd' : Ω'_r.findAbs? A₁.absId = some A₁ := by rw [hA₁_id]; exact hA₁_upd
      have huniq_r' : Ω'_r.UniqueAbsAt A₁.absId := by rw [hA₁_id]; exact huniq_r
      have h_self := State.updateAbsVals_self_of_findAbs? hA₁_upd' huniq_r'
      rwa [hA₁_id] at h_self
    have hstep_perm : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
        ((S_l.stepTo Ω'_l ρ'_l).permAbsVals { A₁ with vals := vals₁' } A₁.vals) :=
      .absPerm hfind_upd' hperm₁.symm huniq_upd'
    have hsym_lr : ∀ σ, S_l.ρ.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ) := by
      intro σ; dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
      simp [symVar_ne_backVar σ A.absId]
    refine ⟨_, hs_l, hstep_perm.trans_zero_right (StateRelMEnv.of_wf_sym_abs hupd_eq
      (hstep_perm.preserves_wf hS'_l) hS'_r
      (fun σ _ => by
        dsimp [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC, S_r]
        simp only [HLLCEnv.lookup?_set, symVar_ne_backVar σ A₁.absId, ↓reduceIte,
                   happly_l.lookup?_symVar, happly_r.lookup?_symVar]
        exact hsym_lr σ)
      (fun B hB f₀ f₁ hf₀ hf₁ => ?_))⟩
    by_cases hbA : B.absId = A.absId
    · by_cases hrA : ∃ idx, h_loan.root = .abs A.absId idx
      · obtain ⟨idx_r, hr_r⟩ := hrA
        obtain ⟨idx_l, hr_l⟩ := Hole.absId?_eq_some_iff.mp
          (habs_eq.trans (Hole.absId?_eq_some_iff.mpr ⟨idx_r, hr_r⟩))
        have hplain_ty := hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr_r)
        have hplain := (Val.hasPlainTy_iff.mp hplain_ty).1
        have hA_r : S_r.Ω.findAbs? A.absId = some { A with vals := vals' } :=
          State.findAbs?_updateAbsVals_self hA vals'
        obtain ⟨hv_l, hev_l, hback'_l⟩ := ApplyReorgEndMutEnv.evalVal_of_absSome hS_l hbor_l hnotInAbs
          happly_l hr_l hA hfind_upd hplain
        obtain ⟨hv_r, hev_r, hback'_r⟩ := ApplyReorgEndMutEnv.evalVal_of_absSome hS_r hbor hnotInAbs
          happly_r hr_r hA_r hA₁_upd hplain
        cases EvalVal.det (hev_l.of_isPlainVal hplain fun σ _ => (hsym_lr σ).symm) hev_r
        obtain ⟨x_g, b_g, hg⟩ := hS_l.abs_bound A (State.mem_abs_of_findAbs? hA).1
        obtain ⟨hbm_l, hlm_l⟩ := abs_endMut_loans_borrows hr_l hlook_l_r hupd₂_l hplain_ty hA₁ hfind_upd
        obtain ⟨hbm_r, _⟩ := abs_endMut_loans_borrows hr_r hloan_1r hupd₂ hplain_ty hA₁_r hA₁_upd
        have hnd_Al : ({ A₁ with vals := vals₁' } : RegionAbs).loansMutTyped.Nodup :=
          nodup_of_nodup_map _ (nodup_loansMutTyped_fst_of_wf hS'_l.wf_Ω (State.mem_abs_of_findAbs? hfind_upd).1)
        have hnd_Ar : ({ A with vals := vals' } : RegionAbs).loansMutTyped.Nodup :=
          nodup_of_nodup_map _ (nodup_loansMutTyped_fst_of_wf hS_r.wf_Ω (State.mem_abs_of_findAbs? hA_r).1)
        have hnot_Al : (ℓ, eraseTySharp τ) ∉ ({ A₁ with vals := vals₁' } : RegionAbs).loansMutTyped := by
          intro hm; have hnd := (hlm_l.map Prod.fst).nodup_iff.mpr
            (nodup_loansMutTyped_fst_of_wf hS_l.wf_Ω (State.mem_abs_of_findAbs? hA).1)
          exact (List.nodup_cons.mp hnd).1 (List.mem_map_of_mem hm)
        have hbA₁ : B.absId = { A₁ with vals := vals₁' }.absId := hbA.trans hA₁_id.symm
        rw [hbA₁] at hf₀; rw [hbA] at hf₁
        have hf₁_eq : f₁ = .lam (tmpVar 0)
            ((mkReorgEndMutClosureBody A.absId { A with vals := vals' } A₁ ℓ τ (.val hv_l)).substMany S_r.ρ) := by
          dsimp [S_r, EnvState.stepTo] at hf₁; rw [hback'_r] at hf₁; exact Option.some.inj hf₁.symm
        subst hf₁_eq
        refine ClosureEquiv.of_pureEvalVal_app_iff fun arg v => ?_
        have hback'_l' : ρ'_l.lookup? (backVar { A₁ with vals := vals₁' }.absId) =
            some (.lam (tmpVar 0)
              ((mkReorgEndMutClosureBody A.absId A { A₁ with vals := vals₁' } ℓ τ (.val hv_l)).substMany S_l.ρ)) := by
          change ρ'_l.lookup? (backVar A₁.absId) = _; rw [hA₁_id]; exact hback'_l
        rw [pureEvalVal_applyAbsPermHLLC_app hS'_l.no_tmp hf₀ hback'_l',
            pureEvalVal_app_lam_val,
            pureEvalVal_mkReorgEndMutClosureBody_subst hS_r.no_tmp
              (show S_r.ρ.lookup? (backVar A.absId) = some _ from HLLCEnv.lookup?_set_self _ _ _)]
        refine exists_congr fun vs => and_congr_right fun _ => ?_
        rw [pureEvalVal_applyAbsPermHLLC_app hS_l.no_tmp (HLLCEnv.lookup?_set_self _ _ _) hg]
        simp only [pureEvalVal_app_lam_val,
          pureEvalVal_mkReorgEndMutClosureBody_subst hS_l.no_tmp hg,
          unpacksTuple_mkTupleVal_map, exists_eq_left, hbm_l, hbm_r]
        have harg_eq : A.loansMutTyped.map (lookupLoanVal (((ℓ, eraseTySharp τ), hv_l) ::
            ({ A₁ with vals := vals₁' } : RegionAbs).loansMutTyped.zip
              (({ A₁ with vals := vals₁' } : RegionAbs).loansMutTyped.map (lookupLoanVal (A₁.loansMutTyped.zip vs))))) =
            A.loansMutTyped.map (lookupLoanVal (({ A with vals := vals' } : RegionAbs).loansMutTyped.zip
              (({ A with vals := vals' } : RegionAbs).loansMutTyped.map
                (lookupLoanVal (((ℓ, eraseTySharp τ), hv_l) :: A₁.loansMutTyped.zip vs))))) := by
          refine List.map_congr_left fun p hp => ?_
          rw [lookupLoanVal_zip_map_self _ hnd_Ar ((mem_flatMap_of_perm Val.activeLoansMutTyped hperm p).mp hp)]
          rcases List.mem_cons.mp (hlm_l.symm.subset hp) with rfl | hp'
          · simp [lookupLoanVal]
          · have hp_ne : ((ℓ, eraseTySharp τ) == p) = Bool.false :=
              beq_false_of_ne fun he => hnot_Al (he ▸ hp')
            simp only [lookupLoanVal, List.findSome?_cons, hp_ne]
            exact lookupLoanVal_zip_map_self _ hnd_Al hp'
        rw [harg_eq]
      · have hne_r : ∀ idx, h_loan.root ≠ .abs A.absId idx := fun idx h => hrA ⟨idx, h⟩
        have hne_l : ∀ idx, h_loan_l.root ≠ .abs A.absId idx := fun idx h => hrA
          (Hole.absId?_eq_some_iff.mp (habs_eq.symm.trans (Hole.absId?_eq_some_iff.mpr ⟨idx, h⟩)))
        have hne_r' : h_loan.root.absId? ≠ some A.absId := fun hc =>
          hrA (Hole.absId?_eq_some_iff.mp ((Hole.absId?_eq_root_absId? h_loan).trans hc))
        have hne_l' : h_loan_l.root.absId? ≠ some A.absId := fun hc =>
          hrA (Hole.absId?_eq_some_iff.mp (habs_eq.symm.trans ((Hole.absId?_eq_root_absId? h_loan_l).trans hc)))
        have hA₁_eq : A₁ = { A with vals := vals' } := by
          have h := hA₁_upd; rw [State.findAbs?_of_update_ne_root_absId hne_r' hupd₂, hA₁_r] at h
          exact Option.some.inj h.symm
        have hAl_eq : ({ A₁ with vals := vals₁' } : RegionAbs) = A := by
          have h := hfind_upd; rw [State.findAbs?_of_update_ne_root_absId hne_l' hupd₂_l, hA₁] at h
          exact Option.some.inj h.symm
        have hback_l : ρ'_l.lookup? (backVar A.absId) = S_l.ρ.lookup? (backVar A.absId) :=
          happly_l.lookup?_backVar_of_ne hne_l
        have hback_r : ρ'_r.lookup? (backVar A.absId) = S_r.ρ.lookup? (backVar A.absId) :=
          happly_r.lookup?_backVar_of_ne hne_r
        dsimp [EnvState.permAbsVals, EnvState.stepTo, S_r] at hf₀ hf₁ hback_r
        rw [hAl_eq, show A₁.vals = vals' by rw [hA₁_eq], hbA] at hf₀
        have hperm_eq := applyAbsPermHLLC_lookup?_eq A vals' hS'_l.no_tmp hS_l.no_tmp hback_l A.absId
        dsimp only [EnvState.stepTo] at hperm_eq
        simp only [↓reduceIte] at hperm_eq
        rw [hperm_eq] at hf₀
        rw [hbA, hback_r] at hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
    · have hbA₁ : B.absId ≠ A₁.absId := by rw [hA₁_id]; exact hbA
      have hback_sr : S_l.ρ.lookup? (backVar B.absId) = S_r.ρ.lookup? (backVar B.absId) := by
        dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
        simp [mt backVar_inj.mp hbA]
      have hback_lr' : ρ'_l.lookup? (backVar B.absId) = ρ'_r.lookup? (backVar B.absId) := by
        by_cases hr : ∃ idx, h_loan.root = .abs B.absId idx
        · obtain ⟨idx_r, hr_r⟩ := hr
          obtain ⟨idx_l, hr_l⟩ := Hole.absId?_eq_some_iff.mp
            (habs_eq.trans (Hole.absId?_eq_some_iff.mpr ⟨idx_r, hr_r⟩))
          have hf_sr : S_r.Ω.findAbs? B.absId = Ω_l.findAbs? B.absId :=
            State.findAbs?_updateAbsVals_ne Ω_l hbA vals'
          have hf'_lr : Ω'_l.findAbs? B.absId = Ω'_r.findAbs? B.absId :=
            State.findAbs?_updateAbsVals_ne Ω'_r hbA vals₁'
          exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs
            happly_l happly_r hr_l hr_r rfl
            (Val.hasPlainTy_iff.mp (hplain_abs (Hole.insideAbs_eq_true_of_root_abs hr_r))).1
            (fun σ _ => hsym_lr σ) hback_sr (by rw [hf_sr]) (by rw [hf'_lr])
            (fun _ _ h₁ h₂ => by rw [hf_sr] at h₂; rw [h₁] at h₂; cases h₂; rfl)
            (fun _ _ h₁ h₂ => by rw [hf'_lr] at h₁; rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
        · rw [happly_l.lookup?_backVar_of_ne (fun i hi => hr
                (Hole.absId?_eq_some_iff.mp (habs_eq.symm.trans (Hole.absId?_eq_some_iff.mpr ⟨i, hi⟩)))),
              happly_r.lookup?_backVar_of_ne (fun i hi => hr ⟨i, hi⟩)]
          exact hback_sr
      dsimp [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC] at hf₀ hf₁
      simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hbA₁, ↓reduceIte, hback_lr'] at hf₀
      rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

private theorem Val.activeLoansMut_length_eq (v : Val) :
    v.activeLoansMut.length = v.activeLoansMutTyped.length := by
  induction v <;> simp [Val.activeLoansMut, Val.activeLoansMutTyped, *]

private theorem RegionAbs.numLoansMut_eq_loansMutTyped_length (A : RegionAbs) :
    A.numLoansMut = A.loansMutTyped.length := by
  unfold RegionAbs.numLoansMut RegionAbs.loansMut RegionAbs.loansMutTyped
  have haux : ∀ vs : List Val,
      (vs.flatMap Val.activeLoansMut).length = (vs.flatMap Val.activeLoansMutTyped).length :=
    fun vs => by
      induction vs with
      | nil => rfl
      | cons v vs ih => simp [Val.activeLoansMut_length_eq, ih]
  exact haux A.vals

private theorem SameFindAbsLoansMut.of_updateAbsVals {Ω : State} {a : AbsId} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? a = some A)
    (hlmt : A.vals.flatMap Val.activeLoansMutTyped = vals'.flatMap Val.activeLoansMutTyped) (b : AbsId) :
    SameFindAbsLoansMut Ω (Ω.updateAbsVals a vals') b := by
  have ha : a = A.absId := (State.mem_abs_of_findAbs? hA).2.symm
  subst ha
  by_cases hb : b = A.absId
  · subst hb
    have hf' := State.findAbs?_updateAbsVals_self hA vals'
    refine ⟨by simp [hA, hf'], fun A₁ A₂ h₁ h₂ => ?_⟩
    rw [hA] at h₁; rw [hf'] at h₂; cases h₁; cases h₂
    have heq : A.loansMutTyped = ({ A with vals := vals' } : RegionAbs).loansMutTyped := hlmt
    exact ⟨by rw [RegionAbs.numLoansMut_eq_loansMutTyped_length,
                  RegionAbs.numLoansMut_eq_loansMutTyped_length, heq], heq⟩
  · have hf' := State.findAbs?_updateAbsVals_ne Ω hb vals'
    exact ⟨by rw [hf'], fun _ _ h₁ h₂ => by rw [hf'] at h₂; rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩⟩

private theorem endMutBorrow_finish_same_env {S_l : EnvState} {Ω_r Ω₁_l Ω'_l Ω'_r : State}
    {h_loan_l h_loan_r h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF) (hS_r : (S_l.stepTo Ω_r S_l.ρ).WF) (hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF)
    (hloan_l : S_l.lookup h_loan_l = some (.loanMut ℓ τ))
    (hbor_l : S_l.lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁_l : S_l.Ω.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l)
    (hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l)
    (hsize : v_r.sizeof = τ.sizeof)
    (hplain_abs_l : h_loan_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_l : h_loan_l.UniqueAbsIn S_l.Ω)
    (hty : EqUpToRegions (stateValTy S_l.Ω v_r) τ)
    (happly_r : ApplyReorgEndMutEnv Ω_r Ω'_r h_loan_r h_borrow ℓ τ v_r S_l.ρ ρ'_r)
    (habs_eq : h_loan_l.absId? = h_loan_r.absId?)
    (hlm_pre : ∀ b, SameFindAbsLoansMut S_l.Ω Ω_r b)
    (hlm_post : ∀ b, SameFindAbsLoansMut Ω'_l Ω'_r b)
    (hstep_post : ∀ ρ'_l, (S_l.stepTo Ω'_l ρ'_l).WF →
      StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r ρ'_l)) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan_l τ hbor_l
  have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .inr ⟨Ω₁_l, Ω'_l, h_loan_l, h_borrow, ℓ, τ, v_r, ρ'_l,
      hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
      hsize, hplain_abs_l, huniq_l, hty, rfl⟩
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
  have hpost := hstep_post ρ'_l hS'_l
  have hback_eq : ∀ b, ρ'_l.lookup? (backVar b) = ρ'_r.lookup? (backVar b) := by
    intro b
    by_cases hr : ∃ idx, h_loan_r.root = .abs b idx
    · obtain ⟨idx_r, hr_r⟩ := hr
      obtain ⟨idx_l, hr_l⟩ := Hole.absId?_eq_some_iff.mp
        (habs_eq.trans (Hole.absId?_eq_some_iff.mpr ⟨idx_r, hr_r⟩))
      exact ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq hS_l hS_r hbor_l hnotInAbs
        happly_l happly_r hr_l hr_r rfl
        (Val.hasPlainTy_iff.mp (hplain_abs_l (Hole.insideAbs_eq_true_of_root_abs hr_l))).1
        (fun _ _ => rfl) rfl (hlm_pre b).1 (hlm_post b).1
        (fun _ _ h₁ h₂ => ((hlm_pre b).2 _ _ h₁ h₂).2) (hlm_post b).2
    · rw [happly_l.lookup?_backVar_of_ne (fun i hi => hr ⟨_, (Hole.absId?_eq_some_iff.mp
            (habs_eq.symm.trans (Hole.absId?_eq_some_iff.mpr ⟨i, hi⟩))).choose_spec⟩),
          happly_r.lookup?_backVar_of_ne (fun i hi => hr ⟨i, hi⟩)]
  exact ⟨_, hs_l, hpost.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
    (hpost.preserves_wf hS'_l) hS'_r
    (fun σ _ => by dsimp [EnvState.stepTo]; rw [happly_l.lookup?_symVar, happly_r.lookup?_symVar])
    (fun B _ f₀ f₁ hf₀ hf₁ => by
      dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback_eq B.absId, hf₁] at hf₀
      injection hf₀ with e; subst e; exact .refl _))⟩

theorem endMutBorrow_comm_absEndSharedLoan
    {S_l S'_r : EnvState} {Ω_r : State} {h_a : Hole} {ℓ_a : Loan} {v_a : Val}
    (hS_l : S_l.WF)
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : S_l.lookup h_a = some (.loanShr ℓ_a v_a))
    (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ_a)
    (hupd_a : S_l.Ω.update h_a v_a = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ_a)
    (huniq_a : h_a.UniqueAbsIn S_l.Ω)
    (hstep : IsZeroOrOneEndMutBorrowEnv (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  let S_r := S_l.stepTo Ω_r S_l.ρ
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, .inl rfl, .absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a⟩
  · have hS_r : S_r.WF := (StateRelEnv.absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a).preserves_wf hS_l
    have hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hbor hupd₁ happly_r
    have hlook_a_r : Ω_r.lookup h_a = some v_a := State.lookup_of_update hupd_a
    have hdisj_bor : h_borrow.Disjoint h_a := (Hole.Disjoint.of_insideAbs_neq hinAbs hnotInAbs).symm
    have hdisj_loan_bor : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor.symm hupd_a, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor.symm hupd_a hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    have hlook_1a_r : Ω₁_r.lookup h_a = some v_a := State.lookup_of_update hc₂
    have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
    have hlook_step_bor : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor_l]
    have hlook_step_bor_r : Ω_r.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor]
    have hvr_noLoan : v_r.containsLoan ℓ_a = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_step_bor_r
    have hvr_noBor : v_r.containsBorrowShrRes ℓ_a = Bool.false := Val.containsBorrowShrRes_false_of_lookup_not hlook_step_bor hnoBor
    have hnoBor_1 : ¬ Ω₁_l.containsBorrowShrRes ℓ_a := State.not_containsBorrowShrRes_of_update_any hupd₁_l hnoBor rfl
    have hfreshLoan_1 : Ω₁_r.FreshLoan ℓ_a := State.FreshLoan.of_update hfreshLoan hupd₁ rfl
    have hfreshLoan' : Ω'_r.FreshLoan ℓ_a := State.FreshLoan.of_update hfreshLoan_1 hupd₂ hvr_noLoan
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_1r hatom hlook_1a_r with ⟨vh, heq_loan⟩ | hdisj_loan_a
    · rw [heq_loan, State.lookup_append hlook_1a_r] at hloan_1r
      obtain ⟨v'_a, hv_upd, hv_look⟩ := Val.update_lookup_self v_a vh hloan_1r v_r
      have hw_upd : (Val.loanShr ℓ_a v_a).update (Hole.ValHole.prepend .loanShr vh) v_r =
          some (.loanShr ℓ_a v'_a) := by
        rw [Val.update_prepend]
        simp [hv_upd]
      have hlook_1a_l : Ω₁_l.lookup h_a = some (.loanShr ℓ_a v_a) := by
        rw [State.lookup_of_update_disjoint hdisj_bor hupd₁_l]; exact hlook_a
      obtain ⟨Ω'_l, hupd_a_v', _⟩ := State.update_lookup_self hlook_1a_l (.loanShr ℓ_a v'_a)
      have hupd₂_l : Ω₁_l.update (h_a.append (Hole.ValHole.prepend .loanShr vh)) v_r = some Ω'_l := by
        rw [State.update_append hlook_1a_l (Hole.ValHole.prepend .loanShr vh) hw_upd, hupd_a_v']
      have hlook'_a : Ω'_l.lookup h_a = some (.loanShr ℓ_a v'_a) := State.lookup_of_update hupd_a_v'
      obtain ⟨Ω'_target, hd₂, _⟩ := State.update_lookup_self hlook'_a v'_a
      have hupd_r_eq : Ω₁_r.update h_loan v_r = Ω₁_r.update h_a v'_a := by
        rw [heq_loan]
        exact State.update_append hlook_1a_r vh hv_upd
      rw [hupd_r_eq] at hupd₂
      have hupd_r_idem := State.update_idem hc₂ v'_a
      have hupd'_l_idem := State.update_idem hupd_a_v' v'_a
      have hΩ'_eq : Ω'_target = Ω'_r := by
        rw [hupd'_l_idem, ← hupd_r_idem, hupd₂] at hd₂
        cases hd₂
        rfl
      subst hΩ'_eq
      have hnoBor' : ¬ Ω'_l.containsBorrowShrRes ℓ_a :=
        State.not_containsBorrowShrRes_of_update_any hupd₂_l hnoBor_1 hvr_noBor
      have huniq'_a : h_a.UniqueAbsIn Ω'_l := (huniq_a.of_update hupd₁_l).of_update hupd₂_l
      have hlook_loan_l : Ω_l.lookup (h_a.append (Hole.ValHole.prepend .loanShr vh)) = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook_a, Val.lookup_prepend]
        simp [Val.lookup, hloan_1r]
      have hplain_abs_l : (h_a.append (Hole.ValHole.prepend .loanShr vh)).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
        intro _
        have habs_eq : (h_a.append vh).insideAbs = Bool.true := by
          rw [Hole.insideAbs_append, hinAbs]
        rw [← heq_loan] at habs_eq
        exact hplain_abs habs_eq
      have habs_eq_l : (h_a.append (Hole.ValHole.prepend .loanShr vh)).absId? = h_a.absId? := by
        simp [Hole.absId?_eq_root_absId?, Hole.root_append]
      have habs_eq_r : h_loan.absId? = h_a.absId? := by
        rw [heq_loan]; simp [Hole.absId?_eq_root_absId?, Hole.root_append]
      have huniq_l : (h_a.append (Hole.ValHole.prepend .loanShr vh)).UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn; rw [habs_eq_l]; exact huniq_a
      exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
        hlook_loan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize_r hplain_abs_l huniq_l
        (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty))
        happly_r (habs_eq_l.trans habs_eq_r.symm)
        (SameFindAbsLoansMut.of_update hlook_a hupd_a rfl rfl)
        (SameFindAbsLoansMut.of_update hlook'_a hd₂ rfl rfl)
        fun _ _ => .absEndSharedLoan hinAbs hlook'_a hnoBor' hd₂ hfreshLoan' huniq'_a
    · have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_a.symm hc₂, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan_a.symm hc₂ hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with heq₂; subst heq₂
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
      have hlook_1a_l : Ω₁_l.lookup h_a = some (.loanShr ℓ_a v_a) := by
        rw [State.lookup_of_update_disjoint hdisj_bor hupd₁_l]; exact hlook_a
      have hlook'_a : Ω'_l.lookup h_a = some (.loanShr ℓ_a v_a) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_a hupd₂_l, hlook_1a_l]
      have hnoBor' : ¬ Ω'_l.containsBorrowShrRes ℓ_a :=
        State.not_containsBorrowShrRes_of_update_any hupd₂_l hnoBor_1 hvr_noBor
      have huniq'_a : h_a.UniqueAbsIn Ω'_l := (huniq_a.of_update hupd₁_l).of_update hupd₂_l
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_a huniq_loan
      exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
        hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize_r hplain_abs huniq_loan_l
        (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty))
        happly_r rfl
        (SameFindAbsLoansMut.of_update hlook_a hupd_a rfl rfl)
        (SameFindAbsLoansMut.of_update hlook'_a hd₂ rfl rfl)
        fun _ _ => .absEndSharedLoan hinAbs hlook'_a hnoBor' hd₂ hfreshLoan' huniq'_a



theorem not_lookup_loanMut_of_hasNoLoansOrBorrows {v : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hp : v.hasNoLoansOrBorrows = Bool.true)
    (hl : v.lookup vh = some (.loanMut ℓ τ)) : False := by
  have hc : v.containsLoan ℓ = Bool.true :=
    Val.containsLoan_of_lookup (ℓ := ℓ) hl (by simp [Val.containsLoan])
  have hno := Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ
  rw [hno] at hc
  cases hc

theorem not_lookup_loanMut_of_borrowShr {ℓ_d ℓ : Loan} {τ_d τ : Ty} {vh : ValHole}
    (hl : (Val.borrowShr ℓ_d τ_d).lookup vh = some (.loanMut ℓ τ)) : False := by
  have hno : (Val.borrowShr ℓ_d τ_d).containsLoanMut ℓ = Bool.false := by simp [Val.containsLoanMut]
  have hc := Val.containsLoanMut_false_of_lookup hl hno
  simp [Val.containsLoanMut] at hc

theorem Val.hasNoBorrows_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]

theorem Val.hasNoBorrows_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.hasNoBorrows = Bool.true :=
  Val.hasNoBorrows_of_isPlainVal (Val.isPlainVal_of_hasPlainTy h)

private theorem endMutBorrow_comm_abs_only_same_env {S_l : EnvState} {Ω_r Ω₁_r Ω'_r : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF) (hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF)
    (hloan : (S_l.stepTo Ω_r S_l.ρ).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (S_l.stepTo Ω_r S_l.ρ).lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (hty : EqUpToRegions (stateValTy Ω_r v) τ)
    (henv : Ω_r.env = S_l.Ω.env)
    (happly_r : ApplyReorgEndMutEnv Ω_r Ω'_r h_loan h_borrow ℓ τ v S_l.ρ ρ'_r)
    (hstep_post : ∀ ρ'_l : HLLCEnv,
      StateRelMEnv 0 (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l)
                     (S_l.stepTo { Ω'_r with abs := Ω_r.abs } ρ'_l)) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  refine endMutBorrow_comm_abs_only (S_r := S_l.stepTo Ω_r S_l.ρ)
    hS_l hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize hplain_abs hty henv
    fun ρ'_l happly_l hwf_l => ?_
  have hnot_root : ∀ b idx, h_loan.root ≠ .abs b idx := fun _ _ hr => by
    rw [Hole.insideAbs_eq_true_of_root_abs hr] at hloanNotAbs; cases hloanNotAbs
  have hpost := hstep_post ρ'_l
  have hΩ_eq : Ω'_r = { Ω'_r with abs := Ω_r.abs } := by
    have ⟨_, h₁⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_r) rfl hnotInAbs hupd₁
    have ⟨_, h₂⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hupd₂
    exact (State.with_abs_eq_self (h₂.trans h₁).symm).symm
  refine hpost.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl (hpost.preserves_wf hwf_l)
    (by dsimp [EnvState.stepTo] at hS'_r ⊢; rwa [← hΩ_eq])
    (fun σ _ => by dsimp [EnvState.stepTo]; rw [happly_l.lookup?_symVar, happly_r.lookup?_symVar])
    (fun B _ f₀ f₁ hf₀ hf₁ => by
      dsimp [EnvState.stepTo] at hf₀ hf₁
      rw [happly_l.lookup?_backVar_of_ne (hnot_root B.absId)] at hf₀
      rw [happly_r.lookup?_backVar_of_ne (hnot_root B.absId)] at hf₁
      rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))

theorem endMutBorrow_comm_absDeconstructSum
    {S_l : EnvState} {Ω₁_r Ω'_r : State} {A : RegionAbs} {w v : Val} {τ_s : Ty} {pre suf : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hw : w = .left v τ_s ∨ w = .right v τ_s)
    (hvals : A.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq : S_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val} {ρ'_r : HLLCEnv}
    (hloan : (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) Ω'_r h_loan h_borrow ℓ τ v_r S_l.ρ ρ'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)))
    (hty : EqUpToRegions (stateValTy (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) v_r) τ) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  let Ω_l := S_l.Ω
  let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)
  have hS_r : (S_l.stepTo Ω_r S_l.ρ).WF :=
    (StateRelEnv.absDeconstructSum hA hw hvals hplain huniq).preserves_wf hS_l
  have hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
  have hlmt_pre : ∀ b, SameFindAbsLoansMut Ω_l Ω_r b :=
    SameFindAbsLoansMut.of_updateAbsVals hA (by rw [hvals]; rcases hw with rfl | rfl <;> simp [Val.activeLoansMutTyped])
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · exact endMutBorrow_comm_abs_only_same_env hS_l hS'_r
      hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs hty rfl happly_r
      fun ρ'_l => StateRelMEnv.absDeconstructSum
        (S_l := S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l) hA hw hvals hplain huniq
  · have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ [v] ++ suf) := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    by_cases hloan_in_A : h_loan.absId? = some A.absId
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      cases hr : h_loan.root with
      | id i =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        cases h_root
      | abs a idx =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        simp only [HoleRoot.absId?, Option.some.injEq] at h_root
        subst h_root
        rw [hr] at h_eq
        simp only [Hole.ofRoot] at h_eq
        subst h_eq
        have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ [v] ++ suf } := by
          rw [hΩ₁_r_eq]
          exact State.findAbs?_updateAbsVals_self hA (pre ++ [v] ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ [v] ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        have hlook_app := hloan_1r
        cases hu : (pre ++ [v] ++ suf)[idx]? with
        | none =>
          rw [State.lookup_append_none (by simpa [hlook_abs_r] using hu)] at hlook_app
          cases hlook_app
        | some u =>
          have hlook_u : u.lookup vh = some (.loanMut ℓ τ) := by
            have hlook_root : Ω₁_r.lookup (.abs A.absId idx) = some u := by
              rw [hlook_abs_r, hu]
            have h1 := State.lookup_append hlook_root vh
            rw [h1] at hlook_app
            exact hlook_app
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by
            rw [hlook_abs_r, hu]
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
          have hlen_r : idx < (pre ++ [v] ++ suf).length :=
            (List.getElem?_eq_some_iff.mp hu).1
          by_cases hne_idx : idx = pre.length
          · subst hne_idx
            rw [List.getElem?_append_mid pre suf v] at hu
            injection hu with heq_u; subst heq_u
            have hv_r_noBor : v_r.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_hasPlainTy (hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append]))
            have hu'_noBor : u'.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_update hplain hv_r_noBor hu'_upd
            have hu_l : (pre ++ [w] ++ suf)[pre.length]? = some w :=
              List.getElem?_append_mid pre suf w
            have hlook_w_l : Ω₁_l.lookup (.abs A.absId pre.length) = some w := by
              simp only [State.lookup, hA₁, hvals, hu_l]
            have hlen_l : pre.length < A.vals.length :=
              (List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)).1
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
            have hΩ'_r_eq : Ω'_r = Ω₁_l.updateAbsVals A.absId (pre ++ [u'] ++ suf) := by
              subst hupd_abs_r
              rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, List.set_append_mid]
            rcases hw with rfl | rfl
            · let h_l := ((Hole.abs A.absId pre.length).step .left).append vh
              have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .left) = some v := by
                rw [State.lookup, hlook_w_l]
              have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_step_l vh, hlook_u]
              have hin_l : h_l.insideAbs = Bool.true := by
                simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
              have hdisj_l : h_l.Disjoint h_borrow :=
                Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.left u' τ_s] ++ suf)
              have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
                rw [State.update_append hlook_step_l vh hu'_upd]
                simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
                rw [hvals, List.set_append_mid]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.left u' τ_s] ++ suf } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.left u' τ_s] ++ suf)
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [u'] ++ suf) := by
                rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn; simp only [h_l, Hole.absId?, Hole.absId?_append]; exact huniq
              have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
                hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs_l huniq_l
                (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r
                (by dsimp [h_l]; simp [Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root]) hlmt_pre
                (fun b => hΩ'_r_eq' ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l (by simp [Val.activeLoansMutTyped]) b)
                fun ρ'_l _ => hΩ'_r_eq' ▸ StateRelMEnv.absDeconstructSum
                  (S_l := S_l.stepTo Ω'_l ρ'_l) (A := { A with vals := pre ++ [.left u' τ_s] ++ suf })
                  hA'_l (Or.inl rfl) rfl hu'_noBor huniq'_l
            · let h_l := ((Hole.abs A.absId pre.length).step .right).append vh
              have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .right) = some v := by
                rw [State.lookup, hlook_w_l]
              have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_step_l vh, hlook_u]
              have hin_l : h_l.insideAbs = Bool.true := by
                simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
              have hdisj_l : h_l.Disjoint h_borrow :=
                Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.right u' τ_s] ++ suf)
              have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
                rw [State.update_append hlook_step_l vh hu'_upd]
                simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
                rw [hvals, List.set_append_mid]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.right u' τ_s] ++ suf } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.right u' τ_s] ++ suf)
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [u'] ++ suf) := by
                rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn; simp only [h_l, Hole.absId?, Hole.absId?_append]; exact huniq
              have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
                hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs_l huniq_l
                (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r
                (by dsimp [h_l]; simp [Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root]) hlmt_pre
                (fun b => hΩ'_r_eq' ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l (by simp [Val.activeLoansMutTyped]) b)
                fun ρ'_l _ => hΩ'_r_eq' ▸ StateRelMEnv.absDeconstructSum
                  (S_l := S_l.stepTo Ω'_l ρ'_l) (A := { A with vals := pre ++ [.right u' τ_s] ++ suf })
                  hA'_l (Or.inr rfl) rfl hu'_noBor huniq'_l
          · have hu_l : (pre ++ [w] ++ suf)[idx]? = some u := by
              rw [List.getElem?_append_ne_mid pre suf w v idx hne_idx, hu]
            have hlook_abs_l : Ω₁_l.lookup (.abs A.absId idx) = some u := by
              simp only [State.lookup, hA₁, hvals, hu_l]
            have hloan_1l : Ω₁_l.lookup ((Hole.abs A.absId idx).append vh) = some (.loanMut ℓ τ) := by
              rw [State.lookup_append hlook_abs_l vh, hlook_u]
            have hdisj_l : ((Hole.abs A.absId idx).append vh).Disjoint h_borrow := by
              have hin_l : ((Hole.abs A.absId idx).append vh).insideAbs = Bool.true := by
                simp [Hole.insideAbs, Hole.insideAbs_append]
              exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
            have hloan_l : Ω_l.lookup ((Hole.abs A.absId idx).append vh) = some (.loanMut ℓ τ) := by
              rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
            have hupd_abs_l : Ω₁_l.update ((Hole.abs A.absId idx).append vh) v_r =
                Ω₁_l.update (.abs A.absId idx) u' :=
              State.update_append hlook_abs_l vh hu'_upd
            have hlen_l : idx < A.vals.length := by
              have h := List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)
              exact h.1
            have hupd_idx_l : Ω₁_l.update (.abs A.absId idx) u' =
                some (Ω₁_l.updateAbsVals A.absId (A.vals.set idx u')) := by
              simp only [State.update, hA₁, hlen_l, ↓reduceIte]
            obtain ⟨pre', suf', hset_w, hset_v⟩ := List.set_append_ne_mid pre suf w v u' idx hne_idx
            let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [w] ++ suf')
            have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx).append vh) v_r = some Ω'_l := by
              rw [hupd_abs_l, hupd_idx_l]
              simp only [Option.some.injEq, Ω'_l]
              rw [hvals, hset_w]
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
            have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ [v] ++ suf') := by
              subst hupd_abs_r
              rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
              rw [hset_v]
            have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [w] ++ suf' } :=
              State.findAbs?_updateAbsVals_self hA (pre' ++ [w] ++ suf')
            have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
              dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
              rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                  State.countP_absId_eq_of_update A.absId hupd₁_l']
              exact huniq
            have huniq_l : ((Hole.abs A.absId idx).append vh).UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn; simp only [Hole.absId?, Hole.absId?_append]; exact huniq
            exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
              hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs huniq_l
              (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r rfl hlmt_pre
              (fun b => hΩ'_r_eq ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l
                (by rcases hw with rfl | rfl <;> simp [Val.activeLoansMutTyped]) b)
              fun ρ'_l _ => hΩ'_r_eq ▸ StateRelMEnv.absDeconstructSum
                (S_l := S_l.stepTo Ω'_l ρ'_l) (A := { A with vals := pre' ++ [w] ++ suf' })
                hA'_l hw rfl hplain huniq'_l
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hne_bor : h_borrow.absId? ≠ some A.absId := by
        rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [v] ++ suf) hne_loan hupd₂_l
      rw [← hΩ₁_r_eq, hupd₂] at hupd₂_r'
      injection hupd₂_r' with h'_eq; subst h'_eq
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd₁_l', hloan_1l]
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        have hne_root : h_loan.root.absId? ≠ some A.absId := by
          rwa [← Hole.absId?_eq_root_absId?]
        rw [State.findAbs?_of_update_ne_root_absId hne_root hupd₂_l]
        have hne_bor_root : h_borrow.root.absId? ≠ some A.absId :=
          Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
        rw [State.findAbs?_of_update_ne_root_absId hne_bor_root hupd₁_l']
        exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
        rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
            State.countP_absId_eq_of_update A.absId hupd₁_l']
        exact huniq
      have huniq_l : h_loan.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan; dsimp only at huniq_loan ⊢
          rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
      exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
        hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs huniq_l
        (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r rfl hlmt_pre
        (SameFindAbsLoansMut.of_updateAbsVals hA'_l
          (by rw [hvals]; rcases hw with rfl | rfl <;> simp [Val.activeLoansMutTyped]))
        fun ρ'_l _ => StateRelMEnv.absDeconstructSum
          (S_l := S_l.stepTo Ω'_l ρ'_l) hA'_l hw hvals hplain huniq'_l


private theorem getElem?_append_dup2_ne {α : Type} (pre suf : List α) (b₁ b₂ : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    (pre ++ [b₁, b₂] ++ suf)[idx_l]? = (pre ++ [b₁] ++ suf)[idx]? := by
  dsimp only
  by_cases hlt : idx < pre.length
  · have h1 := List.getElem?_append_pair_ne pre suf b₁ b₁ b₂ idx (by omega) (by omega)
    simpa [hlt] using h1
  · have hlt' : ¬ idx + 1 < pre.length := by omega
    have h1 := List.getElem?_append_pair_ne pre suf b₁ b₁ b₂ (idx + 1) (by omega) (by omega)
    simpa [hlt, hlt'] using h1

private theorem set_append_dup2_ne {α : Type} (pre suf : List α) (b₁ b₂ u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    ∃ pre' suf',
      (pre ++ [b₁, b₂] ++ suf).set idx_l u = pre' ++ [b₁, b₂] ++ suf' ∧
      (pre ++ [b₁] ++ suf).set idx u = pre' ++ [b₁] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · obtain ⟨pre', suf', hw, hv⟩ := List.set_append_pair_ne pre suf b₁ b₁ b₂ u idx (by omega) (by omega)
    simp only [hlt, ↓reduceIte] at hw ⊢
    exact ⟨pre', suf', hv, hw⟩
  · have hlt' : ¬ idx + 1 < pre.length := by omega
    obtain ⟨pre', suf', hw, hv⟩ := List.set_append_pair_ne pre suf b₁ b₁ b₂ u (idx + 1) (by omega) (by omega)
    simp only [hlt, hlt', ↓reduceIte, Nat.add_sub_cancel] at hw ⊢
    exact ⟨pre', suf', hv, hw⟩

theorem endMutBorrow_comm_absEndDupSharedBorrow
    {S_l : EnvState} {Ω₁_r Ω'_r : State} {A : RegionAbs} {ℓ_d : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf)
    (hloan_d : ∃ h_d v_d, S_l.lookup h_d = some (.loanShr ℓ_d v_d))
    (huniq : S_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val} {ρ'_r : HLLCEnv}
    (hloan : (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)) Ω'_r h_loan h_borrow ℓ τ v_r S_l.ρ ρ'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)))
    (hty : EqUpToRegions (stateValTy (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)) v_r) τ) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  let Ω_l := S_l.Ω
  let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)
  have hS_r : (S_l.stepTo Ω_r S_l.ρ).WF :=
    (StateRelEnv.absEndDupSharedBorrow hA hvals hloan_d huniq).preserves_wf hS_l
  have hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
  have hlmt_pre : ∀ b, SameFindAbsLoansMut Ω_l Ω_r b :=
    SameFindAbsLoansMut.of_updateAbsVals hA (by rw [hvals]; simp [Val.activeLoansMutTyped])
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · have henv : Ω_r.env = Ω_l.env := rfl
    have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    obtain ⟨hupd₂_l, habs₂⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
    obtain ⟨h_d, v_d, hlook_d⟩ := hloan_d
    have hdisj_loan_bor : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan_l hbor_l hvalid
    have hloan_1l : ({ Ω₁_r with abs := Ω_l.abs } : State).lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨v'_d, hlook'_d⟩ := endMutBorrow_exists_loanShr_after hlook_d hbor_l hvalid hupd₁_l hloan_1l hupd₂_l
    have hA' : ({ Ω'_r with abs := Ω_l.abs } : State).findAbs? A.absId = some A := hA
    have huniq' : ({ Ω'_r with abs := Ω_l.abs } : State).UniqueAbsAt A.absId := huniq
    have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf) = Ω'_r := by
      apply State.ext; · intro _; rfl
      · simp only [State.updateAbsVals]; exact (habs₂.trans habs₁).symm
    exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
      hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize_r hplain_abs
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
      (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r rfl hlmt_pre
      (fun b => hΩ'_eq ▸ SameFindAbsLoansMut.of_updateAbsVals hA' (by rw [hvals]; simp [Val.activeLoansMutTyped]) b)
      fun ρ'_l _ => hΩ'_eq ▸ StateRelMEnv.absEndDupSharedBorrow
        (S_l := S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l) hA' hvals ⟨h_d, v'_d, hlook'_d⟩ huniq'
  · have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf) := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    by_cases hloan_in_A : h_loan.absId? = some A.absId
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      cases hr : h_loan.root with
      | id i =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        cases h_root
      | abs a idx =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        simp only [HoleRoot.absId?, Option.some.injEq] at h_root
        subst h_root
        rw [hr] at h_eq
        simp only [Hole.ofRoot] at h_eq
        subst h_eq
        have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ [.borrowShr ℓ_d τ₁] ++ suf } := by
          rw [hΩ₁_r_eq]
          exact State.findAbs?_updateAbsVals_self hA (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        have hlook_app := hloan_1r
        cases hu : (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)[idx]? with
        | none =>
          rw [State.lookup_append_none (by simpa [hlook_abs_r] using hu)] at hlook_app
          cases hlook_app
        | some u =>
          have hlook_u : u.lookup vh = some (.loanMut ℓ τ) := by
            have hlook_root : Ω₁_r.lookup (.abs A.absId idx) = some u := by
              rw [hlook_abs_r, hu]
            have h1 := State.lookup_append hlook_root vh
            rw [h1] at hlook_app
            exact hlook_app
          have hne_idx : idx ≠ pre.length := by
            intro heq_idx
            have h_get : (pre ++ [Val.borrowShr ℓ_d τ₁] ++ suf)[pre.length]? = some (.borrowShr ℓ_d τ₁) := by
              have hlen : pre.length < (pre ++ [Val.borrowShr ℓ_d τ₁]).length := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [List.getElem?_append_left hlen]
              have hlen' : pre.length ≤ pre.length := by omega
              rw [List.getElem?_append_right hlen']
              simp
            rw [heq_idx, h_get] at hu
            injection hu with heq_u; subst heq_u
            exact not_lookup_loanMut_of_borrowShr hlook_u
          let idx_l := if idx < pre.length then idx else idx + 1
          have hu_l : (pre ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf)[idx_l]? = some u := by
            rw [getElem?_append_dup2_ne pre suf (.borrowShr ℓ_d τ₁) (.borrowShr ℓ_d τ₂) idx hne_idx, hu]
          have hlook_abs_l : Ω₁_l.lookup (.abs A.absId idx_l) = some u := by
            simp only [State.lookup, hA₁, hvals, hu_l]
          have hloan_1l : Ω₁_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
            rw [State.lookup_append hlook_abs_l vh, hlook_u]
          have hdisj_l : ((Hole.abs A.absId idx_l).append vh).Disjoint h_borrow := by
            have hin_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true := by
              simp [Hole.insideAbs, Hole.insideAbs_append]
            exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
          have hloan_l : Ω_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
            rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by
            rw [hlook_abs_r, hu]
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
          have hupd_abs_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r =
              Ω₁_l.update (.abs A.absId idx_l) u' :=
            State.update_append hlook_abs_l vh hu'_upd
          have hlen_l : idx_l < A.vals.length := by
            have h := List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)
            exact h.1
          have hupd_idx_l : Ω₁_l.update (.abs A.absId idx_l) u' =
              some (Ω₁_l.updateAbsVals A.absId (A.vals.set idx_l u')) := by
            simp only [State.update, hA₁, hlen_l, ↓reduceIte]
          obtain ⟨pre', suf', hset_l, hset_r⟩ := set_append_dup2_ne pre suf (.borrowShr ℓ_d τ₁) (.borrowShr ℓ_d τ₂) u' idx hne_idx
          let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf')
          have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r = some Ω'_l := by
            rw [hupd_abs_l, hupd_idx_l]
            simp only [Option.some.injEq, Ω'_l]
            rw [hvals, hset_l]
          have hlen_r : idx < (pre ++ [Val.borrowShr ℓ_d τ₁] ++ suf).length := by
            have h := List.getElem?_eq_some_iff.mp hu
            exact h.1
          have hupd_step : Ω₁_r.update (.abs A.absId idx) u' =
              some (Ω₁_r.updateAbsVals A.absId ((pre ++ [Val.borrowShr ℓ_d τ₁] ++ suf).set idx u')) := by
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte]
          rw [hupd_step] at hupd_abs_r
          injection hupd_abs_r with hupd_abs_r'
          have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ_d τ₁] ++ suf') := by
            subst hupd_abs_r'
            rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
            rw [hset_r]
          have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf' } :=
            State.findAbs?_updateAbsVals_self hA₁ (pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf')
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
            rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                State.countP_absId_eq_of_update A.absId hupd₁_l']
            exact huniq
          obtain ⟨h_d, v_d, hlook_d⟩ := hloan_d
          obtain ⟨v'_d, hlook'_d⟩ := endMutBorrow_exists_loanShr_after hlook_d hbor_l hvalid hupd₁_l' hloan_1l hupd₂_l
          have huniq_l : ((Hole.abs A.absId idx_l).append vh).UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn; simp only [Hole.absId?, Hole.absId?_append]; exact huniq
          have hplain_abs_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
            fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
          exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
            hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs_l huniq_l
            (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r
            (by simp [Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root, HoleRoot.absId?]) hlmt_pre
            (fun b => hΩ'_r_eq ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l (by simp [Val.activeLoansMutTyped]) b)
            fun ρ'_l _ => hΩ'_r_eq ▸ StateRelMEnv.absEndDupSharedBorrow
              (S_l := S_l.stepTo Ω'_l ρ'_l)
              (A := { A with vals := pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf' })
              hA'_l rfl ⟨h_d, v'_d, hlook'_d⟩ huniq'_l
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hne_bor : h_borrow.absId? ≠ some A.absId := by
        rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [.borrowShr ℓ_d τ₁] ++ suf) hne_loan hupd₂_l
      rw [← hΩ₁_r_eq, hupd₂] at hupd₂_r'
      injection hupd₂_r' with h'_eq; subst h'_eq
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd₁_l', hloan_1l]
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        have hne_root : h_loan.root.absId? ≠ some A.absId := by
          rwa [← Hole.absId?_eq_root_absId?]
        rw [State.findAbs?_of_update_ne_root_absId hne_root hupd₂_l]
        have hne_bor_root : h_borrow.root.absId? ≠ some A.absId :=
          Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
        rw [State.findAbs?_of_update_ne_root_absId hne_bor_root hupd₁_l']
        exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
        rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
            State.countP_absId_eq_of_update A.absId hupd₁_l']
        exact huniq
      obtain ⟨h_d, v_d, hlook_d⟩ := hloan_d
      obtain ⟨v'_d, hlook'_d⟩ := endMutBorrow_exists_loanShr_after hlook_d hbor_l hvalid hupd₁_l' hloan_1l hupd₂_l
      have huniq_l : h_loan.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan; dsimp only at huniq_loan ⊢
          rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
      exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
        hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs huniq_l
        (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r rfl hlmt_pre
        (SameFindAbsLoansMut.of_updateAbsVals hA'_l (by rw [hvals]; simp [Val.activeLoansMutTyped]))
        fun ρ'_l _ => StateRelMEnv.absEndDupSharedBorrow
          (S_l := S_l.stepTo Ω'_l ρ'_l) hA'_l hvals ⟨h_d, v'_d, hlook'_d⟩ huniq'_l


theorem endMutBorrow_comm_absDeconstructPair
    {S_l : EnvState} {Ω₁_r Ω'_r : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : S_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val} {ρ'_r : HLLCEnv}
    (hloan : (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) Ω'_r h_loan h_borrow ℓ τ v_r S_l.ρ ρ'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)))
    (hty : EqUpToRegions (stateValTy (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) v_r) τ) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  let Ω_l := S_l.Ω
  let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)
  have hS_r : (S_l.stepTo Ω_r S_l.ρ).WF :=
    (StateRelEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq).preserves_wf hS_l
  have hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
  have hlmt_pre : ∀ b, SameFindAbsLoansMut Ω_l Ω_r b :=
    SameFindAbsLoansMut.of_updateAbsVals hA (by rw [hvals]; simp [Val.activeLoansMutTyped, List.append_assoc])
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · exact endMutBorrow_comm_abs_only_same_env hS_l hS'_r
      hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs hty rfl happly_r
      fun ρ'_l => StateRelMEnv.absDeconstructPair
        (S_l := S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l) hA hvals hplain₀ hplain₁ huniq
  · have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf) := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    by_cases hloan_in_A : h_loan.absId? = some A.absId
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      cases hr : h_loan.root with
      | id i =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        cases h_root
      | abs a idx =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        simp only [HoleRoot.absId?, Option.some.injEq] at h_root
        subst h_root
        rw [hr] at h_eq
        simp only [Hole.ofRoot] at h_eq
        subst h_eq
        have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ [v₀, v₁] ++ suf } := by
          rw [hΩ₁_r_eq]
          exact State.findAbs?_updateAbsVals_self hA (pre ++ [v₀, v₁] ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ [v₀, v₁] ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        have hlook_app := hloan_1r
        cases hu : (pre ++ [v₀, v₁] ++ suf)[idx]? with
        | none =>
          rw [State.lookup_append_none (by simpa [hlook_abs_r] using hu)] at hlook_app
          cases hlook_app
        | some u =>
          have hlook_u : u.lookup vh = some (.loanMut ℓ τ) := by
            have hlook_root : Ω₁_r.lookup (.abs A.absId idx) = some u := by
              rw [hlook_abs_r, hu]
            have h1 := State.lookup_append hlook_root vh
            rw [h1] at hlook_app
            exact hlook_app
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by
            rw [hlook_abs_r, hu]
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
          have hlen_r : idx < (pre ++ [v₀, v₁] ++ suf).length :=
            (List.getElem?_eq_some_iff.mp hu).1
          by_cases hne_idx₀ : idx = pre.length
          · subst hne_idx₀
            rw [List.getElem?_append_pair_fst pre suf v₀ v₁] at hu
            injection hu with heq_u; subst heq_u
            have hv_r_noBor : v_r.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_hasPlainTy (hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append]))
            have hu'_noBor : u'.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_update hplain₀ hv_r_noBor hu'_upd
            have hu_l : (pre ++ [Val.pair v₀ v₁] ++ suf)[pre.length]? = some (Val.pair v₀ v₁) :=
              List.getElem?_append_mid pre suf (Val.pair v₀ v₁)
            have hlook_w_l : Ω₁_l.lookup (.abs A.absId pre.length) = some (Val.pair v₀ v₁) := by
              simp only [State.lookup, hA₁, hvals, hu_l]
            have hlen_l : pre.length < A.vals.length :=
              (List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)).1
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
            have hΩ'_r_eq : Ω'_r = Ω₁_l.updateAbsVals A.absId (pre ++ [u', v₁] ++ suf) := by
              subst hupd_abs_r
              rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, List.set_append_pair_fst]
            let h_l := ((Hole.abs A.absId pre.length).step .fst).append vh
            have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .fst) = some v₀ := by
              rw [State.lookup, hlook_w_l]
            have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
              rw [State.lookup_append hlook_step_l vh, hlook_u]
            have hin_l : h_l.insideAbs = Bool.true := by
              simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
            have hdisj_l : h_l.Disjoint h_borrow :=
              Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
            have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
              rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
            let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.pair u' v₁] ++ suf)
            have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
              rw [State.update_append hlook_step_l vh hu'_upd]
              simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
              rw [hvals, List.set_append_mid]
            have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.pair u' v₁] ++ suf } :=
              State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.pair u' v₁] ++ suf)
            have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
              dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
              rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                  State.countP_absId_eq_of_update A.absId hupd₁_l']
              exact huniq
            have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [u', v₁] ++ suf) := by
              rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
            have huniq_l : h_l.UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn; simp only [h_l, Hole.absId?, Hole.absId?_append]; exact huniq
            have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
              fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
            exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
              hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs_l huniq_l
              (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r
              (by dsimp [h_l]; simp [Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root, HoleRoot.absId?]) hlmt_pre
              (fun b => hΩ'_r_eq' ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l
                (by simp [Val.activeLoansMutTyped, List.append_assoc]) b)
              fun ρ'_l _ => hΩ'_r_eq' ▸ StateRelMEnv.absDeconstructPair
                (S_l := S_l.stepTo Ω'_l ρ'_l) (A := { A with vals := pre ++ [.pair u' v₁] ++ suf })
                hA'_l rfl hu'_noBor hplain₁ huniq'_l
          · by_cases hne_idx₁ : idx = pre.length + 1
            · subst hne_idx₁
              rw [List.getElem?_append_pair_snd pre suf v₀ v₁] at hu
              injection hu with heq_u; subst heq_u
              have hv_r_noBor : v_r.hasNoBorrows = Bool.true :=
                Val.hasNoBorrows_of_hasPlainTy (hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append]))
              have hu'_noBor : u'.hasNoBorrows = Bool.true :=
                Val.hasNoBorrows_of_update hplain₁ hv_r_noBor hu'_upd
              have hu_l : (pre ++ [Val.pair v₀ v₁] ++ suf)[pre.length]? = some (Val.pair v₀ v₁) :=
                List.getElem?_append_mid pre suf (Val.pair v₀ v₁)
              have hlook_w_l : Ω₁_l.lookup (.abs A.absId pre.length) = some (Val.pair v₀ v₁) := by
                simp only [State.lookup, hA₁, hvals, hu_l]
              have hlen_l : pre.length < A.vals.length :=
                (List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)).1
              simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
              have hΩ'_r_eq : Ω'_r = Ω₁_l.updateAbsVals A.absId (pre ++ [v₀, u'] ++ suf) := by
                subst hupd_abs_r
                rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, List.set_append_pair_snd]
              let h_l := ((Hole.abs A.absId pre.length).step .snd).append vh
              have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .snd) = some v₁ := by
                rw [State.lookup, hlook_w_l]
              have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_step_l vh, hlook_u]
              have hin_l : h_l.insideAbs = Bool.true := by
                simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
              have hdisj_l : h_l.Disjoint h_borrow :=
                Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.pair v₀ u'] ++ suf)
              have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
                rw [State.update_append hlook_step_l vh hu'_upd]
                simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
                rw [hvals, List.set_append_mid]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.pair v₀ u'] ++ suf } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.pair v₀ u'] ++ suf)
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [v₀, u'] ++ suf) := by
                rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn; simp only [h_l, Hole.absId?, Hole.absId?_append]; exact huniq
              have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
                hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs_l huniq_l
                (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r
                (by dsimp [h_l]; simp [Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root, HoleRoot.absId?]) hlmt_pre
                (fun b => hΩ'_r_eq' ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l
                  (by simp [Val.activeLoansMutTyped, List.append_assoc]) b)
                fun ρ'_l _ => hΩ'_r_eq' ▸ StateRelMEnv.absDeconstructPair
                  (S_l := S_l.stepTo Ω'_l ρ'_l) (A := { A with vals := pre ++ [.pair v₀ u'] ++ suf })
                  hA'_l rfl hplain₀ hu'_noBor huniq'_l
            · let idx_l := if idx < pre.length then idx else idx - 1
              have hu_l : (pre ++ [.pair v₀ v₁] ++ suf)[idx_l]? = some u := by
                rw [← List.getElem?_append_pair_ne pre suf (.pair v₀ v₁) v₀ v₁ idx hne_idx₀ hne_idx₁, hu]
              have hlook_abs_l : Ω₁_l.lookup (.abs A.absId idx_l) = some u := by
                simp only [State.lookup, hA₁, hvals, hu_l]
              have hloan_1l : Ω₁_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_abs_l vh, hlook_u]
              have hdisj_l : ((Hole.abs A.absId idx_l).append vh).Disjoint h_borrow := by
                have hin_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true := by
                  simp [Hole.insideAbs, Hole.insideAbs_append]
                exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              have hupd_abs_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r =
                  Ω₁_l.update (.abs A.absId idx_l) u' :=
                State.update_append hlook_abs_l vh hu'_upd
              have hlen_l : idx_l < A.vals.length := by
                have h := List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)
                exact h.1
              have hupd_idx_l : Ω₁_l.update (.abs A.absId idx_l) u' =
                  some (Ω₁_l.updateAbsVals A.absId (A.vals.set idx_l u')) := by
                simp only [State.update, hA₁, hlen_l, ↓reduceIte]
              obtain ⟨pre', suf', hset_w, hset_v⟩ := List.set_append_pair_ne pre suf (.pair v₀ v₁) v₀ v₁ u' idx hne_idx₀ hne_idx₁
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [.pair v₀ v₁] ++ suf')
              have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r = some Ω'_l := by
                rw [hupd_abs_l, hupd_idx_l]
                simp only [Option.some.injEq, Ω'_l]
                rw [hvals, hset_w]
              simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
              have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ [v₀, v₁] ++ suf') := by
                subst hupd_abs_r
                rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
                rw [hset_v]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [.pair v₀ v₁] ++ suf' } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre' ++ [.pair v₀ v₁] ++ suf')
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have huniq_l : ((Hole.abs A.absId idx_l).append vh).UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn; simp only [Hole.absId?, Hole.absId?_append]; exact huniq
              have hplain_abs_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
                hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs_l huniq_l
                (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r
                (by simp [Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root, HoleRoot.absId?]) hlmt_pre
                (fun b => hΩ'_r_eq ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l
                  (by simp [Val.activeLoansMutTyped, List.append_assoc]) b)
                fun ρ'_l _ => hΩ'_r_eq ▸ StateRelMEnv.absDeconstructPair
                  (S_l := S_l.stepTo Ω'_l ρ'_l) (A := { A with vals := pre' ++ [.pair v₀ v₁] ++ suf' })
                  hA'_l rfl hplain₀ hplain₁ huniq'_l
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hne_bor : h_borrow.absId? ≠ some A.absId := by
        rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [v₀, v₁] ++ suf) hne_loan hupd₂_l
      rw [← hΩ₁_r_eq, hupd₂] at hupd₂_r'
      injection hupd₂_r' with h'_eq; subst h'_eq
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd₁_l', hloan_1l]
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        have hne_root : h_loan.root.absId? ≠ some A.absId := by
          rwa [← Hole.absId?_eq_root_absId?]
        rw [State.findAbs?_of_update_ne_root_absId hne_root hupd₂_l]
        have hne_bor_root : h_borrow.root.absId? ≠ some A.absId :=
          Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
        rw [State.findAbs?_of_update_ne_root_absId hne_bor_root hupd₁_l']
        exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
        rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
            State.countP_absId_eq_of_update A.absId hupd₁_l']
        exact huniq
      have huniq_l : h_loan.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan; dsimp only at huniq_loan ⊢
          rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
      exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
        hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs huniq_l
        (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r rfl hlmt_pre
        (SameFindAbsLoansMut.of_updateAbsVals hA'_l (by rw [hvals]; simp [Val.activeLoansMutTyped, List.append_assoc]))
        fun ρ'_l _ => StateRelMEnv.absDeconstructPair
          (S_l := S_l.stepTo Ω'_l ρ'_l) hA'_l hvals hplain₀ hplain₁ huniq'_l

theorem Val.update_loanShr_is_loanShr (ℓ : Loan) (w : Val) (vh : ValHole) (z : Val) {v' : Val}
    (hupd : (Val.loanShr ℓ w).update vh z = some v') (hne : vh ≠ .here) :
    ∃ w', v' = Val.loanShr ℓ w' := by
  induction vh generalizing z v' with
  | here => contradiction
  | step vh' δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here =>
        simp [Val.lookup] at heq
        obtain ⟨rfl, -⟩ := heq
        simp [Val.update] at hupd
        subst hupd
        exact ⟨_, rfl⟩
      | step _ _ => exact ih _ hupd (by intro h; cases h)

theorem loanShr_mem_set_of_mem {vals : List Val} {ℓ : Loan} {v : Val}
    (hmem : Val.loanShr ℓ v ∈ vals) {idx : Nat} {u u' : Val}
    (hget : vals[idx]? = some u)
    (hshr : ∀ ℓ' w, u = Val.loanShr ℓ' w → ∃ w', u' = Val.loanShr ℓ' w') :
    ∃ v_star, Val.loanShr ℓ v_star ∈ vals.set idx u' := by
  have hlt : idx < vals.length := by
    cases h : vals[idx]? with
    | none => rw [h] at hget; contradiction
    | some _ => exact List.getElem?_eq_some_iff.mp h |>.1
  have hlt_set : idx < (vals.set idx u').length := by simpa using hlt
  by_cases heq : u = Val.loanShr ℓ v
  · obtain ⟨w', hw'⟩ := hshr ℓ v heq
    subst hw'
    refine ⟨w', ?_⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, hlt_set, List.getElem_set_self hlt_set⟩
  · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hkid : idx = k
    · subst hkid
      have : vals[idx]? = some (Val.loanShr ℓ v) := by simp [List.getElem?_eq_getElem hk_lt, hk_eq]
      rw [hget] at this
      injection this with this
      contradiction
    · refine ⟨v, ?_⟩
      rw [List.mem_iff_getElem]
      have hk_lt_set : k < (vals.set idx u').length := by simpa using hk_lt
      refine ⟨k, hk_lt_set, ?_⟩
      rw [List.getElem_set_ne hkid hk_lt_set]
      exact hk_eq

theorem list_set_middle_left {α : Type} (pre suf : List α) (x : α) (idx : Nat) (u' : α) (hlt : idx < pre.length) :
    (pre ++ [x] ++ suf)[idx]? = pre[idx]? ∧
    (pre ++ [x] ++ suf).set idx u' = (pre.set idx u') ++ [x] ++ suf ∧
    idx < (pre ++ [x] ++ suf).length ∧
    (pre ++ suf).set idx u' = pre.set idx u' ++ suf := by
  have : pre ++ [x] ++ suf = pre ++ ([x] ++ suf) := by simp
  have hget : (pre ++ [x] ++ suf)[idx]? = pre[idx]? := by rw [this, List.getElem?_append_left hlt]
  have hset : (pre ++ [x] ++ suf).set idx u' = (pre.set idx u') ++ [x] ++ suf := by
    rw [this, List.set_append_left _ _ hlt]
    simp
  refine ⟨hget, hset, by simp only [List.length_append, List.length_singleton]; omega, List.set_append_left _ _ hlt⟩

theorem list_set_middle_right {α : Type} (pre suf : List α) (x : α) (idx : Nat) (u' : α) (hle : pre.length ≤ idx)
    (hlt : idx - pre.length < suf.length) :
    (pre ++ [x] ++ suf)[idx + 1]? = suf[idx - pre.length]? ∧
    (pre ++ [x] ++ suf).set (idx + 1) u' = pre ++ [x] ++ (suf.set (idx - pre.length) u') ∧
    idx + 1 < (pre ++ [x] ++ suf).length ∧
    (pre ++ suf).set idx u' = pre ++ (suf.set (idx - pre.length) u') := by
  have : pre ++ [x] ++ suf = pre ++ ([x] ++ suf) := by simp
  have hget : (pre ++ [x] ++ suf)[idx + 1]? = suf[idx - pre.length]? := by
    rw [this, List.getElem?_append_right (by omega)]
    have : idx + 1 - pre.length = (idx - pre.length) + 1 := by omega
    rw [this]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
  have hset : (pre ++ [x] ++ suf).set (idx + 1) u' = pre ++ [x] ++ (suf.set (idx - pre.length) u') := by
    rw [this, List.set_append_right _ _ (by omega)]
    have : idx + 1 - pre.length = (idx - pre.length) + 1 := by omega
    rw [this]
    simp only [List.cons_append, List.nil_append, List.set_cons_succ]
    simp
  refine ⟨hget, hset, by simp only [List.length_append, List.length_singleton]; omega, List.set_append_right _ _ hle⟩

private theorem Val.activeLoansMutTyped_of_hasNoLoansOrBorrows {v : Val}
    (hp : v.hasNoLoansOrBorrows = Bool.true) : v.activeLoansMutTyped = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.activeLoansMutTyped]

private theorem clear_getElem?_and_set {α : Type} (pre suf : List α) (x u u' : α) (idx : Nat)
    (hu : (pre ++ suf)[idx]? = some u) :
    let idx_l := if idx < pre.length then idx else idx + 1
    (pre ++ [x] ++ suf)[idx_l]? = some u ∧
    ∃ pre' suf',
      (pre ++ [x] ++ suf).set idx_l u' = pre' ++ [x] ++ suf' ∧
      (pre ++ suf).set idx u' = pre' ++ suf' := by
  have hlen : idx < (pre ++ suf).length := (List.getElem?_eq_some_iff.mp hu).1
  dsimp only
  by_cases hlt : idx < pre.length
  · obtain ⟨hget, hset, _, hset_r⟩ := list_set_middle_left pre suf x idx u' hlt
    rw [List.getElem?_append_left hlt] at hu
    simp only [hlt, ↓reduceIte]
    exact ⟨hget.trans hu, pre.set idx u', suf, hset, hset_r⟩
  · have hle : pre.length ≤ idx := by omega
    have hlt_s : idx - pre.length < suf.length := by simp only [List.length_append] at hlen; omega
    obtain ⟨hget, hset, _, hset_r⟩ := list_set_middle_right pre suf x idx u' hle hlt_s
    rw [List.getElem?_append_right hle] at hu
    simp only [hlt, ↓reduceIte]
    exact ⟨hget.trans hu, pre, suf.set (idx - pre.length) u', hset, hset_r⟩

theorem endMutBorrow_comm_absClearValue
    {S_l : EnvState} {Ω₁_r Ω'_r : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : S_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val} {ρ'_r : HLLCEnv}
    (hloan : (S_l.Ω.updateAbsVals A.absId (pre ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (S_l.Ω.updateAbsVals A.absId (pre ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (S_l.Ω.updateAbsVals A.absId (pre ++ suf)).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) Ω'_r h_loan h_borrow ℓ τ v_r S_l.ρ ρ'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (S_l.Ω.updateAbsVals A.absId (pre ++ suf)))
    (hty : EqUpToRegions (stateValTy (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) v_r) τ) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  let Ω_l := S_l.Ω
  let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ suf)
  have hS_r : (S_l.stepTo Ω_r S_l.ρ).WF :=
    (StateRelEnv.absClearValue hA hplain hvals huniq).preserves_wf hS_l
  have hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
  have hv_lmt := Val.activeLoansMutTyped_of_hasNoLoansOrBorrows hplain
  have hlmt_pre : ∀ b, SameFindAbsLoansMut Ω_l Ω_r b :=
    SameFindAbsLoansMut.of_updateAbsVals hA (by rw [hvals]; simp [hv_lmt])
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · exact endMutBorrow_comm_abs_only_same_env hS_l hS'_r
      hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs hty rfl happly_r
      fun ρ'_l => StateRelMEnv.absClearValue
        (S_l := S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l) hA hplain hvals huniq
  · have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ suf) := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow := disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    by_cases hloan_in_A : h_loan.absId? = some A.absId
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      cases hr : h_loan.root with
      | id _ => rw [Hole.absId?_eq_root_absId?, hr] at hloan_in_A; cases hloan_in_A
      | abs a idx =>
        rw [Hole.absId?_eq_root_absId?, hr] at hloan_in_A
        simp only [HoleRoot.absId?, Option.some.injEq] at hloan_in_A; subst hloan_in_A
        rw [hr] at h_eq; simp only [Hole.ofRoot] at h_eq; subst h_eq
        have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ suf } := by
          rw [hΩ₁_r_eq]; exact State.findAbs?_updateAbsVals_self hA (pre ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        cases hu : (pre ++ suf)[idx]? with
        | none =>
          rw [State.lookup_append_none (by simpa [hlook_abs_r] using hu)] at hloan_1r; cases hloan_1r
        | some u =>
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by rw [hlook_abs_r, hu]
          have hlook_u : u.lookup vh = some (.loanMut ℓ τ) := by
            rwa [State.lookup_append hlook_abs_r' vh] at hloan_1r
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
          let idx_l := if idx < pre.length then idx else idx + 1
          obtain ⟨hu_l, pre', suf', hset_l, hset_r⟩ := clear_getElem?_and_set pre suf v u u' idx hu
          have hlook_abs_l : Ω₁_l.lookup (.abs A.absId idx_l) = some u := by
            dsimp only [idx_l]; simp only [State.lookup, hA₁, hvals, hu_l]
          have hloan_1l : Ω₁_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
            rw [State.lookup_append hlook_abs_l vh, hlook_u]
          have hdisj_l : ((Hole.abs A.absId idx_l).append vh).Disjoint h_borrow :=
            Hole.Disjoint.of_insideAbs_neq (by simp [Hole.insideAbs, Hole.insideAbs_append]) hnotInAbs
          have hloan_l : Ω_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
            rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
          have hlen_l : idx_l < A.vals.length := (List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)).1
          let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [v] ++ suf')
          have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r = some Ω'_l := by
            rw [State.update_append hlook_abs_l vh hu'_upd]
            simp only [State.update, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
            rw [hvals, hset_l]
          have hlen_r : idx < (pre ++ suf).length := (List.getElem?_eq_some_iff.mp hu).1
          simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
          have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ suf') := by
            subst hupd_abs_r
            rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals, hset_r]
          have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [v] ++ suf' } :=
            State.findAbs?_updateAbsVals_self hA₁ (pre' ++ [v] ++ suf')
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
            rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                State.countP_absId_eq_of_update A.absId hupd₁_l']; exact huniq
          have huniq_l : ((Hole.abs A.absId idx_l).append vh).UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn; simp only [Hole.absId?, Hole.absId?_append]; exact huniq
          have hplain_abs_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
            fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
          exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
            hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs_l huniq_l
            (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r
            (by simp [Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root, HoleRoot.absId?]) hlmt_pre
            (fun b => hΩ'_r_eq ▸ SameFindAbsLoansMut.of_updateAbsVals hA'_l (by simp [hv_lmt]) b)
            fun ρ'_l _ => hΩ'_r_eq ▸ StateRelMEnv.absClearValue
              (S_l := S_l.stepTo Ω'_l ρ'_l) (A := { A with vals := pre' ++ [v] ++ suf' })
              hA'_l hplain rfl huniq'_l
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ suf) hne_loan hupd₂_l
      rw [← hΩ₁_r_eq, hupd₂] at hupd₂_r'; injection hupd₂_r' with h'_eq; subst h'_eq
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd₁_l', hloan_1l]
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        have hne_root : h_loan.root.absId? ≠ some A.absId := by rwa [← Hole.absId?_eq_root_absId?]
        rw [State.findAbs?_of_update_ne_root_absId hne_root hupd₂_l,
            State.findAbs?_of_update_ne_root_absId
              (Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId) hupd₁_l']
        exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq ⊢
        rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
            State.countP_absId_eq_of_update A.absId hupd₁_l']; exact huniq
      have huniq_l : h_loan.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan; dsimp only at huniq_loan ⊢
          rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
      exact endMutBorrow_finish_same_env hS_l hS_r hS'_r
        hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l' hupd₂_l hsize_r hplain_abs huniq_l
        (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r rfl hlmt_pre
        (SameFindAbsLoansMut.of_updateAbsVals hA'_l (by rw [hvals]; simp [hv_lmt]))
        fun ρ'_l _ => StateRelMEnv.absClearValue
          (S_l := S_l.stepTo Ω'_l ρ'_l) hA'_l hplain hvals huniq'_l

theorem MergeAbs.exists_index_and_update {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A)
    {idx : Nat} {u : Val} (hget : A.vals[idx]? = some u) (u' : Val)
    (hshr : ∀ ℓ v, u = Val.loanShr ℓ v → ∃ v', u' = Val.loanShr ℓ v') :
    (∃ idx₀, idx₀ < A₀.vals.length ∧ A₀.vals[idx₀]? = some u ∧
      MergeAbs { A₀ with vals := A₀.vals.set idx₀ u' } A₁ { A with vals := A.vals.set idx u' }) ∨
    (∃ idx₁, idx₁ < A₁.vals.length ∧ A₁.vals[idx₁]? = some u ∧
      MergeAbs A₀ { A₁ with vals := A₁.vals.set idx₁ u' } { A with vals := A.vals.set idx u' }) := by
  induction h generalizing idx with
  | union B₀ B₁ absId =>
    simp only at hget
    by_cases hlt : idx < B₀.vals.length
    · left
      refine ⟨idx, hlt, by rw [List.getElem?_append_left hlt] at hget; exact hget, ?_⟩
      rw [List.set_append_left idx u' hlt]
      exact MergeAbs.union { B₀ with vals := B₀.vals.set idx u' } B₁ absId
    · right
      have hle : B₀.vals.length ≤ idx := by omega
      have hget₁ : B₁.vals[idx - B₀.vals.length]? = some u := by
        rw [List.getElem?_append_right hle] at hget; exact hget
      have hlt₁ : idx - B₀.vals.length < B₁.vals.length := by
        cases h : B₁.vals[idx - B₀.vals.length]? with
        | none => rw [h] at hget₁; contradiction
        | some _ => exact List.getElem?_eq_some_iff.mp h |>.1
      refine ⟨idx - B₀.vals.length, hlt₁, hget₁, ?_⟩
      rw [List.set_append_right idx u' hle]
      exact MergeAbs.union B₀ { B₁ with vals := B₁.vals.set (idx - B₀.vals.length) u' } absId
  | @mutCancel B₀ B₁ B ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ hmerge ih =>
    rcases ih hget with ⟨idx₀, hlt₀, hget₀, hmerge'⟩ | ⟨idx₁, hlt₁, hget₁, hmerge'⟩
    · left
      by_cases hpre₀ : idx₀ < pre₀.length
      · obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_left pre₀ suf₀ (Val.loanMut ℓ τ) idx₀ u' hpre₀
        rw [List.getElem?_append_left hpre₀] at hget₀
        refine ⟨idx₀, by rw [hvals₀]; exact hlt', by rw [hvals₀, hget', hget₀], ?_⟩
        rw [hvals₀, hset']
        exact MergeAbs.mutCancel rfl hvals₁ (by rw [← hset_eq]; exact hmerge')
      · have hle₀ : pre₀.length ≤ idx₀ := by omega
        have hlt_suf : idx₀ - pre₀.length < suf₀.length := by
          have : idx₀ < pre₀.length + suf₀.length := by simpa using hlt₀
          omega
        obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_right pre₀ suf₀ (Val.loanMut ℓ τ) idx₀ u' hle₀ hlt_suf
        rw [List.getElem?_append_right hle₀] at hget₀
        refine ⟨idx₀ + 1, by rw [hvals₀]; exact hlt', by rw [hvals₀, hget', hget₀], ?_⟩
        rw [hvals₀, hset']
        exact MergeAbs.mutCancel rfl hvals₁ (by rw [← hset_eq]; exact hmerge')
    · right
      by_cases hpre₁ : idx₁ < pre₁.length
      · obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_left pre₁ suf₁ (Val.borrowMut ℓ (.ignored τ)) idx₁ u' hpre₁
        rw [List.getElem?_append_left hpre₁] at hget₁
        refine ⟨idx₁, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.mutCancel hvals₀ rfl (by rw [← hset_eq]; exact hmerge')
      · have hle₁ : pre₁.length ≤ idx₁ := by omega
        have hlt_suf : idx₁ - pre₁.length < suf₁.length := by
          have : idx₁ < pre₁.length + suf₁.length := by simpa using hlt₁
          omega
        obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_right pre₁ suf₁ (Val.borrowMut ℓ (.ignored τ)) idx₁ u' hle₁ hlt_suf
        rw [List.getElem?_append_right hle₁] at hget₁
        refine ⟨idx₁ + 1, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.mutCancel hvals₀ rfl (by rw [← hset_eq]; exact hmerge')
  | @sharedCancel B₀ B₁ B ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge ih =>
    rcases ih hget with ⟨idx₀, hlt₀, hget₀, hmerge'⟩ | ⟨idx₁, hlt₁, hget₁, hmerge'⟩
    · left
      refine ⟨idx₀, hlt₀, hget₀, ?_⟩
      obtain ⟨v_star, hv_star⟩ := loanShr_mem_set_of_mem hloan hget₀ hshr
      exact MergeAbs.sharedCancel hv_star hvals₁ hmerge'
    · right
      by_cases hpre₁ : idx₁ < pre₁.length
      · obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_left pre₁ suf₁ (Val.borrowShr ℓ τ) idx₁ u' hpre₁
        rw [List.getElem?_append_left hpre₁] at hget₁
        refine ⟨idx₁, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.sharedCancel hloan rfl (by rw [← hset_eq]; exact hmerge')
      · have hle₁ : pre₁.length ≤ idx₁ := by omega
        have hlt_suf : idx₁ - pre₁.length < suf₁.length := by
          have : idx₁ < pre₁.length + suf₁.length := by simpa using hlt₁
          omega
        obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_right pre₁ suf₁ (Val.borrowShr ℓ τ) idx₁ u' hle₁ hlt_suf
        rw [List.getElem?_append_right hle₁] at hget₁
        refine ⟨idx₁ + 1, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.sharedCancel hloan rfl (by rw [← hset_eq]; exact hmerge')

private theorem Val.countLoanMut_zero_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isPlainVal] at hp
    exact ih hp
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.countLoanMut, ih₀ hp.1, ih₁ hp.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem Val.treeSum_zero_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true)
    {f : Val → Nat} (hlit : ∀ l, f (.lit l) = 0) (hsym : ∀ σ τ, f (.sym σ τ) = 0) :
    v.treeSum f = 0 := by
  induction v with
  | lit l => exact hlit l
  | sym σ τ => exact hsym σ τ
  | left v _ ih | right v _ ih =>
    simp only [Val.isPlainVal] at hp
    simpa [Val.treeSum] using ih hp
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.treeSum, ih₀ hp.1, ih₁ hp.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem Val.plain_update_loanMut_preserves {u v_r u' : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook : u.lookup vh = some (.loanMut ℓ τ))
    (hupd : u.update vh v_r = some u')
    (hplain : v_r.isPlainVal = Bool.true) :
    (∀ ℓ', u'.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → u'.containsLoanMut ℓ' = u.containsLoanMut ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → u'.containsLoan ℓ' = u.containsLoan ℓ') := by
  refine ⟨fun ℓ' => ?_, fun ℓ' hne => ?_, fun ℓ' hne => ?_⟩
  · have hsum := Val.treeSum_update_add (fBorShrRes ℓ') hlook hupd
    have hz : v_r.treeSum (fBorShrRes ℓ') = 0 :=
      Val.treeSum_zero_of_isPlainVal hplain (fun _ => rfl) (fun _ _ => rfl)
    have heq : u'.treeSum (fBorShrRes ℓ') = u.treeSum (fBorShrRes ℓ') := by
      simp [Val.treeSum, fBorShrRes, hz] at hsum; omega
    exact Bool.eq_iff_iff.mpr (by
      rw [Val.containsBorrowShrRes_iff_treeSum_pos, Val.containsBorrowShrRes_iff_treeSum_pos, heq])
  · have hsum := Val.treeSum_update_add (fLoanMut ℓ') hlook hupd
    have hz : v_r.treeSum (fLoanMut ℓ') = 0 :=
      Val.treeSum_zero_of_isPlainVal hplain (fun _ => rfl) (fun _ _ => rfl)
    have hfalse : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have heq : u'.treeSum (fLoanMut ℓ') = u.treeSum (fLoanMut ℓ') := by
      simp [Val.treeSum, fLoanMut, hfalse, hz] at hsum; omega
    exact Bool.eq_iff_iff.mpr (by
      rw [Val.containsLoanMut_iff_treeSum_pos, Val.containsLoanMut_iff_treeSum_pos, heq])
  · have hsum := Val.treeSum_update_add (fLoanAny ℓ') hlook hupd
    have hz : v_r.treeSum (fLoanAny ℓ') = 0 :=
      Val.treeSum_zero_of_isPlainVal hplain (fun _ => rfl) (fun _ _ => rfl)
    have hfalse : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have heq : u'.treeSum (fLoanAny ℓ') = u.treeSum (fLoanAny ℓ') := by
      simp [Val.treeSum, fLoanAny, hfalse, hz] at hsum; omega
    exact Bool.eq_iff_iff.mpr (by
      rw [Val.containsLoan_iff_treeSum_fLoanAny, Val.containsLoan_iff_treeSum_fLoanAny, heq])

private theorem activeBorrowsMutTyped_length :
    ∀ (w : Val), w.activeBorrowsMutTyped.length = w.activeBorrowsMut.length
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _
  | .borrowMut _ _ => rfl
  | .left w _ | .right w _ | .loanShr _ w => activeBorrowsMutTyped_length w
  | .pair w₀ w₁ => by
    simp [Val.activeBorrowsMutTyped, Val.activeBorrowsMut,
      activeBorrowsMutTyped_length w₀, activeBorrowsMutTyped_length w₁]

private theorem borrowsMutTyped_length (A : RegionAbs) :
    A.borrowsMutTyped.length = A.numBorrowsMut := by
  unfold RegionAbs.borrowsMutTyped RegionAbs.numBorrowsMut RegionAbs.borrowsMut
  induction A.vals with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, activeBorrowsMutTyped_length w, ih]

private theorem zip_append_zip {α β : Type} :
    ∀ (ps₁ ps₂ : List α) (xs₁ xs₂ : List β),
      ps₁.length = xs₁.length → ps₁.zip xs₁ ++ ps₂.zip xs₂ = (ps₁ ++ ps₂).zip (xs₁ ++ xs₂)
  | [], _, [], _, _ => rfl
  | _ :: _, _, [], _, h => by cases h
  | [], _, _ :: _, _, h => by cases h
  | p :: ps₁, ps₂, x :: xs₁, xs₂, h =>
    congrArg ((p, x) :: ·) (zip_append_zip ps₁ ps₂ xs₁ xs₂ (Nat.succ.inj h))

private theorem map_fst_zip_of_length_eq {α β : Type} :
    ∀ (ps : List α) (vs : List β), ps.length = vs.length → (ps.zip vs).map Prod.fst = ps
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: ps, _ :: vs, h => congrArg (p :: ·) (map_fst_zip_of_length_eq ps vs (Nat.succ.inj h))

private theorem lookupLoanVal_append_congr_right
    (t₁ t₂ t₂' : List ((Loan × HLLC.Ty) × HLLC.Val)) {p : Loan × HLLC.Ty}
    (h : lookupLoanVal t₂ p = lookupLoanVal t₂' p) :
    lookupLoanVal (t₁ ++ t₂) p = lookupLoanVal (t₁ ++ t₂') p := by
  unfold lookupLoanVal at h ⊢
  rw [List.findSome?_append, List.findSome?_append]
  cases t₁.findSome? (fun (q, v) => if q == p then some v else none) with
  | some _ => rfl
  | none => exact h

private theorem lookupLoanVal_zip_endMut {p₀ : Loan × HLLC.Ty} {ps ps' : List (Loan × HLLC.Ty)}
    (hv : HLLC.Val) {vs : List HLLC.Val}
    (hperm : (p₀ :: ps').Perm ps) (hnd : ps.Nodup) (hlen : vs.length = ps'.length) :
    let zs := ps.map (lookupLoanVal ((p₀, hv) :: ps'.zip vs))
    lookupLoanVal (ps.zip zs) p₀ = hv ∧
      ∀ q, q ≠ p₀ → lookupLoanVal (ps.zip zs) q = lookupLoanVal (ps'.zip vs) q := by
  refine ⟨by rw [lookupLoanVal_zip_map_self _ hnd (hperm.subset (.head _))]; simp [lookupLoanVal],
    fun q hne => ?_⟩
  by_cases hq : q ∈ ps
  · rw [lookupLoanVal_zip_map_self _ hnd hq]
    simp [lookupLoanVal, Ne.symm hne]
  · have hq' : q ∉ ps' := fun hm => hq (hperm.subset (.tail _ hm))
    rw [lookupLoanVal_of_not_mem_fst _ q (by rwa [map_fst_zip_of_length_eq ps _ (by simp)]),
        lookupLoanVal_of_not_mem_fst _ q (by rwa [map_fst_zip_of_length_eq ps' vs hlen.symm])]

private theorem not_mem_loansMutTyped_of_distinct {Ω : State} {A₀ A₁ : RegionAbs} {ℓ : Loan} {τ : HLLC.Ty}
    (hΩ : Ω.WF) (h₀ : A₀ ∈ Ω.abs) (h₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId)
    (hm : (ℓ, τ) ∈ A₀.loansMutTyped) :
    ∀ p ∈ A₁.loansMutTyped, p.1 ≠ ℓ := by
  intro p hp hEq
  have hc₀ : 1 ≤ A₀.countLoanMut ℓ := by
    rw [← count_loansMutTyped_fst]; exact (mem_iff_count_pos ℓ _).mp (List.mem_map_of_mem hm)
  have hc₁ : 1 ≤ A₁.countLoanMut ℓ := by
    rw [← count_loansMutTyped_fst, ← hEq]; exact (mem_iff_count_pos p.1 _).mp (List.mem_map_of_mem hp)
  have hsum := sum_two_distinct_le (RegionAbs.countLoanMut ℓ) hΩ.allUniqueAbs h₀ h₁ hne
  have hle := (hΩ.uniqueLoanMut ℓ).2.2.1; unfold State.absCountLoanMut at hle; omega

private theorem containsBorrowMut_of_val_lookup {ℓ : Loan} :
    ∀ {v₀ u : Val} {vh : ValHole}, v₀.lookup vh = some u →
      u.containsBorrowMut ℓ = Bool.true → v₀.containsBorrowMut ℓ = Bool.true
  | _, _, .here, hl, hu => by cases hl; exact hu
  | _, _, .step _ δ, hl, hu => by
    cases δ <;> simp only [Val.lookup] at hl <;> (split at hl <;> try contradiction) <;>
      cases hl <;> exact containsBorrowMut_of_val_lookup ‹_› (by simp [Val.containsBorrowMut, hu])

private theorem not_mem_borrowsMutTyped_of_env_borrow {Ω : State} {h_bor : Hole} {ℓ : Loan} {v_r : Val}
    {A₁ : RegionAbs} (hΩ : Ω.WF) (hbor : Ω.lookup h_bor = some (.borrowMut ℓ v_r))
    (hnotInAbs : h_bor.insideAbs = Bool.false) (h₁ : A₁ ∈ Ω.abs) :
    ∀ p ∈ A₁.borrowsMutTyped, p.1 ≠ ℓ := by
  rcases State.decompose_lookup hbor with ⟨id, v₀, vh, _, hid, hvh⟩ | ⟨_, _, _, _, vh, rfl, _, _, _⟩
  · intro p hp hEq
    have hc₁ : 1 ≤ A₁.countBorrowMut ℓ := Nat.le_trans
      (by rw [← hEq]; exact (mem_iff_count_pos p.1 _).mp (List.mem_map_of_mem hp))
      (count_borrowsMutTyped_fst_le ℓ A₁)
    have habs : 1 ≤ Ω.absCountBorrowMut ℓ :=
      Nat.le_trans hc₁ (nat_mem_le_sum _ (List.mem_map_of_mem h₁))
    exact (hΩ.uniqueBorrowMut ℓ).2.2.2
      ⟨⟨id, v₀, hid, containsBorrowMut_of_val_lookup hvh (by simp [Val.containsBorrowMut])⟩, habs⟩
  · simp [Hole.insideAbs_append, Hole.insideAbs] at hnotInAbs

private theorem lookup?_setVarsEnv_two_ranges (b₁ n₁ b₂ n₂ : Nat) (hb : b₁ + n₁ ≤ b₂)
    (vs₁ vs₂ : List HLLC.Val) (σ : HLLCEnv)
    (h₁ : vs₁.length = n₁) (h₂ : vs₂.length = n₂) :
    let xs₁ := (List.range n₁).map (fun i => tmpVar (b₁ + i))
    let xs₂ := (List.range n₂).map (fun i => tmpVar (b₂ + i))
    ∀ x w, (x, w) ∈ (xs₂ ++ xs₁).zip (vs₂ ++ vs₁) →
      (setVarsEnv (setVarsEnv σ xs₁ vs₁) xs₂ vs₂).lookup? x = some w := by
  intro xs₁ xs₂ x w hm
  have hl₁ : xs₁.length = vs₁.length := by simp [xs₁, h₁]
  have hl₂ : xs₂.length = vs₂.length := by simp [xs₂, h₂]
  rw [← zip_append_zip xs₂ xs₁ vs₂ vs₁ hl₂] at hm
  rcases List.mem_append.mp hm with hm₂ | hm₁
  · exact lookup?_setVarsEnv_zip xs₂ vs₂ _ (nodup_map_range_tmpVar b₂ n₂) hl₂ hm₂
  · have hnot : x ∉ xs₂ := by
      intro hx₂
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm₁).1
      obtain ⟨j, _, hEq⟩ := List.mem_map.mp hx₂
      have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
    rw [lookup?_setVarsEnv_of_not_mem _ xs₂ vs₂ hnot]
    exact lookup?_setVarsEnv_zip xs₁ vs₁ σ (nodup_map_range_tmpVar b₁ n₁) hl₁ hm₁

private theorem pureEvalVal_applyMergeAbsHLLC_app
    {A₀ A₁ A : RegionAbs} {ρ : HLLCEnv} {f g₀ g₁ arg v : HLLC.Val}
    (hno : ρ.NoTmpVars)
    (hf : (applyMergeAbsHLLC A₀ A₁ A ρ).lookup? (backVar A.absId) = some f)
    (hg₀ : ρ.lookup? (backVar A₀.absId) = some g₀)
    (hg₁ : ρ.lookup? (backVar A₁.absId) = some g₁) :
    PureEvalVal (.app (.val f) (.val arg)) v ↔
      ∃ vs, UnpacksTuple A.loansMutTyped.length arg vs ∧
        ∃ u₁ ws₁, PureEvalVal (.app (.val g₁) (.val (mkTupleVal
            (A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip vs)))))) u₁ ∧
          UnpacksTuple A₁.borrowsMutTyped.length u₁ ws₁ ∧
          ∃ u₀ ws₀, PureEvalVal (.app (.val g₀) (.val (mkTupleVal
              (A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip ws₁ ++ A.loansMutTyped.zip vs)))))) u₀ ∧
            UnpacksTuple A₀.borrowsMutTyped.length u₀ ws₀ ∧
            v = mkTupleVal (A.borrowsMutTyped.map (lookupLoanVal
              (A₀.borrowsMutTyped.zip ws₀ ++ A₁.borrowsMutTyped.zip ws₁))) := by
  unfold applyMergeAbsHLLC at hf
  rw [HLLCEnv.lookup?_set_self] at hf; injection hf with e; subst e
  rw [pureEvalVal_app_lam_val, subst_substMany_of_lookup?_none (hno 0) arg]
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  have hin_ne : ∀ x ∈ inVars, ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro _ hx _ _ hEq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
  have ho₁_ne : ∀ x ∈ outVars₁, ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro _ hx _ _ hEq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
  have ho₀_ne : ∀ x ∈ outVars₀, ∀ j, tmpScratch ≤ j → x ≠ tmpVar j := by
    intro _ hx _ _ hEq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
  have hmerg_sub : HLLC.Expr.SubstOn (fun z => ∀ j, tmpScratch ≤ j → z ≠ tmpVar j)
      (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr (A₀.borrowsMutTyped.zip outVars₀ ++ A₁.borrowsMutTyped.zip outVars₁)))) :=
    substOn_mkTupleExpr_lookupLoanVarExpr _ _ fun _ hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact ho₀_ne _ (List.of_mem_zip hm).2
      · exact ho₁_ne _ (List.of_mem_zip hm).2
  have hcall₀_sub : HLLC.Expr.SubstOn (fun z => ∀ j, tmpScratch ≤ j → z ≠ tmpVar j)
      (.app (.var (backVar A₀.absId)) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars))))) :=
    fun ρa ρb h => by
      simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (fun j _ => backVar_ne_tmpVar A₀.absId j)]
      exact congrArg _ (substOn_mkTupleExpr_lookupLoanVarExpr _ _ (fun _ hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact ho₁_ne _ (List.of_mem_zip hm).2
        · exact hin_ne _ (List.of_mem_zip hm).2) ρa ρb h)
  have hcall₁_sub : HLLC.Expr.SubstOn (fun z => ∀ j, tmpScratch ≤ j → z ≠ tmpVar j)
      (.app (.var (backVar A₁.absId)) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr (A.loansMutTyped.zip inVars))))) :=
    fun ρa ρb h => by
      simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (fun j _ => backVar_ne_tmpVar A₁.absId j)]
      exact congrArg _ (substOn_mkTupleExpr_lookupLoanVarExpr _ _ (fun _ hm => hin_ne _ (List.of_mem_zip hm).2) ρa ρb h)
  have hsub₂ := SubstOn.letTuple_precise (xs := outVars₀) (tmpScratch + inVars.length + outVars₁.length)
    hcall₀_sub (SubstOn.mono (fun _ => Or.inl) hmerg_sub)
  have hsub₁ := SubstOn.letTuple_precise (xs := outVars₁) (tmpScratch + inVars.length)
    hcall₁_sub (SubstOn.mono (fun _ => Or.inl) hsub₂)
  rw [pureEvalVal_letTuple_substMany inVars _ _ tmpScratch _ _ hin_ne hsub₁]
  have harg : ∀ (P : HLLC.Val → List HLLC.Val → Prop),
      (∃ w vs, PureEvalVal ((HLLC.Expr.var (tmpVar 0)).substMany (ρ.set (tmpVar 0) arg)) w ∧ P w vs) ↔ ∃ vs, P arg vs := by
    intro P; simp [HLLC.Expr.substMany_var, pureEvalVal_val]
  have hlen_in : inVars.length = A.loansMutTyped.length := by simp [inVars, m, loansMutTyped_length]
  have hlen_o₁ : outVars₁.length = A₁.borrowsMutTyped.length := by simp [outVars₁, n₁, borrowsMutTyped_length]
  have hlen_o₀ : outVars₀.length = A₀.borrowsMutTyped.length := by simp [outVars₀, n₀, borrowsMutTyped_length]
  rw [harg, congrArg UnpacksTuple hlen_in]
  refine exists_congr fun vs => and_congr_right fun ⟨hlen_vs, _⟩ => ?_
  let σ₁ := setVarsEnv (ρ.set (tmpVar 0) arg) inVars vs
  rw [pureEvalVal_letTuple_substMany outVars₁ _ _ _ σ₁ v (fun x hx j hj => ho₁_ne x hx j (by omega))
    (SubstOn.mono (fun _ hz j hj => hz j (by omega)) hsub₂), congrArg UnpacksTuple hlen_o₁]
  refine exists_congr fun u₁ => exists_congr fun ws₁ => ?_
  have hb₁ : σ₁.lookup? (backVar A₁.absId) = some g₁ := by
    rw [lookup?_setVarsEnv_of_not_mem _ _ _ (fun hm => by obtain ⟨i, _, hE⟩ := List.mem_map.mp hm; exact backVar_ne_tmpVar _ _ hE.symm),
        HLLCEnv.lookup?_set_ne (backVar_ne_tmpVar _ 0), hg₁]
  have hc₁ : PureEvalVal ((HLLC.Expr.app (.var (backVar A₁.absId))
      (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr (A.loansMutTyped.zip inVars))))).substMany σ₁) u₁ ↔
      PureEvalVal (.app (.val g₁) (.val (mkTupleVal (A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip vs)))))) u₁ := by
    simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var]
    change (setVarsEnv (ρ.set (tmpVar 0) arg) inVars vs).lookup? (backVar A₁.absId) = some g₁ at hb₁
    rw [hb₁, eval_mkTupleExpr_lookupLoanVarExpr_zip _ _ inVars vs σ₁ hlen_in.symm (hlen_in.trans hlen_vs.symm)
      (fun x w => lookup?_setVarsEnv_zip inVars vs _ (nodup_map_range_tmpVar 1 m) (hlen_in.trans hlen_vs.symm)),
      pureEvalVal_app_mkTupleExpr_vals]
  rw [hc₁]
  refine and_congr_right fun _ => and_congr_right fun ⟨hlen_ws₁, _⟩ => ?_
  let σ₂ := setVarsEnv σ₁ outVars₁ ws₁
  rw [pureEvalVal_letTuple_substMany outVars₀ _ _ _ σ₂ v (fun x hx j hj => ho₀_ne x hx j (by omega))
    (SubstOn.mono (fun _ hz j hj => hz j (by omega)) hmerg_sub), congrArg UnpacksTuple hlen_o₀]
  refine exists_congr fun u₀ => exists_congr fun ws₀ => ?_
  have hb₀ : σ₂.lookup? (backVar A₀.absId) = some g₀ := by
    rw [lookup?_setVarsEnv_of_not_mem _ _ _ (fun hm => by obtain ⟨i, _, hE⟩ := List.mem_map.mp hm; exact backVar_ne_tmpVar _ _ hE.symm),
        lookup?_setVarsEnv_of_not_mem _ _ _ (fun hm => by obtain ⟨i, _, hE⟩ := List.mem_map.mp hm; exact backVar_ne_tmpVar _ _ hE.symm),
        HLLCEnv.lookup?_set_ne (backVar_ne_tmpVar _ 0), hg₀]
  have hc₀ : PureEvalVal ((HLLC.Expr.app (.var (backVar A₀.absId))
      (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr (A₁.borrowsMutTyped.zip outVars₁ ++ A.loansMutTyped.zip inVars))))).substMany σ₂) u₀ ↔
      PureEvalVal (.app (.val g₀) (.val (mkTupleVal (A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip ws₁ ++ A.loansMutTyped.zip vs)))))) u₀ := by
    simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var]
    change (setVarsEnv σ₁ outVars₁ ws₁).lookup? (backVar A₀.absId) = some g₀ at hb₀
    rw [hb₀, zip_append_zip _ _ outVars₁ inVars hlen_o₁.symm]
    rw [eval_mkTupleExpr_lookupLoanVarExpr_zip _ (A₁.borrowsMutTyped ++ A.loansMutTyped) (outVars₁ ++ inVars) (ws₁ ++ vs) σ₂
        (by simp [hlen_o₁, hlen_in]) (by simp [hlen_o₁, hlen_in, hlen_ws₁, hlen_vs])
        (lookup?_setVarsEnv_two_ranges 1 m (1 + m) n₁ (Nat.le_refl _) vs ws₁ (ρ.set (tmpVar 0) arg)
          (hlen_vs.trans (loansMutTyped_length A)) (hlen_ws₁.trans (borrowsMutTyped_length A₁))),
      ← zip_append_zip _ _ ws₁ vs hlen_ws₁.symm, pureEvalVal_app_mkTupleExpr_vals]
  rw [hc₀]
  refine and_congr_right fun _ => and_congr_right fun ⟨hlen_ws₀, _⟩ => ?_
  rw [zip_append_zip _ _ outVars₀ outVars₁ hlen_o₀.symm]
  rw [eval_mkTupleExpr_lookupLoanVarExpr_zip _ (A₀.borrowsMutTyped ++ A₁.borrowsMutTyped) (outVars₀ ++ outVars₁) (ws₀ ++ ws₁) (setVarsEnv σ₂ outVars₀ ws₀)
      (by simp [hlen_o₀, hlen_o₁]) (by simp [hlen_o₀, hlen_o₁, hlen_ws₀, hlen_ws₁])
      (lookup?_setVarsEnv_two_ranges (1 + m) n₁ (1 + m + n₁) n₀ (Nat.le_refl _) ws₁ ws₀ σ₁
        (hlen_ws₁.trans (borrowsMutTyped_length A₁)) (hlen_ws₀.trans (borrowsMutTyped_length A₀))),
    ← zip_append_zip _ _ ws₀ ws₁ hlen_ws₀.symm, pureEvalVal_mkTupleExpr_vals]

private theorem endMutBorrow_comm_mergeAbs_eq
    {S_l : EnvState} {Ω₁_r Ω'_r : State} {A₀ A₁ A : RegionAbs} {ρ_out ρ'_r : HLLCEnv}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hS_l : S_l.WF)
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmergeEnv : MergeAbsEnv A₀ A₁ A S_l.ρ ρ_out)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ' : Loan,
      A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ')
    (hnoDupMut : ∀ ℓ' : Loan,
      A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' ∧ A.containsLoan ℓ' = Bool.false)
    (hloan : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) Ω'_r h_loan h_borrow ℓ τ v_r ρ_out ρ'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_v : v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A))
    (heq_A : h_loan.absId? = some A.absId)
    (hty : EqUpToRegions (stateValTy (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) v_r) τ) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 1 S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  have hS_r : (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out).WF :=
    (StateRelEnv.mergeAbs hA₀ hA₁ hne hmergeEnv huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l
  have hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
    (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r (fun _ => hplain_v) huniq_loan hty)
  cases hmergeEnv with
  | mk hmerge =>
  let Ω_l := S_l.Ω
  have hΩ_l : Ω_l.WF := hS_l.wf_Ω
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotInAbs, hbor]
  have hne_bor_A₁ : h_borrow.root.absId? ≠ some A₁.absId := by
    intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
  have hne_bor_A₀ : h_borrow.root.absId? ≠ some A₀.absId := by
    intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
  have hne_bor_A : ∀ B ∈ [A], h_borrow.absId? ≠ some B.absId := by
    intro B hB; simp only [List.mem_singleton] at hB; subst hB
    rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
  obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
  have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
    (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
  have hupd₁_rem₀ := State.update_removeAbs_ne_root hne_bor_A₀ hupd₁_l
  have hupd₁_rem₁ := State.update_removeAbs_ne_root hne_bor_A₁ hupd₁_rem₀
  have hΩ₁_r : (Ω_rem.pushAbs A).update h_borrow (.bot (.refMut 0 v_r.ty)) =
      (Ω_rem.update h_borrow (.bot (.refMut 0 v_r.ty))).map (·.pushAbs A) :=
    State.update_pushAbsList_of_ne_absId (As := [A]) hne_bor_A
  rw [hupd₁_rem₁, Option.map_some, hupd₁] at hΩ₁_r
  injection hΩ₁_r with hΩ₁_r_eq; subst hΩ₁_r_eq
  let Ω₁_rem := (Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId
  have hfreshAbs₁ : Ω₁_rem.FreshAbsId A.absId := by
    intro ⟨B, hB, hid⟩
    simp only [Ω₁_rem, State.removeAbs, hu1_abs] at hB
    exact hfreshAbs ⟨B, hB, hid⟩
  have hnoShr₁ : ∀ ℓ', ¬ Ω_rem.containsLoanShr ℓ' → ¬ Ω₁_rem.containsLoanShr ℓ' := by
    intro ℓ' hno0
    have hv_ls : v_r.countLoanShr ℓ' = 0 := Val.countLoanShr_of_canEndMutBor hvalid ℓ'
    have hz0 : IsZeroOf (Val.countLoanShr ℓ') Ω_rem := isZeroOf_countLoanShr_iff.mpr hno0
    have hz₁ : IsZeroOf (Val.countLoanShr ℓ') Ω₁_rem :=
      (IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ') hbor_rem hupd₁_rem₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (by simp [Val.countLoanShr, hv_ls])).mpr hz0
    exact isZeroOf_countLoanShr_iff.mp hz₁
  rcases State.decompose_lookup hloan with
    ⟨id, v₀, vh, rfl, _, _⟩ | ⟨absId', idx, A_found, u, vh, rfl, hfind_A, hu, hu_look⟩
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_A; cases heq_A
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_A
    simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq_A
    subst heq_A
    rw [State.findAbs?_pushAbs_self hfreshAbs] at hfind_A
    injection hfind_A with hA_eq; subst hA_eq
    obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh hu_look v_r
    let A' : RegionAbs := { A with vals := A.vals.set idx u' }
    have hfind₁_r : (Ω₁_rem.pushAbs A).findAbs? A.absId = some A :=
      State.findAbs?_pushAbs_self hfreshAbs₁
    have hlook₁_r : (Ω₁_rem.pushAbs A).lookup (.abs A.absId idx) = some u := by
      simp [State.lookup, hfind₁_r, hu]
    have hlt_r : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hu).1
    have hupd₂_orig := hupd₂
    rw [State.update_append hlook₁_r vh hu'_upd] at hupd₂
    simp only [State.update, hfind₁_r, hlt_r, ↓reduceIte,
      State.updateAbsVals_pushAbs_self_local A _ hfreshAbs₁, Option.some.injEq] at hupd₂
    subst hupd₂
    have hplain : v_r.isPlainVal = Bool.true := Val.isPlainVal_of_hasPlainTy hplain_v
    have hloan_1r : (Ω₁_rem.pushAbs A).lookup ((Hole.abs A.absId idx).append vh) = some (.loanMut ℓ τ) := by
      rw [State.lookup_append hlook₁_r vh, hu_look]
    have hfind₁'_r : (Ω₁_rem.pushAbs A').findAbs? A.absId = some A' :=
      State.findAbs?_pushAbs_self hfreshAbs₁
    obtain ⟨hbm_r, hlm_r⟩ := abs_endMut_loans_borrows (Hole.root_append _ _) hloan_1r hupd₂_orig hplain_v hfind₁_r hfind₁'_r
    have hA_r : (Ω_rem.pushAbs A).findAbs? A.absId = some A := State.findAbs?_pushAbs_self hfreshAbs
    have hnd_A : A.loansMutTyped.Nodup :=
      nodup_of_nodup_map _ (nodup_loansMutTyped_fst_of_wf hS_r.wf_Ω (State.mem_abs_of_findAbs? hA_r).1)
    obtain ⟨hv_r, hev_r, hback'_r⟩ := ApplyReorgEndMutEnv.evalVal_of_absSome hS_r hbor hnotInAbs
      happly_r (Hole.root_append _ _) hA_r hfind₁'_r hplain
    obtain ⟨x_g₀, b_g₀, hg₀⟩ := hS_l.abs_bound A₀ (State.mem_abs_of_findAbs? hA₀).1
    obtain ⟨x_g₁, b_g₁, hg₁⟩ := hS_l.abs_bound A₁ (State.mem_abs_of_findAbs? hA₁).1
    have hsym_lr : ∀ σ, S_l.ρ.lookup? (symVar σ) = (applyMergeAbsHLLC A₀ A₁ A S_l.ρ).lookup? (symVar σ) := by
      intro σ; unfold applyMergeAbsHLLC; simp [symVar_ne_backVar]
    have hshr : ∀ ℓ_s w, u = Val.loanShr ℓ_s w → ∃ w', u' = Val.loanShr ℓ_s w' := by
      intro ℓ_s w heq_u; subst heq_u
      have hne_here : vh ≠ .here := by intro hc; subst hc; cases hu_look
      exact Val.update_loanShr_is_loanShr ℓ_s w vh v_r hu'_upd hne_here
    have hpres := Val.plain_update_loanMut_preserves hu_look hu'_upd (Val.isPlainVal_of_hasPlainTy hplain_v)
    have hA₀_1 : Ω₁_l.findAbs? A₀.absId = some A₀ := by simp only [State.findAbs?, hu1_abs]; exact hA₀
    have hA₁_1 : Ω₁_l.findAbs? A₁.absId = some A₁ := by simp only [State.findAbs?, hu1_abs]; exact hA₁
    have hv_lm : v_r.countLoanMut ℓ = 0 :=
      Val.countLoanMut_zero_of_isPlainVal (Val.isPlainVal_of_hasPlainTy hplain_v) ℓ
    have hle_abs : absSumCnt (Val.countLoanMut ℓ) Ω₁_l.abs ≤ 1 := by
      rw [hu1_abs]; exact (hΩ_l.uniqueLoanMut ℓ).2.2.1
    rcases MergeAbs.exists_index_and_update hmerge hu u' hshr with
      ⟨idx₀, hlt₀, hget₀, hmerge'⟩ | ⟨idx₁, hlt₁, hget₁, hmerge'⟩
    · let A₀' : RegionAbs := { A₀ with vals := A₀.vals.set idx₀ u' }
      let h_loan_l := (Hole.abs A₀.absId idx₀).append vh
      have hlook₀_l : Ω_l.lookup (.abs A₀.absId idx₀) = some u := by
        simp [State.lookup, show Ω_l.findAbs? A₀.absId = some A₀ from hA₀, hget₀]
      have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₀_l vh, hu_look]
      have hlook₀_1l : Ω₁_l.lookup (.abs A₀.absId idx₀) = some u := by simp [State.lookup, hA₀_1, hget₀]
      have hloan_1l : Ω₁_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₀_1l vh, hu_look]
      let Ω'_l := Ω₁_l.updateAbsVals A₀.absId (A₀.vals.set idx₀ u')
      have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := by
        rw [State.update_append hlook₀_1l vh hu'_upd]
        simp [State.update, hA₀_1, hlt₀, Ω'_l]
      have huniq_l : h_loan_l.UniqueAbsIn Ω_l := hΩ_l.allUniqueAbs.uniqueAbsIn h_loan_l
      have huniq_1l : h_loan_l.UniqueAbsIn Ω₁_l := by
        unfold Hole.UniqueAbsIn State.UniqueAbsAt at huniq_l ⊢; rwa [hu1_abs]
      have hin_l : h_loan_l.insideAbs = Bool.true := by simp [h_loan_l, Hole.insideAbs, Hole.insideAbs_append]
      obtain ⟨_, hbal⟩ := state_update_hole_balance (valStepAdditive_countLoanMut ℓ).toHoleAdditive hloan_1l hupd₂_l huniq_1l
      have habs_z : absSumCnt (Val.countLoanMut ℓ) Ω'_l.abs = 0 := by
        have hb := (hbal hin_l).2.2
        simp [Val.countLoanMut, hv_lm] at hb; omega
      have hA₀' : Ω'_l.findAbs? A₀'.absId = some A₀' :=
        State.findAbs?_updateAbsVals_self hA₀_1 (A₀.vals.set idx₀ u')
      have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
        rw [State.findAbs?_updateAbsVals_ne Ω₁_l hne.symm]; exact hA₁_1
      have huniq₀' : Ω'_l.UniqueAbsAt A₀'.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq₀ ⊢
        rw [State.countP_absId_eq_of_update A₀.absId hupd₂_l, State.countP_absId_eq_of_update A₀.absId hupd₁_l]
        exact huniq₀
      have huniq₁' : Ω'_l.UniqueAbsAt A₁.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq₁ ⊢
        rw [State.countP_absId_eq_of_update A₁.absId hupd₂_l, State.countP_absId_eq_of_update A₁.absId hupd₁_l]
        exact huniq₁
      have hrem_eq : (Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId = Ω₁_rem := by
        dsimp only [Ω'_l, A₀', Ω₁_rem]
        rw [State.removeAbs_updateAbsVals_self]
      have hnoDupShr' : ∀ ℓ' : Loan,
          A₁.containsBorrowShrRes ℓ' = Bool.true → A'.containsBorrowShrRes ℓ' = Bool.false →
            ¬ ((Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
        intro ℓ' h1 h2
        rw [hrem_eq]
        have h2' : A.containsBorrowShrRes ℓ' = Bool.false := by
          simpa [RegionAbs.containsBorrowShrRes, A', List.any_set_eq_of_eq hu _ (hpres.1 ℓ')] using h2
        exact hnoShr₁ ℓ' (hnoDupShr ℓ' h1 h2')
      have hnoDupMut' : ∀ ℓ' : Loan,
          A₀'.containsLoanMut ℓ' = Bool.true → A'.containsLoanMut ℓ' = Bool.false →
            ((Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId).FreshLoan ℓ' ∧ A'.containsLoan ℓ' = Bool.false := by
        intro ℓ' h1 h2
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ
          have hpos := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp h1
          have hfind_le := absSumCnt_removeAbs_add_of_find (Val.countLoanMut ℓ') (As := Ω'_l.abs) hA₀'
          change _ + A₀'.countLoanMut ℓ' ≤ _ at hfind_le
          omega
        · rw [hrem_eq]
          have h1' : A₀.containsLoanMut ℓ' = Bool.true := by
            simpa [RegionAbs.containsLoanMut, A₀', List.any_set_eq_of_eq hget₀ _ (hpres.2.1 ℓ' hℓ)] using h1
          have h2' : A.containsLoanMut ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoanMut, A', List.any_set_eq_of_eq hu _ (hpres.2.1 ℓ' hℓ)] using h2
          obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1' h2'
          have hA'_c : A'.containsLoan ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoan, A', List.any_set_eq_of_eq hu _ (hpres.2.2 ℓ' hℓ)] using hA_c
          exact ⟨State.FreshLoan.of_update hf0 hupd₁_rem₁ rfl, hA'_c⟩
      obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan_l τ hbor_l
      have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
        .inr ⟨Ω₁_l, Ω'_l, h_loan_l, h_borrow, ℓ, τ, v_r, ρ'_l,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
          hsize_r, (fun _ => hplain_v), huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
      have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
      have hstep_m : StateRelMEnv 1 (S_l.stepTo Ω'_l ρ'_l)
          ((S_l.stepTo Ω'_l ρ'_l).stepTo (((Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId).pushAbs A')
            (applyMergeAbsHLLC A₀' A₁ A' ρ'_l)) :=
        .mergeAbs hA₀' hA₁' hne (.mk hmerge') huniq₀' huniq₁' (hrem_eq.symm ▸ hfreshAbs₁) hnoDupShr' hnoDupMut'
      refine ⟨_, hs_l, hstep_m.trans_zero_right (StateRelMEnv.of_wf_sym_abs
        (by dsimp [EnvState.stepTo]; rw [hrem_eq])
        (hstep_m.preserves_wf hS'_l) hS'_r
        (fun σ _ => by
          dsimp [EnvState.stepTo]
          rw [happly_r.lookup?_symVar]
          unfold applyMergeAbsHLLC
          simp [symVar_ne_backVar, happly_l.lookup?_symVar])
        (fun B hB f₀ f₁ hf₀ hf₁ => ?_))⟩
      by_cases hbA : B.absId = A.absId
      · dsimp [EnvState.stepTo] at hf₀ hf₁
        rw [hbA] at hf₀ hf₁
        rw [hback'_r] at hf₁; injection hf₁ with e_f₁; subst e_f₁
        obtain ⟨hv_l, hev_l, hback'_l⟩ := ApplyReorgEndMutEnv.evalVal_of_absSome hS_l hbor_l hnotInAbs
          happly_l (Hole.root_append _ _) hA₀ hA₀' hplain
        cases EvalVal.det (hev_l.of_isPlainVal hplain fun σ _ => (hsym_lr σ).symm) hev_r
        have hg₁' : ρ'_l.lookup? (backVar A₁.absId) = some (.lam x_g₁ b_g₁) := by
          rw [happly_l.lookup?_backVar_of_ne (fun i hc => by
            simp only [h_loan_l, Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
            exact hne hc.1), hg₁]
        obtain ⟨hbm₀, hlm₀⟩ := abs_endMut_loans_borrows (Hole.root_append _ _) hloan_1l hupd₂_l hplain_v hA₀_1 hA₀'
        have hnd_A₀ : A₀.loansMutTyped.Nodup :=
          nodup_of_nodup_map _ (nodup_loansMutTyped_fst_of_wf hΩ_l (State.mem_abs_of_findAbs? hA₀).1)
        have hnd_c₀ := List.nodup_cons.mp (hlm₀.nodup_iff.mpr hnd_A₀)
        have hnot_A₁ := not_mem_loansMutTyped_of_distinct hΩ_l
          (State.mem_abs_of_findAbs? hA₀).1 (State.mem_abs_of_findAbs? hA₁).1 hne (hlm₀.subset (.head _))
        have hnot_bor₁ := not_mem_borrowsMutTyped_of_env_borrow hΩ_l hbor_l hnotInAbs (State.mem_abs_of_findAbs? hA₁).1
        refine ClosureEquiv.of_pureEvalVal_app_iff fun arg v => ?_
        rw [pureEvalVal_applyMergeAbsHLLC_app hS'_l.no_tmp hf₀ hback'_l hg₁',
            pureEvalVal_app_lam_val,
            pureEvalVal_mkReorgEndMutClosureBody_subst hS_r.no_tmp (HLLCEnv.lookup?_set_self _ _ _)]
        refine exists_congr fun vs => and_congr_right fun ⟨hlen_vs, _⟩ => ?_
        rw [pureEvalVal_applyMergeAbsHLLC_app hS_l.no_tmp (HLLCEnv.lookup?_set_self _ _ _) hg₀ hg₁]
        simp only [pureEvalVal_app_lam_val,
          pureEvalVal_mkReorgEndMutClosureBody_subst hS_l.no_tmp hg₀,
          unpacksTuple_mkTupleVal_map, exists_eq_left, hbm₀, hbm_r]
        have hzs := lookupLoanVal_zip_endMut hv_r hlm_r hnd_A hlen_vs
        have harg₁ : A₁.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip vs)) =
            A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip
              (A.loansMutTyped.map (lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) :: A'.loansMutTyped.zip vs))))) :=
          List.map_congr_left fun p hp => (hzs.2 p fun he => hnot_A₁ p hp (congrArg Prod.fst he)).symm
        rw [harg₁]
        refine exists_congr fun u₁ => exists_congr fun ws₁ =>
          and_congr_right fun _ => and_congr_right fun ⟨hlen_ws₁, _⟩ => ?_
        have harg₀ : A₀.loansMutTyped.map (lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) ::
            A₀'.loansMutTyped.zip (A₀'.loansMutTyped.map
              (lookupLoanVal (A₁.borrowsMutTyped.zip ws₁ ++ A'.loansMutTyped.zip vs))))) =
            A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip ws₁ ++
              A.loansMutTyped.zip (A.loansMutTyped.map
                (lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) :: A'.loansMutTyped.zip vs))))) := by
          refine List.map_congr_left fun p hp => ?_
          rcases List.mem_cons.mp (hlm₀.symm.subset hp) with rfl | hp'
          · have hnb : (ℓ, eraseTySharp τ) ∉ (A₁.borrowsMutTyped.zip ws₁).map Prod.fst := by
              rw [map_fst_zip_of_length_eq _ _ hlen_ws₁.symm]
              exact fun hm => hnot_bor₁ _ hm rfl
            rw [lookupLoanVal_append_of_not_mem _ _ _ hnb, hzs.1]
            simp [lookupLoanVal]
          · have hp_ne : p ≠ (ℓ, eraseTySharp τ) := fun he => hnd_c₀.1 (he ▸ hp')
            rw [show ∀ vt, lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) :: vt) p = lookupLoanVal vt p from
                  fun vt => by simp [lookupLoanVal, Ne.symm hp_ne],
                lookupLoanVal_zip_map_self _ hnd_c₀.2 hp']
            exact (lookupLoanVal_append_congr_right _ _ _ (hzs.2 p hp_ne)).symm
        rw [harg₀]
      · dsimp [EnvState.stepTo] at hB hf₀ hf₁
        rw [hrem_eq] at hB
        simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB_rem | rfl
        · simp only [Ω₁_rem, State.removeAbs, List.mem_filter, bne_iff_ne] at hB_rem
          have hb0 : B.absId ≠ A₀.absId := hB_rem.1.2
          have hb1 : B.absId ≠ A₁.absId := hB_rem.2
          unfold applyMergeAbsHLLC at hf₀
          simp only [HLLCEnv.lookup?_set, A', mt backVar_inj.mp hbA, ↓reduceIte,
            HLLCEnv.lookup?_erase, A₀', mt backVar_inj.mp hb1, mt backVar_inj.mp hb0] at hf₀
          rw [happly_l.lookup?_backVar_of_ne (fun idx hc => by
                simp only [h_loan_l, Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
                exact hb0 hc.1.symm)] at hf₀
          rw [happly_r.lookup?_backVar_of_ne (fun idx hc => by
                simp only [Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
                exact hbA hc.1.symm)] at hf₁
          unfold applyMergeAbsHLLC at hf₁
          simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hbA, ↓reduceIte,
            HLLCEnv.lookup?_erase, mt backVar_inj.mp hb1, mt backVar_inj.mp hb0] at hf₁
          rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
        · exact False.elim (hbA rfl)
    · let A₁' : RegionAbs := { A₁ with vals := A₁.vals.set idx₁ u' }
      let h_loan_l := (Hole.abs A₁.absId idx₁).append vh
      have hlook₁_l : Ω_l.lookup (.abs A₁.absId idx₁) = some u := by
        simp [State.lookup, show Ω_l.findAbs? A₁.absId = some A₁ from hA₁, hget₁]
      have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₁_l vh, hu_look]
      have hlook₁_1l : Ω₁_l.lookup (.abs A₁.absId idx₁) = some u := by simp [State.lookup, hA₁_1, hget₁]
      have hloan_1l : Ω₁_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₁_1l vh, hu_look]
      let Ω'_l := Ω₁_l.updateAbsVals A₁.absId (A₁.vals.set idx₁ u')
      have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := by
        rw [State.update_append hlook₁_1l vh hu'_upd]
        simp [State.update, hA₁_1, hlt₁, Ω'_l]
      have huniq_l : h_loan_l.UniqueAbsIn Ω_l := hΩ_l.allUniqueAbs.uniqueAbsIn h_loan_l
      have huniq_1l : h_loan_l.UniqueAbsIn Ω₁_l := by
        unfold Hole.UniqueAbsIn State.UniqueAbsAt at huniq_l ⊢; rwa [hu1_abs]
      have hin_l : h_loan_l.insideAbs = Bool.true := by simp [h_loan_l, Hole.insideAbs, Hole.insideAbs_append]
      obtain ⟨_, hbal⟩ := state_update_hole_balance (valStepAdditive_countLoanMut ℓ).toHoleAdditive hloan_1l hupd₂_l huniq_1l
      have habs_z : absSumCnt (Val.countLoanMut ℓ) Ω'_l.abs = 0 := by
        have hb := (hbal hin_l).2.2
        simp [Val.countLoanMut, hv_lm] at hb; omega
      have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
        rw [State.findAbs?_updateAbsVals_ne Ω₁_l hne]; exact hA₀_1
      have hA₁' : Ω'_l.findAbs? A₁'.absId = some A₁' :=
        State.findAbs?_updateAbsVals_self hA₁_1 (A₁.vals.set idx₁ u')
      have huniq₀' : Ω'_l.UniqueAbsAt A₀.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq₀ ⊢
        rw [State.countP_absId_eq_of_update A₀.absId hupd₂_l, State.countP_absId_eq_of_update A₀.absId hupd₁_l]
        exact huniq₀
      have huniq₁' : Ω'_l.UniqueAbsAt A₁'.absId := by
        dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq₁ ⊢
        rw [State.countP_absId_eq_of_update A₁.absId hupd₂_l, State.countP_absId_eq_of_update A₁.absId hupd₁_l]
        exact huniq₁
      have hrem_eq : (Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId = Ω₁_rem := by
        dsimp only [Ω'_l, A₁', Ω₁_rem]
        rw [State.removeAbs_updateAbsVals_ne Ω₁_l hne.symm, State.removeAbs_updateAbsVals_self]
      have hnoDupShr' : ∀ ℓ' : Loan,
          A₁'.containsBorrowShrRes ℓ' = Bool.true → A'.containsBorrowShrRes ℓ' = Bool.false →
            ¬ ((Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId).containsLoanShr ℓ' := by
        intro ℓ' h1 h2
        rw [hrem_eq]
        have h1' : A₁.containsBorrowShrRes ℓ' = Bool.true := by
          simpa [RegionAbs.containsBorrowShrRes, A₁', List.any_set_eq_of_eq hget₁ _ (hpres.1 ℓ')] using h1
        have h2' : A.containsBorrowShrRes ℓ' = Bool.false := by
          simpa [RegionAbs.containsBorrowShrRes, A', List.any_set_eq_of_eq hu _ (hpres.1 ℓ')] using h2
        exact hnoShr₁ ℓ' (hnoDupShr ℓ' h1' h2')
      have hnoDupMut' : ∀ ℓ' : Loan,
          A₀.containsLoanMut ℓ' = Bool.true → A'.containsLoanMut ℓ' = Bool.false →
            ((Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId).FreshLoan ℓ' ∧ A'.containsLoan ℓ' = Bool.false := by
        intro ℓ' h1 h2
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ
          have hpos := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp h1
          have hfind_le := absSumCnt_removeAbs_add_of_find (Val.countLoanMut ℓ') (As := Ω'_l.abs) hA₀'
          change _ + A₀.countLoanMut ℓ' ≤ _ at hfind_le
          omega
        · rw [hrem_eq]
          have h2' : A.containsLoanMut ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoanMut, A', List.any_set_eq_of_eq hu _ (hpres.2.1 ℓ' hℓ)] using h2
          obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2'
          have hA'_c : A'.containsLoan ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoan, A', List.any_set_eq_of_eq hu _ (hpres.2.2 ℓ' hℓ)] using hA_c
          exact ⟨State.FreshLoan.of_update hf0 hupd₁_rem₁ rfl, hA'_c⟩
      obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan_l τ hbor_l
      have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
        .inr ⟨Ω₁_l, Ω'_l, h_loan_l, h_borrow, ℓ, τ, v_r, ρ'_l,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
          hsize_r, (fun _ => hplain_v), huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty), rfl⟩
      have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
      have hstep_m : StateRelMEnv 1 (S_l.stepTo Ω'_l ρ'_l)
          ((S_l.stepTo Ω'_l ρ'_l).stepTo (((Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId).pushAbs A')
            (applyMergeAbsHLLC A₀ A₁' A' ρ'_l)) :=
        .mergeAbs hA₀' hA₁' hne (.mk hmerge') huniq₀' huniq₁' (hrem_eq.symm ▸ hfreshAbs₁) hnoDupShr' hnoDupMut'
      refine ⟨_, hs_l, hstep_m.trans_zero_right (StateRelMEnv.of_wf_sym_abs
        (by dsimp [EnvState.stepTo]; rw [hrem_eq])
        (hstep_m.preserves_wf hS'_l) hS'_r
        (fun σ _ => by
          dsimp [EnvState.stepTo]
          rw [happly_r.lookup?_symVar]
          unfold applyMergeAbsHLLC
          simp [symVar_ne_backVar, happly_l.lookup?_symVar])
        (fun B hB f₀ f₁ hf₀ hf₁ => ?_))⟩
      by_cases hbA : B.absId = A.absId
      · dsimp [EnvState.stepTo] at hf₀ hf₁
        rw [hbA] at hf₀ hf₁
        rw [hback'_r] at hf₁; injection hf₁ with e_f₁; subst e_f₁
        obtain ⟨hv_l, hev_l, hback'_l⟩ := ApplyReorgEndMutEnv.evalVal_of_absSome hS_l hbor_l hnotInAbs
          happly_l (Hole.root_append _ _) hA₁ hA₁' hplain
        cases EvalVal.det (hev_l.of_isPlainVal hplain fun σ _ => (hsym_lr σ).symm) hev_r
        have hg₀' : ρ'_l.lookup? (backVar A₀.absId) = some (.lam x_g₀ b_g₀) := by
          rw [happly_l.lookup?_backVar_of_ne (fun i hc => by
            simp only [h_loan_l, Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
            exact hne.symm hc.1), hg₀]
        obtain ⟨hbm₁, hlm₁⟩ := abs_endMut_loans_borrows (Hole.root_append _ _) hloan_1l hupd₂_l hplain_v hA₁_1 hA₁'
        have hnd_A₁ : A₁.loansMutTyped.Nodup :=
          nodup_of_nodup_map _ (nodup_loansMutTyped_fst_of_wf hΩ_l (State.mem_abs_of_findAbs? hA₁).1)
        have hnd_c₁ := List.nodup_cons.mp (hlm₁.nodup_iff.mpr hnd_A₁)
        have hnot_A₀ := not_mem_loansMutTyped_of_distinct hΩ_l
          (State.mem_abs_of_findAbs? hA₁).1 (State.mem_abs_of_findAbs? hA₀).1 hne.symm (hlm₁.subset (.head _))
        refine ClosureEquiv.of_pureEvalVal_app_iff fun arg v => ?_
        rw [pureEvalVal_applyMergeAbsHLLC_app hS'_l.no_tmp hf₀ hg₀' hback'_l,
            pureEvalVal_app_lam_val,
            pureEvalVal_mkReorgEndMutClosureBody_subst hS_r.no_tmp (HLLCEnv.lookup?_set_self _ _ _)]
        refine exists_congr fun vs => and_congr_right fun ⟨hlen_vs, _⟩ => ?_
        rw [pureEvalVal_applyMergeAbsHLLC_app hS_l.no_tmp (HLLCEnv.lookup?_set_self _ _ _) hg₀ hg₁]
        simp only [pureEvalVal_app_lam_val,
          pureEvalVal_mkReorgEndMutClosureBody_subst hS_l.no_tmp hg₁,
          unpacksTuple_mkTupleVal_map, exists_eq_left, hbm₁, hbm_r]
        have hzs := lookupLoanVal_zip_endMut hv_r hlm_r hnd_A hlen_vs
        have harg₁ : A₁.loansMutTyped.map (lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) ::
            A₁'.loansMutTyped.zip (A₁'.loansMutTyped.map (lookupLoanVal (A'.loansMutTyped.zip vs))))) =
            A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip
              (A.loansMutTyped.map (lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) :: A'.loansMutTyped.zip vs))))) := by
          refine List.map_congr_left fun p hp => ?_
          rcases List.mem_cons.mp (hlm₁.symm.subset hp) with rfl | hp'
          · rw [hzs.1]; simp [lookupLoanVal]
          · have hp_ne : p ≠ (ℓ, eraseTySharp τ) := fun he => hnd_c₁.1 (he ▸ hp')
            rw [show ∀ vt, lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) :: vt) p = lookupLoanVal vt p from
                  fun vt => by simp [lookupLoanVal, Ne.symm hp_ne],
                lookupLoanVal_zip_map_self _ hnd_c₁.2 hp', hzs.2 p hp_ne]
        rw [harg₁]
        refine exists_congr fun u₁ => exists_congr fun ws₁ =>
          and_congr_right fun _ => and_congr_right fun _ => ?_
        have harg₀ : A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip ws₁ ++ A'.loansMutTyped.zip vs)) =
            A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip ws₁ ++
              A.loansMutTyped.zip (A.loansMutTyped.map
                (lookupLoanVal (((ℓ, eraseTySharp τ), hv_r) :: A'.loansMutTyped.zip vs))))) :=
          List.map_congr_left fun p hp => lookupLoanVal_append_congr_right _ _ _
            (hzs.2 p fun he => hnot_A₀ p hp (congrArg Prod.fst he)).symm
        rw [harg₀]
      · dsimp [EnvState.stepTo] at hB hf₀ hf₁
        rw [hrem_eq] at hB
        simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB_rem | rfl
        · simp only [Ω₁_rem, State.removeAbs, List.mem_filter, bne_iff_ne] at hB_rem
          have hb0 : B.absId ≠ A₀.absId := hB_rem.1.2
          have hb1 : B.absId ≠ A₁.absId := hB_rem.2
          unfold applyMergeAbsHLLC at hf₀
          simp only [HLLCEnv.lookup?_set, A', mt backVar_inj.mp hbA, ↓reduceIte,
            HLLCEnv.lookup?_erase, A₁', mt backVar_inj.mp hb1, mt backVar_inj.mp hb0] at hf₀
          rw [happly_l.lookup?_backVar_of_ne (fun idx hc => by
                simp only [h_loan_l, Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
                exact hb1 hc.1.symm)] at hf₀
          rw [happly_r.lookup?_backVar_of_ne (fun idx hc => by
                simp only [Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
                exact hbA hc.1.symm)] at hf₁
          unfold applyMergeAbsHLLC at hf₁
          simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hbA, ↓reduceIte,
            HLLCEnv.lookup?_erase, mt backVar_inj.mp hb1, mt backVar_inj.mp hb0] at hf₁
          rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
        · exact False.elim (hbA rfl)

private theorem Val.hasNoBorrowsOrBot_of_isPlainVal_local {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrowsOrBot = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Val.hasNoBorrowsOrBot, Bool.and_eq_true] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

private theorem ToAbs.update_loanMut {v_u : Val} {As : List RegionAbs}
    (hto : ToAbs v_u As) {B : RegionAbs} (hB : B ∈ As)
    {idx : Nat} {w w' v_r : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hget : B.vals[idx]? = some w)
    (hlook : w.lookup vh = some (.loanMut ℓ τ))
    (hupd : w.update vh v_r = some w')
    (hplain_vr : v_r.hasPlainTy τ = Bool.true) :
    ∃ vh_u v'_u,
      v_u.lookup vh_u = some (.loanMut ℓ τ) ∧
      v_u.update vh_u v_r = some v'_u ∧
      ToAbs v'_u (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx w' } else C)) := by
  induction hto generalizing B idx w w' vh with
  | empty _ => nomatch hB
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hc := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      have hno := Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) ℓ
      rw [hno] at hc; cases hc
    | succ _ => simp at hget
  | @sumLeft v₀ τ₁ _ _ ih =>
    obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ih hB hget hlook hupd
    exact ⟨Hole.ValHole.prepend .left vh₀, .left v'₀ τ₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
      by rw [Val.update_prepend]; simp [hu₀],
      .sumLeft hto'⟩
  | @sumRight v₀ τ₀ _ _ ih =>
    obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ih hB hget hlook hupd
    exact ⟨Hole.ValHole.prepend .right vh₀, .right v'₀ τ₀,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
      by rw [Val.update_prepend]; simp [hu₀],
      .sumRight hto'⟩
  | @pair v_l v_rp As_l As_r _ hr hdisj ihl ihr =>
    rw [List.map_append]
    rcases List.mem_append.mp hB with hBl | hBr
    · have hneR : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC hEq =>
        hdisj B.absId (List.mem_map.mpr ⟨B, hBl, rfl⟩) (hEq ▸ List.mem_map.mpr ⟨C, hC, rfl⟩)
      rw [map_updateAbs_eq_self _ hneR]
      obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ihl hBl hget hlook hupd
      refine ⟨Hole.ValHole.prepend .fst vh₀, .pair v'₀ v_rp,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
        by rw [Val.update_prepend]; simp [hu₀],
        .pair hto' hr (by rwa [map_updateAbs_absId])⟩
    · have hl := ‹ToAbs v_l As_l›
      have hneL : ∀ C ∈ As_l, C.absId ≠ B.absId := fun C hC hEq =>
        hdisj C.absId (List.mem_map.mpr ⟨C, hC, rfl⟩) (hEq ▸ List.mem_map.mpr ⟨B, hBr, rfl⟩)
      rw [map_updateAbs_eq_self _ hneL]
      obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ihr hBr hget hlook hupd
      refine ⟨Hole.ValHole.prepend .snd vh₀, .pair v_l v'₀,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
        by rw [Val.update_prepend]; simp [hu₀],
        .pair hl hto' (by rwa [map_updateAbs_absId])⟩
  | sharedBorrow _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook; cases hEq
    | succ _ => simp at hget
  | sharedLoan absId regions ℓ' v₀ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hne_here : vh ≠ .here := by intro hc; subst hc; cases hlook
      obtain ⟨v'₀, rfl⟩ := Val.update_loanShr_is_loanShr ℓ' v₀ vh v_r hupd hne_here
      exact ⟨vh, .loanShr ℓ' v'₀, hlook, hupd, by simp; exact .sharedLoan absId regions ℓ' v'₀⟩
    | succ _ => simp at hget
  | mutLoan absId regions ℓ' τ' =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hlook
      injection hEq with hℓ hτ; subst hℓ hτ
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact ⟨.here, v_r, rfl, rfl, by simp; exact .plain absId regions (Val.isPlainVal_of_hasPlainTy hplain_vr)⟩
    | succ _ => simp at hget
  | @mutBorrow ℓ_mb v_in As_in absId regions τ_mb hnoBorBot hinner hnotMem hsize hty ih =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · cases hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ₀ <;> simp [Val.lookup] at hlook
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ_mb) hlook; cases hEq
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨B_in, hB_in, idx_B, hgetB, hsetB⟩ := flatMap_vals_getElem?_set_of_nodup hinner.nodup_absId hget w'
      obtain ⟨vh_in, v'_in, hl_in, hu_in, hto'_in⟩ := ih hB_in hgetB hlook hupd
      have hplain_val := Val.isPlainVal_of_hasPlainTy hplain_vr
      have hnoBB' := Val.hasNoBorrowsOrBot_of_update hnoBorBot (Val.hasNoBorrowsOrBot_of_isPlainVal_local hplain_val) hu_in
      have hty_eq : v'_in.ty = v_in.ty := Val.update_ty_eq hl_in hu_in (Val.ty_eq_of_hasPlainTy hplain_vr)
      have hty' : v'_in.ty = τ_mb := hty_eq.trans hty
      have hsize' : v'_in.sizeof = τ_mb.sizeof := by rw [← Val.sizeof_ty, hty']
      have hnotMem' : absId ∉ (As_in.map (fun C => if C.absId == B_in.absId then { C with vals := B_in.vals.set idx_B w' } else C)).map RegionAbs.absId := by
        rwa [map_updateAbs_absId]
      refine ⟨Hole.ValHole.prepend .borrowMut vh_in, .borrowMut ℓ_mb v'_in,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl_in,
        by rw [Val.update_prepend]; simp [hu_in], ?_⟩
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.map_nil, List.set_cons_succ, hsetB]
      exact .mutBorrow absId regions hnoBB' hto'_in hnotMem' hsize' hty'

private theorem applyMergeAbsHLLC_lookup?_self (A₀ A₁ A : RegionAbs) {ρ₁ ρ₂ : HLLCEnv}
    (hno₁ : ρ₁.NoTmpVars) (hno₂ : ρ₂.NoTmpVars)
    (h0 : ρ₁.lookup? (backVar A₀.absId) = ρ₂.lookup? (backVar A₀.absId))
    (h1 : ρ₁.lookup? (backVar A₁.absId) = ρ₂.lookup? (backVar A₁.absId)) :
    (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (backVar A.absId) =
    (applyMergeAbsHLLC A₀ A₁ A ρ₂).lookup? (backVar A.absId) := by
  let P : Var → Prop := fun y => y = backVar A₀.absId ∨ y = backVar A₁.absId ∨ ∃ i, y = tmpVar i
  have htmp : ∀ i, P (tmpVar i) := fun i => .inr (.inr ⟨i, rfl⟩)
  have hzip : ∀ (ls : List (Loan × HLLC.Ty)) (n k : Nat) q x,
      (q, x) ∈ ls.zip ((List.range n).map (fun i => tmpVar (k + i))) → P x := by
    intro ls n k q x hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).2
    exact htmp _
  have hzip₂ : ∀ (ls₁ ls₂ : List (Loan × HLLC.Ty)) (n₁ n₂ k₁ k₂ : Nat) q x,
      (q, x) ∈ ls₁.zip ((List.range n₁).map (fun i => tmpVar (k₁ + i))) ++
               ls₂.zip ((List.range n₂).map (fun i => tmpVar (k₂ + i))) → P x := by
    intro ls₁ ls₂ n₁ n₂ k₁ k₂ q x hm
    rcases List.mem_append.mp hm with ha | hb
    · exact hzip _ _ _ _ _ ha
    · exact hzip _ _ _ _ _ hb
  unfold applyMergeAbsHLLC
  simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq, HLLC.Val.lam.injEq, true_and]
  refine HLLC.Expr.SubstOn.letTuple htmp _
    (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
    (fun ρa ρb h => by simp [HLLC.Expr.substMany_var, h _ (htmp 0)])
    (HLLC.Expr.SubstOn.letTuple htmp _
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
      (fun ρa ρb h => by
        simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inr (.inl rfl))]
        congr 1
        refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
        exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip _ _ _))
      (HLLC.Expr.SubstOn.letTuple htmp _
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
        (fun ρa ρb h => by
          simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inl rfl)]
          congr 1
          refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip₂ _ _ _ _ _ _))
        (HLLC.Expr.SubstOn.mkTupleExpr (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip₂ _ _ _ _ _ _))))) ρ₁ ρ₂ ?_
  rintro y (rfl | rfl | ⟨i, rfl⟩)
  · exact h0
  · exact h1
  · exact (hno₁ i).trans (hno₂ i).symm

private theorem applyMergeAbsHLLC_lookup?_eq (A₀ A₁ A : RegionAbs) {ρ₁ ρ₂ : HLLCEnv}
    (hno₁ : ρ₁.NoTmpVars) (hno₂ : ρ₂.NoTmpVars)
    (hback : ∀ b, ρ₁.lookup? (backVar b) = ρ₂.lookup? (backVar b)) :
    (∀ σ, (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) ∧
    (∀ b, (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (backVar b) =
          (applyMergeAbsHLLC A₀ A₁ A ρ₂).lookup? (backVar b)) := by
  refine ⟨fun σ => by
    unfold applyMergeAbsHLLC
    simp [symVar_ne_backVar σ A.absId, symVar_ne_backVar σ A₁.absId,
          symVar_ne_backVar σ A₀.absId], fun b => ?_⟩
  by_cases hb : b = A.absId
  · subst hb; exact applyMergeAbsHLLC_lookup?_self A₀ A₁ A hno₁ hno₂ (hback A₀.absId) (hback A₁.absId)
  · unfold applyMergeAbsHLLC
    simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hb, ↓reduceIte, HLLCEnv.lookup?_erase]
    by_cases h1 : backVar b = backVar A₁.absId
    · simp [h1]
    · by_cases h0 : backVar b = backVar A₀.absId <;> simp [h1, h0, hback b]

private theorem endMutBorrow_comm_atomicCongr_m
    {S_l S'_r : EnvState} {Ω_r : State} {h_c : Hole} {v₁ v₂ : Val}
    (hS_l : S_l.WF)
    (hlook_c : S_l.lookup h_c = some v₁)
    (hupd_c : S_l.Ω.update h_c v₂ = some Ω_r)
    (huniq_c : h_c.UniqueAbsIn S_l.Ω)
    (hatom₂ : v₂.IsAtomic)
    (hne_loan₂ : ∀ ℓ' τ', v₂ ≠ .loanMut ℓ' τ')
    (hne_bor₂ : ∀ ℓ' w, v₂ ≠ .borrowMut ℓ' w)
    (hnotPlain₂ : v₂.isPlainVal = Bool.false)
    (hcan_eq : v₂.canEndMutBor = Bool.true → v₁.canEndMutBor = Bool.true)
    (hsize_eq : v₂.sizeof = v₁.sizeof)
    (hty_eq : EqUpToRegions v₂.ty v₁.ty)
    (hlm_eq : v₁.activeLoansMut = v₂.activeLoansMut)
    (hlmt_eq : v₁.activeLoansMutTyped = v₂.activeLoansMutTyped)
    (hmk : ∀ {S₀ : EnvState} {Ω₁ : State} {h : Hole},
      S₀.lookup h = some v₁ → S₀.Ω.update h v₂ = some Ω₁ → h.UniqueAbsIn S₀.Ω →
      StateRelMEnv 0 S₀ (S₀.stepTo Ω₁ S₀.ρ))
    (hstep : IsZeroOrOneEndMutBorrowEnv (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_l := S_l.Ω
  rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty, rfl⟩
  · exact ⟨S_l, Or.inl rfl, hmk hlook_c hupd_c huniq_c⟩
  · dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hbor hupd₁ hty happly_r
    have hS_r : (S_l.stepTo Ω_r S_l.ρ).WF := (hmk hlook_c hupd_c huniq_c).preserves_wf hS_l
    have hS'_r : (S_l.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
      (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty)
    have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_c huniq_loan
    have hlook_c_r : Ω_r.lookup h_c = some v₂ := State.lookup_of_update hupd_c
    have hdisj_c_loan : h_c.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hatom₂ hloan with ⟨vh, rfl⟩ | hdisj
      · exfalso; rw [State.lookup_append hloan vh] at hlook_c_r
        obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_c_r
        exact hne_loan₂ ℓ τ heq
      · exact hdisj
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rwa [State.lookup_of_update_disjoint hdisj_c_loan hupd_c] at hloan
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hatom₂ hbor with ⟨vh, rfl⟩ | hdisj_c_bor
    · cases hbor_l_opt : Ω_l.lookup h_borrow with
      | none =>
        change Ω_l.lookup (h_borrow.append vh) = some v₁ at hlook_c
        rw [State.lookup_append_none hbor_l_opt] at hlook_c; contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some v₁ := by
          change Ω_l.lookup (h_borrow.append vh) = some v₁ at hlook_c
          rwa [State.lookup_append hbor_l_opt] at hlook_c
        obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_c
        have hw_r_eq : w_r = .borrowMut ℓ v_r :=
          Option.some.inj ((State.lookup_of_update hupd_bor_r).symm.trans hbor)
        subst hw_r_eq
        obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
          Val.borrowMut_of_update_ne_borrowMut hw_look hw_upd (hne_bor₂ ℓ v_r)
        have hv₂_can : v₂.canEndMutBor = Bool.true :=
          Val.canEndMutBor_of_lookup hvalid (Val.lookup_of_update hv_upd)
        have hvalid_l : v_l.canEndMutBor = Bool.true :=
          Val.canEndMutBor_of_lookup_update hv_look (hcan_eq hv₂_can) hv_upd hvalid
        have hsize_l : v_l.sizeof = τ.sizeof := by
          have heq := Val.update_sizeof_eq hv_look hv_upd hsize_eq; omega
        have hv_ty_rel : EqUpToRegions v_r.ty v_l.ty := Val.eqUpToRegions_ty_of_update hv_look hv_upd hty_eq
        have hloan_not_inAbs : h_loan.insideAbs ≠ Bool.true := by
          intro habs
          have hp := Val.isPlainVal_of_lookup (Val.isPlainVal_of_hasPlainTy (hplain_abs habs)) (Val.lookup_of_update hv_upd)
          rw [hnotPlain₂] at hp; cases hp
        have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true :=
          fun habs => False.elim (hloan_not_inAbs habs)
        obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
        have hupd₁_l_to_r : Ω₁_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r := by
          rw [State.update_idem hupd₁_l, ← State.update_idem hupd_bor_r, hupd₁]
        have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
        obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_l
        obtain ⟨Ω_mid, hmid_1r, hmid_l'⟩ := State.update_comm_of_disjoint hdisj_loan_bor.symm hupd₁_l_to_r hupd₂_l
        have hlook_bor_l' : Ω'_l.lookup h_borrow = some (.bot (.refMut 0 v_l.ty)) := by
          rw [State.lookup_of_update_disjoint hdisj_loan_bor hupd₂_l, State.lookup_of_update hupd₁_l]
        have hlook_mid_loan : Ω_mid.lookup h_loan = some v_l := State.lookup_of_update hmid_1r
        have hlook_mid_vh : Ω_mid.lookup (h_loan.append vh') = some v₁ := by
          rw [State.lookup_append hlook_mid_loan]; exact hv_look
        have hupd_mid_vh : Ω_mid.update (h_loan.append vh') v₂ = some Ω'_r := by
          rw [State.update_append hlook_mid_loan vh' hv_upd, State.update_idem hmid_1r v_r, hupd₂]
        have huniq_mid_vh : (h_loan.append vh').UniqueAbsIn Ω_mid :=
          (Hole.uniqueAbsIn_append_iff h_loan vh' Ω_mid).mpr ((huniq_loan.of_update hupd₁).of_update hmid_1r)
        have hty_vl : EqUpToRegions (stateValTy Ω_l v_l) τ :=
          eqUpToRegions_stateValTy_iff.mpr (hv_ty_rel.symm.trans (eqUpToRegions_stateValTy_iff.mp hty))
        obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l_opt
        have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
          Or.inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_l, ρ'_l, hloan_l, hbor_l_opt, hnotInBor, hnotInAbs,
            hvalid_l, hupd₁_l, hupd₂_l, happly_l, hsize_l, hplain_abs_l, huniq_loan_l, hty_vl, rfl⟩
        have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
        have hstep_bot : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω_mid ρ'_l) :=
          StateRelMEnv.botCongr (S_l := S_l.stepTo Ω'_l ρ'_l) hlook_bor_l' hmid_l'
            (.refMut 0 0 hv_ty_rel.symm) (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        have hstep_c : StateRelMEnv 0 (S_l.stepTo Ω_mid ρ'_l) (S_l.stepTo Ω'_r ρ'_l) :=
          hmk (S₀ := S_l.stepTo Ω_mid ρ'_l) hlook_mid_vh hupd_mid_vh huniq_mid_vh
        have hpost := hstep_bot.trans_zero_right hstep_c
        exact ⟨_, hs_l, hpost.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
          (hpost.preserves_wf hS'_l) hS'_r
          (fun σ _ => by dsimp [EnvState.stepTo]; rw [happly_l.lookup?_symVar, happly_r.lookup?_symVar])
          (fun B _ f₀ f₁ hf₀ hf₁ => by
            have hne_root : ∀ idx, h_loan.root ≠ .abs B.absId idx := fun idx hr =>
              hloan_not_inAbs (Hole.insideAbs_eq_true_of_root_abs hr)
            dsimp [EnvState.stepTo] at hf₀ hf₁
            rw [happly_l.lookup?_backVar_of_ne hne_root] at hf₀
            rw [happly_r.lookup?_backVar_of_ne hne_root] at hf₁
            rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))⟩
    · have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
        rwa [State.lookup_of_update_disjoint hdisj_c_bor hupd_c] at hbor
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_c_bor hupd_c hupd₁_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq1; subst hEq1
      obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_c_loan hc₂ hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with hEq2; subst hEq2
      have hlook'_c : Ω'_l.lookup h_c = some v₁ := by
        rw [State.lookup_of_update_disjoint hdisj_c_loan.symm hupd₂_l,
            State.lookup_of_update_disjoint hdisj_c_bor.symm hupd₁_l]; exact hlook_c
      exact endMutBorrow_finish_same_env hS_l hS_r hS'_r hloan_l hbor_l hnotInBor hnotInAbs hvalid
        hupd₁_l hupd₂_l hsize_r hplain_abs huniq_loan_l
        (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)) happly_r rfl
        (SameFindAbsLoansMut.of_update hlook_c hupd_c hlm_eq hlmt_eq)
        (SameFindAbsLoansMut.of_update hlook'_c hd₂ hlm_eq hlmt_eq)
        (fun ρ'_l _ => hmk (S₀ := S_l.stepTo Ω'_l ρ'_l) hlook'_c hd₂
          ((huniq_c.of_update hupd₁_l).of_update hupd₂_l))

private theorem holeUpdateVal?_root (ρ : HLLCEnv) (h : Hole) (rhs : HLLC.Val)
    (id_r : Ident) (hv_upd : HLLC.Val)
    (hupd : holeUpdateVal? ρ h rhs = some (id_r, hv_upd)) : h.root = .id id_r := by
  induction h generalizing rhs with
  | id x => injection hupd with e; injection e with e₁ _; subst e₁; rfl
  | abs _ _ => cases hupd
  | step h δ ih =>
    cases δ <;> simp only [holeUpdateVal?] at hupd
    · cases hprev : evalHolePrev? ρ h with
      | none => simp [hprev] at hupd
      | some w => cases w <;> simp [hprev] at hupd; exact ih _ hupd
    · cases hprev : evalHolePrev? ρ h with
      | none => simp [hprev] at hupd
      | some w => cases w <;> simp [hprev] at hupd; exact ih _ hupd
    · exact ih _ hupd
    · exact ih _ hupd
    · exact ih _ hupd
    · exact ih _ hupd

private theorem ApplyReorgEndMutEnv.lookup?_anonVar_of_ne_root
    {Ω Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {ρ ρ' : HLLCEnv} {u : Unnamed}
    (h : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ')
    (hne : h_loan.root ≠ .id (.unnamed u)) :
    ρ'.lookup? (anonVar u) = ρ.lookup? (anonVar u) := by
  cases h with
  | absSome _ _ _ _ _ => exact HLLCEnv.lookup?_set_ne (anonVar_ne_backVar u _)
  | absNone _ _ => rfl
  | @envRoot hv? _ _ =>
    unfold applyHoleUpdateEnv
    cases hbind : hv?.bind (holeUpdateVal? ρ h_loan) with
    | none => rfl
    | some p =>
      rcases p with ⟨id_r, hv_u⟩
      cases hv? with
      | none => cases hbind
      | some rhs =>
        have hr := holeUpdateVal?_root ρ h_loan rhs id_r hv_u hbind
        have hne_id : anonVar u ≠ identToHLLC id_r :=
          fun heq => hne (((@identToHLLC_inj id_r (.unnamed u)).mp heq.symm) ▸ hr)
        simp [HLLCEnv.lookup?_set, hne_id]

private theorem findAbs?_pushAbsList_ne (Ω : State) (As : List RegionAbs) {a : AbsId}
    (hne : ∀ C ∈ As, C.absId ≠ a) :
    (Ω.pushAbsList As).findAbs? a = Ω.findAbs? a := by
  unfold State.findAbs? State.pushAbsList
  rw [List.find?_append]
  cases Ω.abs.find? (fun C => C.absId == a) with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun C hC => by simp [beq_iff_eq, hne C hC]

private theorem ToAbsEnv.lookup?_sym_back_ne {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat} (h : ToAbsEnv e_u v As ρ idx ρ_out) :
    (∀ σ, ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
    (∀ b, (∀ A ∈ As, A.absId ≠ b) → ρ_out.lookup? (backVar b) = ρ.lookup? (backVar b)) := by
  induction h with
  | empty _ => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | plain absId _ _ | sharedBorrow absId _ _ _ | mutLoan absId _ _ _ =>
    refine ⟨fun σ => by simp [symVar_ne_backVar σ absId], fun b hne => ?_⟩
    simp [mt backVar_inj.mp (hne _ (List.mem_singleton.mpr rfl)).symm]
  | sharedLoan absId _ _ _ =>
    unfold applyToAbsSharedLoanEnv
    refine ⟨fun σ => by simp [symVar_ne_backVar σ absId], fun b hne => ?_⟩
    simp [mt backVar_inj.mp (hne _ (List.mem_singleton.mpr rfl)).symm]
  | mutBorrow absId _ _ _ _ _ _ =>
    unfold applyToAbsMutBorrowEnv
    refine ⟨fun σ => by simp [symVar_ne_backVar σ absId], fun b hne => ?_⟩
    simp [mt backVar_inj.mp (hne _ (List.mem_singleton.mpr rfl)).symm]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    exact ⟨fun σ => (ihr.1 σ).trans (ihl.1 σ), fun b hne =>
      (ihr.2 b fun A hA => hne A (List.mem_append_right _ hA)).trans
      (ihl.2 b fun A hA => hne A (List.mem_append_left _ hA))⟩

private def ValHLLCShape : Val → HLLC.Val → Prop
  | .pair v₀ v₁, .pair a b => ValHLLCShape v₀ a ∧ ValHLLCShape v₁ b
  | .pair _ _, _ => False
  | .left v _, .inl a => ValHLLCShape v a
  | .left _ _, _ => False
  | .right v _, .inr a => ValHLLCShape v a
  | .right _ _, _ => False
  | .borrowMut _ v, hv => ValHLLCShape v hv
  | .loanShr _ v, hv => ValHLLCShape v hv
  | .ignored _, _ => False
  | _, _ => True

private theorem ValHLLCShape.of_evalValWithPrev {Ω : State} {ρ : HLLCEnv}
    {v : Val} {prev? : Option HLLC.Val} {hv : HLLC.Val}
    (h : EvalValWithPrev Ω ρ v prev? (some hv)) : ValHLLCShape v hv := by
  generalize hout : (some hv : Option HLLC.Val) = out at h
  induction h generalizing hv with
  | @pair _ _ _ a? b? _ _ ih₀ ih₁ =>
    cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact ⟨ih₀ rfl, ih₁ rfl⟩
  | @left _ _ _ a? _ ih | @right _ _ _ a? _ ih =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact ih rfl
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hout
  | ignored _ _ => cases hout
  | lit _ _ | sym _ _ _ | borrowShr _ _ _ _ | borrowRes _ _ _ _ | bot _ _ | loanMut _ _ _ => trivial

private theorem ValHLLCShape.of_evalVal {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (h : EvalVal Ω ρ v (some hv)) : ValHLLCShape v hv :=
  ValHLLCShape.of_evalValWithPrev (EvalValWithPrev.of_evalVal_some h none)

private inductive ValHoleHLLCUpdate (rhs : HLLC.Val) : ValHole → HLLC.Val → HLLC.Val → Prop where
  | here (hv : HLLC.Val) : ValHoleHLLCUpdate rhs .here hv rhs
  | fst {vh : ValHole} {a a' b : HLLC.Val} (h : ValHoleHLLCUpdate rhs vh a a') :
      ValHoleHLLCUpdate rhs (Hole.ValHole.prepend .fst vh) (.pair a b) (.pair a' b)
  | snd {vh : ValHole} {a b b' : HLLC.Val} (h : ValHoleHLLCUpdate rhs vh b b') :
      ValHoleHLLCUpdate rhs (Hole.ValHole.prepend .snd vh) (.pair a b) (.pair a b')
  | left {vh : ValHole} {a a' : HLLC.Val} (h : ValHoleHLLCUpdate rhs vh a a') :
      ValHoleHLLCUpdate rhs (Hole.ValHole.prepend .left vh) (.inl a) (.inl a')
  | right {vh : ValHole} {a a' : HLLC.Val} (h : ValHoleHLLCUpdate rhs vh a a') :
      ValHoleHLLCUpdate rhs (Hole.ValHole.prepend .right vh) (.inr a) (.inr a')
  | borrowMut {vh : ValHole} {a a' : HLLC.Val} (h : ValHoleHLLCUpdate rhs vh a a') :
      ValHoleHLLCUpdate rhs (Hole.ValHole.prepend .borrowMut vh) a a'
  | loanShr {vh : ValHole} {a a' : HLLC.Val} (h : ValHoleHLLCUpdate rhs vh a a') :
      ValHoleHLLCUpdate rhs (Hole.ValHole.prepend .loanShr vh) a a'

private theorem ValHoleHLLCUpdate.exists_of_shape {w w' v_r : Val} {vh : ValHole} {hw rhs : HLLC.Val}
    (hshape : ValHLLCShape w hw) (hshape_r : ValHLLCShape v_r rhs)
    (hupd : w.update vh v_r = some w') :
    ∃ hw', ValHoleHLLCUpdate rhs vh hw hw' ∧ ValHLLCShape w' hw' := by
  induction w generalizing vh hw w' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact ⟨rhs, .here hw, hshape_r⟩
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> cases hupd
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hw with
    | pair a b =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact ⟨rhs, .here _, hshape_r⟩
      · rw [Val.update_prepend] at hupd
        cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try contradiction
        · obtain ⟨_, hu₀, rfl⟩ := hupd; obtain ⟨a', hh₀, hs₀⟩ := ih₀ hshape.1 hu₀
          exact ⟨.pair a' b, .fst hh₀, ⟨hs₀, hshape.2⟩⟩
        · obtain ⟨_, hu₁, rfl⟩ := hupd; obtain ⟨b', hh₁, hs₁⟩ := ih₁ hshape.2 hu₁
          exact ⟨.pair a b', .snd hh₁, ⟨hshape.1, hs₁⟩⟩
    | _ => cases hshape
  | left _ _ ih =>
    cases hw with
    | inl a =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact ⟨rhs, .here _, hshape_r⟩
      · rw [Val.update_prepend] at hupd
        cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try contradiction
        obtain ⟨_, hu₀, rfl⟩ := hupd; obtain ⟨a', hh₀, hs₀⟩ := ih hshape hu₀
        exact ⟨.inl a', .left hh₀, hs₀⟩
    | _ => cases hshape
  | right _ _ ih =>
    cases hw with
    | inr a =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact ⟨rhs, .here _, hshape_r⟩
      · rw [Val.update_prepend] at hupd
        cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try contradiction
        obtain ⟨_, hu₀, rfl⟩ := hupd; obtain ⟨a', hh₀, hs₀⟩ := ih hshape hu₀
        exact ⟨.inr a', .right hh₀, hs₀⟩
    | _ => cases hshape
  | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact ⟨rhs, .here _, hshape_r⟩
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;> try contradiction
      obtain ⟨_, hu₀, rfl⟩ := hupd; obtain ⟨a', hh₀, hs₀⟩ := ih hshape hu₀
      first | exact ⟨a', .borrowMut hh₀, hs₀⟩ | exact ⟨a', .loanShr hh₀, hs₀⟩

private theorem holeUpdateVal?_of_valHoleHLLCUpdate {ρ : HLLCEnv} {rhs hv₀ hv'₀ : HLLC.Val}
    {vh : ValHole} {h₀ : Hole}
    (h : ValHoleHLLCUpdate rhs vh hv₀ hv'₀) (hevp : evalHolePrev? ρ h₀ = some hv₀) :
    holeUpdateVal? ρ (h₀.append vh) rhs = holeUpdateVal? ρ h₀ hv'₀ := by
  induction h generalizing h₀ with
  | here _ => rfl
  | fst _ ih =>
    rw [Hole.append_prepend, ih (h₀ := .step h₀ .fst) (by simp [evalHolePrev?, hevp, fstHLLCOpt])]
    simp [holeUpdateVal?, hevp]
  | snd _ ih =>
    rw [Hole.append_prepend, ih (h₀ := .step h₀ .snd) (by simp [evalHolePrev?, hevp, sndHLLCOpt])]
    simp [holeUpdateVal?, hevp]
  | left _ ih =>
    rw [Hole.append_prepend, ih (h₀ := .step h₀ .left) (by simp [evalHolePrev?, hevp, inlPrevHLLCOpt])]; rfl
  | right _ ih =>
    rw [Hole.append_prepend, ih (h₀ := .step h₀ .right) (by simp [evalHolePrev?, hevp, inrPrevHLLCOpt])]; rfl
  | borrowMut _ ih => rw [Hole.append_prepend, ih (h₀ := .step h₀ .borrowMut) hevp]; rfl
  | loanShr _ ih => rw [Hole.append_prepend, ih (h₀ := .step h₀ .loanShr) hevp]; rfl

private theorem badInShared_pos_of_lookup_loanMut {u : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook : u.lookup vh = some (.loanMut ℓ τ)) : 1 ≤ u.badInShared := by
  induction u generalizing vh with
  | loanMut _ _ => simp [Val.badInShared]
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      exact ih hlook
  | pair _ _ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      · have := ih₀ hlook; simp only [Val.badInShared]; omega
      · have := ih₁ hlook; simp only [Val.badInShared]; omega

private theorem ToAbs.activeLoansMutTyped_eq {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped = v.activeLoansMutTyped := by
  induction h with
  | empty hp => exact (Val.activeLoansMutTyped_of_hasNoLoansOrBorrows hp).symm
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp
  | sumLeft _ ih | sumRight _ ih | mutBorrow _ _ _ _ _ _ _ ih => simpa [Val.activeLoansMutTyped] using ih
  | pair _ _ _ ihl ihr => simp [List.flatMap_append, Val.activeLoansMutTyped, ihl, ihr]

private theorem activeLoansMutTyped_perm_of_update_loanMut {u v_r u' : Val} {vh : ValHole}
    {ℓ : Loan} {τ : Ty} (hlook : u.lookup vh = some (.loanMut ℓ τ))
    (hupd : u.update vh v_r = some u') (hvr : v_r.activeLoansMutTyped = []) :
    ((ℓ, eraseTySharp τ) :: u'.activeLoansMutTyped).Perm u.activeLoansMutTyped := by
  induction u generalizing vh u' with
  | loanMut ℓ' _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hlook
    cases hEq; simp only [Val.update, Option.some.injEq] at hupd; subst hupd
    simp [hvr, Val.activeLoansMutTyped]
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨_, hu₀, rfl⟩ := hupd; simpa [Val.activeLoansMutTyped] using ih hlook hu₀
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨_, hu₀, rfl⟩ := hupd
        simpa [Val.activeLoansMutTyped] using (ih₀ hlook hu₀).append_right v₁.activeLoansMutTyped
      · obtain ⟨_, hu₁, rfl⟩ := hupd
        simpa [Val.activeLoansMutTyped] using
          List.perm_middle.symm.trans ((ih₁ hlook hu₁).append_left v₀.activeLoansMutTyped)

private def evalReconstruct : Val → HLLC.Val → List ((Loan × HLLC.Ty) × HLLC.Val) → HLLC.Val
  | .loanMut ℓ τ, _, vt => lookupLoanVal vt (ℓ, eraseTySharp τ)
  | .pair v₀ v₁, .pair a b, vt => .pair (evalReconstruct v₀ a vt) (evalReconstruct v₁ b vt)
  | .left v _, .inl a, vt => .inl (evalReconstruct v a vt)
  | .right v _, .inr a, vt => .inr (evalReconstruct v a vt)
  | .borrowMut _ v, hu, vt => evalReconstruct v hu vt
  | .loanShr _ v, hu, vt => evalReconstruct v hu vt
  | _, hu, _ => hu

private theorem evalReconstruct_of_loans_empty {w : Val} {hu : HLLC.Val}
    (hemp : w.activeLoansMut = []) (hshape : ValHLLCShape w hu)
    (vt : List ((Loan × HLLC.Ty) × HLLC.Val)) :
    evalReconstruct w hu vt = hu := by
  induction w generalizing hu with
  | loanMut _ _ => simp [Val.activeLoansMut] at hemp
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hemp hshape
  | left _ _ ih =>
    cases hu <;> try cases hshape
    exact congrArg HLLC.Val.inl (ih hemp hshape)
  | right _ _ ih =>
    cases hu <;> try cases hshape
    exact congrArg HLLC.Val.inr (ih hemp hshape)
  | pair _ _ ih₀ ih₁ =>
    cases hu with
    | pair a b =>
      simp only [Val.activeLoansMut, List.append_eq_nil_iff] at hemp
      dsimp only [evalReconstruct]
      rw [ih₀ hemp.1 hshape.1, ih₁ hemp.2 hshape.2]
    | _ => cases hshape

private theorem evalReconstruct_congr {w : Val} {hu : HLLC.Val}
    {vt₁ vt₂ : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (heq : ∀ q ∈ w.activeLoansMutTyped, lookupLoanVal vt₁ q = lookupLoanVal vt₂ q) :
    evalReconstruct w hu vt₁ = evalReconstruct w hu vt₂ := by
  induction w generalizing hu with
  | loanMut _ _ => exact heq _ (.head _)
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih heq
  | left _ _ ih => cases hu <;> first | rfl | exact congrArg HLLC.Val.inl (ih heq)
  | right _ _ ih => cases hu <;> first | rfl | exact congrArg HLLC.Val.inr (ih heq)
  | pair _ _ ih₀ ih₁ =>
    cases hu with
    | pair a b =>
      dsimp only [evalReconstruct]
      rw [ih₀ (fun q hq => heq q (List.mem_append_left _ hq)),
          ih₁ (fun q hq => heq q (List.mem_append_right _ hq))]
    | _ => rfl

private theorem evalReconstruct_update_loanMut {w v_r w' : Val} {vh : ValHole}
    {ℓ : Loan} {τ : Ty} {hv_v hw hw' : HLLC.Val}
    {vt₁ vt₂ : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (hlook : w.lookup vh = some (.loanMut ℓ τ))
    (hupd : w.update vh v_r = some w')
    (hupd_hllc : ValHoleHLLCUpdate hv_v vh hw hw')
    (hvr_loans : v_r.activeLoansMut = [])
    (hvr_shape : ValHLLCShape v_r hv_v)
    (hvt_self : lookupLoanVal vt₁ (ℓ, eraseTySharp τ) = hv_v)
    (hvt_other : ∀ q ∈ w'.activeLoansMutTyped, lookupLoanVal vt₁ q = lookupLoanVal vt₂ q) :
    evalReconstruct w' hw' vt₂ = evalReconstruct w hw vt₁ := by
  induction hupd_hllc generalizing w w' with
  | here _ =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd
    rw [evalReconstruct_of_loans_empty hvr_loans hvr_shape]; exact hvt_self.symm
  | fst _ ih =>
    rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
    cases w <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hlook hupd <;> try contradiction
    obtain ⟨_, hu₀, rfl⟩ := hupd
    dsimp only [evalReconstruct]
    rw [ih hlook hu₀ (fun q hq => hvt_other q (List.mem_append_left _ hq)),
        evalReconstruct_congr (fun q hq => (hvt_other q (List.mem_append_right _ hq)).symm)]
  | snd _ ih =>
    rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
    cases w <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hlook hupd <;> try contradiction
    obtain ⟨_, hu₁, rfl⟩ := hupd
    dsimp only [evalReconstruct]
    rw [evalReconstruct_congr (fun q hq => (hvt_other q (List.mem_append_left _ hq)).symm),
        ih hlook hu₁ (fun q hq => hvt_other q (List.mem_append_right _ hq))]
  | left _ ih =>
    rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
    cases w <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hlook hupd <;> try contradiction
    obtain ⟨_, hu₀, rfl⟩ := hupd; exact congrArg HLLC.Val.inl (ih hlook hu₀ hvt_other)
  | right _ ih =>
    rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
    cases w <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hlook hupd <;> try contradiction
    obtain ⟨_, hu₀, rfl⟩ := hupd; exact congrArg HLLC.Val.inr (ih hlook hu₀ hvt_other)
  | borrowMut _ ih | loanShr _ ih =>
    rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
    cases w <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hlook hupd <;> try contradiction
    obtain ⟨_, hu₀, rfl⟩ := hupd; dsimp only [evalReconstruct]; exact ih hlook hu₀ hvt_other

private theorem substOn_reconstructBorrowedVal {P : Var → Prop}
    (v : Val) {e_u : HLLC.Expr} {table : List ((Loan × HLLC.Ty) × Var)}
    (he_closed : ∀ ρ, e_u.substMany ρ = e_u)
    (ht : ∀ q x, (q, x) ∈ table → P x) :
    HLLC.Expr.SubstOn P (reconstructBorrowedVal v e_u table) := by
  induction v generalizing e_u with
  | loanMut ℓ τ => exact HLLC.Expr.SubstOn.lookupLoanVarExpr (ℓ, eraseTySharp τ) ht
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    exact fun ρ₁ ρ₂ _ => by simp [reconstructBorrowedVal, he_closed]
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih he_closed
  | pair v₀ v₁ ih₀ ih₁ =>
    unfold reconstructBorrowedVal
    by_cases hemp : (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty
    · exact fun ρ₁ ρ₂ _ => by simp [hemp, he_closed]
    · exact fun ρ₁ ρ₂ h => by
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.substMany_pair]
        rw [ih₀ (fun ρ => by simp [HLLC.Expr.substMany_fst, he_closed]) ρ₁ ρ₂ h,
            ih₁ (fun ρ => by simp [HLLC.Expr.substMany_snd, he_closed]) ρ₁ ρ₂ h]
  | left v₀ _ ih =>
    unfold reconstructBorrowedVal
    by_cases hemp : v₀.activeLoansMut.isEmpty
    · exact fun ρ₁ ρ₂ _ => by simp [hemp, he_closed]
    · exact fun ρ₁ ρ₂ h => by
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.substMany_inl]
        rw [ih (fun ρ => by simp [HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var, he_closed]) ρ₁ ρ₂ h]
  | right v₀ _ ih =>
    unfold reconstructBorrowedVal
    by_cases hemp : v₀.activeLoansMut.isEmpty
    · exact fun ρ₁ ρ₂ _ => by simp [hemp, he_closed]
    · exact fun ρ₁ ρ₂ h => by
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.substMany_inr]
        rw [ih (fun ρ => by simp [HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var, he_closed]) ρ₁ ρ₂ h]

private theorem pureEvalVal_reconstructBorrowedVal_substMany
    {v : Val} {e_u : HLLC.Expr} {hu : HLLC.Val}
    {ps : List (Loan × HLLC.Ty)} {xs : List Var} {vs : List HLLC.Val} {σ : HLLCEnv}
    (he_closed : ∀ ρ, e_u.substMany ρ = e_u)
    (he_ev : ∀ w, PureEvalVal e_u w ↔ w = hu)
    (hshape : ValHLLCShape v hu)
    (h₁ : ps.length = xs.length) (h₂ : xs.length = vs.length)
    (hlook : ∀ x w, (x, w) ∈ xs.zip vs → σ.lookup? x = some w) (out : HLLC.Val) :
    PureEvalVal ((reconstructBorrowedVal v e_u (ps.zip xs)).substMany σ) out ↔
      out = evalReconstruct v hu (ps.zip vs) := by
  induction v generalizing e_u hu out with
  | loanMut ℓ τ =>
    dsimp only [reconstructBorrowedVal, evalReconstruct]
    rw [lookupLoanVarExpr_zip_substMany h₁ h₂ hlook, pureEvalVal_val, eq_comm]
  | ignored _ => cases hshape
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ =>
    dsimp only [reconstructBorrowedVal, evalReconstruct]; rw [he_closed, he_ev]
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih he_closed he_ev hshape out
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hu with
    | pair a b =>
      unfold reconstructBorrowedVal
      by_cases hemp : (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty
      · simp only [hemp, ↓reduceIte, he_closed, he_ev]
        rw [evalReconstruct_of_loans_empty (w := .pair v₀ v₁) (List.isEmpty_iff.mp hemp) hshape]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.substMany_pair, pureEvalVal_pair]
        have he₀ := ih₀ (e_u := .fst e_u) (fun ρ => by simp [HLLC.Expr.substMany_fst, he_closed])
          (fun w => by simp [pureEvalVal_fst, he_ev]) hshape.1
        have he₁ := ih₁ (e_u := .snd e_u) (fun ρ => by simp [HLLC.Expr.substMany_snd, he_closed])
          (fun w => by simp [pureEvalVal_snd, he_ev]) hshape.2
        simp only [he₀, he₁]; dsimp only [evalReconstruct]
        exact ⟨fun ⟨_, _, h, rfl, rfl⟩ => h, fun h => ⟨_, _, h, rfl, rfl⟩⟩
    | _ => cases hshape
  | left v₀ τ₁ ih =>
    cases hu with
    | inl a =>
      unfold reconstructBorrowedVal
      by_cases hemp : v₀.activeLoansMut.isEmpty
      · simp only [hemp, ↓reduceIte, he_closed, he_ev]
        rw [evalReconstruct_of_loans_empty (w := .left v₀ τ₁) (List.isEmpty_iff.mp hemp) hshape]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.substMany_inl, pureEvalVal_inl]
        have he₀ := ih (e_u := .matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
          (fun ρ => by simp [HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var, he_closed])
          (fun w => by simp [pureEvalVal_matchSum, he_ev, HLLC.Expr.subst, eq_comm]) hshape
        simp only [he₀]; dsimp only [evalReconstruct]
        exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    | _ => cases hshape
  | right v₀ τ₀ ih =>
    cases hu with
    | inr a =>
      unfold reconstructBorrowedVal
      by_cases hemp : v₀.activeLoansMut.isEmpty
      · simp only [hemp, ↓reduceIte, he_closed, he_ev]
        rw [evalReconstruct_of_loans_empty (w := .right v₀ τ₀) (List.isEmpty_iff.mp hemp) hshape]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, HLLC.Expr.substMany_inr, pureEvalVal_inr]
        have he₀ := ih (e_u := .matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))
          (fun ρ => by simp [HLLC.Expr.substMany_matchSum, HLLC.Expr.substMany_var, he_closed])
          (fun w => by simp [pureEvalVal_matchSum, he_ev, HLLC.Expr.subst, eq_comm]) hshape
        simp only [he₀]; dsimp only [evalReconstruct]
        exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    | _ => cases hshape

private theorem pureEvalVal_applyToAbsMutBorrowEnv_app
    {v_a : Val} {As_a : List RegionAbs} {absId : AbsId}
    {ρ_a : HLLCEnv} {idx₀ : Nat} {hu f arg out : HLLC.Val}
    (hshape : ValHLLCShape v_a hu)
    (hf : (applyToAbsMutBorrowEnv (.val hu) v_a As_a absId ρ_a idx₀).lookup? (backVar absId) = some f) :
    PureEvalVal (.app (.val f) (.val arg)) out ↔
      ∃ vs, UnpacksTuple ((As_a.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).length arg vs ∧
        out = evalReconstruct v_a hu (((As_a.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).zip vs) := by
  unfold applyToAbsMutBorrowEnv at hf
  rw [HLLCEnv.lookup?_set_self, HLLC.Expr.substMany_val] at hf
  injection hf with hf_eq; subst hf_eq
  let loansTyped := (As_a.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
  let q := loansTyped.length
  let loanVars := (List.range q).map (fun i => tmpVar (idx₀ + 1 + i))
  have hlv_ne : ∀ x ∈ loanVars, ∀ j, idx₀ + 1 + q ≤ j → x ≠ tmpVar j := by
    intro _ hx _ _ hEq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi; have := tmpVar_inj.mp hEq; omega
  rw [pureEvalVal_app_lam_val,
      show ∀ b : HLLC.Expr, b.subst (tmpVar idx₀) arg = b.substMany (HLLCEnv.set [] (tmpVar idx₀) arg) from
        fun b => subst_substMany_of_lookup?_none (σ := ([] : HLLCEnv)) rfl arg,
      pureEvalVal_letTuple_substMany loanVars _ _ (idx₀ + 1 + q) _ out hlv_ne
        (substOn_reconstructBorrowedVal v_a (fun _ => HLLC.Expr.substMany_val hu _)
          (fun _ x hm => hlv_ne x (List.of_mem_zip hm).2))]
  have harg : ∀ (P : HLLC.Val → List HLLC.Val → Prop),
      (∃ w vs, PureEvalVal ((HLLC.Expr.var (tmpVar idx₀)).substMany (HLLCEnv.set [] (tmpVar idx₀) arg)) w ∧ P w vs) ↔
        ∃ vs, P arg vs := fun _ => by simp [HLLC.Expr.substMany_var, pureEvalVal_val]
  have hlen_lv : loanVars.length = loansTyped.length := by
    simp only [loanVars, List.length_map, List.length_range]; rfl
  rw [harg, congrArg UnpacksTuple hlen_lv]
  refine exists_congr fun vs => and_congr_right fun ⟨hlen_vs, _⟩ => ?_
  exact pureEvalVal_reconstructBorrowedVal_substMany
    (fun _ => HLLC.Expr.substMany_val hu _) (fun _ => by simp [pureEvalVal_val, eq_comm])
    hshape hlen_lv.symm (hlen_lv.trans hlen_vs.symm)
    (fun x w => lookup?_setVarsEnv_zip loanVars vs _ (nodup_map_range_tmpVar (idx₀ + 1) q)
      (hlen_lv.trans hlen_vs.symm)) out

private theorem ToAbsEnv.update_loanMut {e_u : HLLC.Expr} {v_u : Val} {As : List RegionAbs}
    {ρ₁ ρ₁_out : HLLCEnv} {idx₀ : Nat} {hv_u hv_v : HLLC.Val}
    (hto : ToAbsEnv e_u v_u As ρ₁ idx₀ ρ₁_out) (he : e_u = .val hv_u)
    (hshape : ValHLLCShape v_u hv_u) (hclean : v_u.badLoanShrClean = 0)
    {B : RegionAbs} (hB : B ∈ As) (hnd_B : (B.loansMutTyped.map Prod.fst).Nodup)
    {idx : Nat} {w w' v_r : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hget : B.vals[idx]? = some w) (hlook : w.lookup vh = some (.loanMut ℓ τ))
    (hupd : w.update vh v_r = some w') (hplain_vr : v_r.hasPlainTy τ = Bool.true)
    (hshape_vr : ValHLLCShape v_r hv_v) :
    ∃ vh_u v'_u hv'_u,
      v_u.lookup vh_u = some (.loanMut ℓ τ) ∧
      v_u.update vh_u v_r = some v'_u ∧
      ValHoleHLLCUpdate hv_v vh_u hv_u hv'_u ∧
      ∀ ρ₂, ∃ ρ₂_out,
        ToAbsEnv (.val hv'_u) v'_u
          (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx w' } else C)) ρ₂ idx₀ ρ₂_out ∧
        (∀ D ∈ As, D.absId ≠ B.absId → ρ₂_out.lookup? (backVar D.absId) = ρ₁_out.lookup? (backVar D.absId)) ∧
        (∀ f' g (ρ_r : HLLCEnv), ρ_r.NoTmpVars →
          ρ₂_out.lookup? (backVar B.absId) = some f' →
          ρ₁_out.lookup? (backVar B.absId) = some g →
          ρ_r.lookup? (backVar B.absId) = some g →
          ClosureEquiv f' (.lam (tmpVar 0)
            ((mkReorgEndMutClosureBody B.absId B { B with vals := B.vals.set idx w' } ℓ τ (.val hv_v)).substMany ρ_r))) := by
  induction hto generalizing hv_u B idx w w' vh with
  | empty _ => nomatch hB
  | plain _ _ hplain =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hc := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) ℓ] at hc
      cases hc
    | succ _ => simp at hget
  | sharedBorrow _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook; cases hEq
    | succ _ => simp at hget
  | sharedLoan _ _ ℓ' v₀ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hp := badInShared_pos_of_lookup_loanMut hlook
      simp only [Val.badLoanShrClean, Val.badInShared] at hclean hp; omega
    | succ _ => simp at hget
  | @sumLeft _ v₀ τ₁ _ _ _ _ _ ih =>
    subst he
    cases hv_u with
    | inl a =>
      obtain ⟨vh₀, v'₀, a', hl₀, hu₀, hh₀, hrec⟩ := ih rfl hshape hclean hB hnd_B hget hlook hupd
      refine ⟨Hole.ValHole.prepend .left vh₀, .left v'₀ τ₁, .inl a',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
        by rw [Val.update_prepend]; simp [hu₀], .left hh₀, fun ρ₂ => ?_⟩
      obtain ⟨ρ₂_out, hta, hne, heq⟩ := hrec ρ₂
      exact ⟨ρ₂_out, .sumLeft hta, hne, heq⟩
    | _ => cases hshape
  | @sumRight _ v₀ τ₀ _ _ _ _ _ ih =>
    subst he
    cases hv_u with
    | inr a =>
      obtain ⟨vh₀, v'₀, a', hl₀, hu₀, hh₀, hrec⟩ := ih rfl hshape hclean hB hnd_B hget hlook hupd
      refine ⟨Hole.ValHole.prepend .right vh₀, .right v'₀ τ₀, .inr a',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
        by rw [Val.update_prepend]; simp [hu₀], .right hh₀, fun ρ₂ => ?_⟩
      obtain ⟨ρ₂_out, hta, hne, heq⟩ := hrec ρ₂
      exact ⟨ρ₂_out, .sumRight hta, hne, heq⟩
    | _ => cases hshape
  | @pair _ v_l v_rp As_l As_r _ _ _ _ hl hr hdisj ihl ihr =>
    subst he
    cases hv_u with
    | pair a b =>
      simp only [Val.badLoanShrClean] at hclean
      rw [List.map_append]
      rcases List.mem_append.mp hB with hBl | hBr
      · have hneR : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC hEq =>
          hdisj B.absId (List.mem_map_of_mem hBl) (hEq ▸ List.mem_map_of_mem hC)
        rw [map_updateAbs_eq_self _ hneR]
        obtain ⟨vh₀, v'₀, a', hl₀, hu₀, hh₀, hrec⟩ :=
          ihl rfl hshape.1 (by omega) hBl hnd_B hget hlook hupd
        refine ⟨Hole.ValHole.prepend .fst vh₀, .pair v'₀ v_rp, .pair a' b,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
          by rw [Val.update_prepend]; simp [hu₀], .fst hh₀, fun ρ₂ => ?_⟩
        obtain ⟨ρ₂_mid, hta_l, hne_l, heq_l⟩ := hrec ρ₂
        obtain ⟨ρ₂_out, hta_r, _, hb_r, hm_r⟩ :=
          ToAbsEnv.reexec_closed hr (fun _ => HLLC.Expr.substMany_val b _) ρ₂_mid
        refine ⟨ρ₂_out, .pair hta_l hta_r (by rwa [map_updateAbs_absId]), fun D hD hDB => ?_,
          fun f' g ρ_r hno_r hf' hg => heq_l f' g ρ_r hno_r
            (((hb_r B.absId hneR).1).symm.trans hf') (((hb_r B.absId hneR).2).symm.trans hg)⟩
        rcases List.mem_append.mp hD with hDl | hDr
        · have hnotR : ∀ C ∈ As_r, C.absId ≠ D.absId := fun C hC hEq =>
            hdisj D.absId (List.mem_map_of_mem hDl) (hEq ▸ List.mem_map_of_mem hC)
          exact ((hb_r D.absId hnotR).1).trans ((hne_l D hDl hDB).trans ((hb_r D.absId hnotR).2).symm)
        · exact hm_r D hDr
      · have hneL : ∀ C ∈ As_l, C.absId ≠ B.absId := fun C hC hEq =>
          hdisj C.absId (List.mem_map_of_mem hC) (hEq ▸ List.mem_map_of_mem hBr)
        rw [map_updateAbs_eq_self _ hneL]
        obtain ⟨vh₀, v'₀, b', hl₀, hu₀, hh₀, hrec⟩ :=
          ihr rfl hshape.2 (by omega) hBr hnd_B hget hlook hupd
        refine ⟨Hole.ValHole.prepend .snd vh₀, .pair v_l v'₀, .pair a b',
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
          by rw [Val.update_prepend]; simp [hu₀], .snd hh₀, fun ρ₂ => ?_⟩
        obtain ⟨ρ₂_mid, hta_l, _, _, hm_l⟩ :=
          ToAbsEnv.reexec_closed hl (fun _ => HLLC.Expr.substMany_val a _) ρ₂
        obtain ⟨ρ₂_out, hta_r, hne_r, heq_r⟩ := hrec ρ₂_mid
        refine ⟨ρ₂_out, .pair hta_l hta_r (by rwa [map_updateAbs_absId]), fun D hD hDB => ?_, heq_r⟩
        rcases List.mem_append.mp hD with hDl | hDr
        · have hnotR : ∀ C ∈ As_r, C.absId ≠ D.absId := fun C hC hEq =>
            hdisj D.absId (List.mem_map_of_mem hDl) (hEq ▸ List.mem_map_of_mem hC)
          have hnotR' : ∀ C ∈ As_r.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx w' } else C),
              C.absId ≠ D.absId := by
            intro C hC hEq
            have hm : D.absId ∈ As_r.map RegionAbs.absId := by
              rw [← map_updateAbs_absId As_r B.absId (B.vals.set idx w')]
              exact List.mem_map.mpr ⟨C, hC, hEq⟩
            obtain ⟨C₀, hC₀, hEq₀⟩ := List.mem_map.mp hm
            exact hnotR C₀ hC₀ hEq₀
          exact (hta_r.lookup?_sym_back_ne.2 D.absId hnotR').trans
            ((hm_l D hDl).trans (hr.lookup?_sym_back_ne.2 D.absId hnotR).symm)
        · exact hne_r D hDr hDB
    | _ => cases hshape
  | @mutLoan _ absId regions ℓ' τ' _ _ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hlook
      injection hEq with hℓ hτ; subst hℓ hτ
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      have hp_vr := Val.isPlainVal_of_hasPlainTy hplain_vr
      refine ⟨.here, v_r, hv_v, rfl, rfl, .here hv_u, fun ρ₂ => ?_⟩
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.map_nil, List.set_cons_zero]
      refine ⟨_, .plain absId regions hp_vr, fun _ hD hne => False.elim (hne (List.mem_singleton.mp hD ▸ rfl)),
        fun f' g ρ_r hno_r hf' hg hg_r => ?_⟩
      rw [HLLCEnv.lookup?_set_self] at hf' hg
      injection hf' with ef; injection hg with eg; subst ef eg
      refine ClosureEquiv.of_pureEvalVal_app_iff fun arg out => ?_
      have hB'_lmt : ({ absId := absId, regions := regions, vals := [v_r] } : RegionAbs).loansMutTyped = [] := by
        simp [RegionAbs.loansMutTyped, (plain_activeLoans_borrows_nil hp_vr).1]
      rw [pureEvalVal_app_lam_val, pureEvalVal_app_lam_val,
          pureEvalVal_mkReorgEndMutClosureBody_subst hno_r hg_r]
      simp [hB'_lmt, UnpacksTuple, HLLC.Expr.subst, pureEvalVal_app_lam_val]
    | succ _ => simp at hget
  | @mutBorrow _ ℓ_mb v_in As_in absId regions τ_mb _ _ hnoBorBot hinner hnotMem hsize hty =>
    subst he
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · cases hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ₀ <;> simp [Val.lookup] at hlook
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ_mb) hlook; cases hEq
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨B_in, hB_in, idx_B, hgetB, hsetB⟩ := flatMap_vals_getElem?_set_of_nodup hinner.nodup_absId hget w'
      obtain ⟨vh_in, v'_in, hl_in, hu_in, hto'_in⟩ :=
        ToAbs.update_loanMut hinner hB_in hgetB hlook hupd hplain_vr
      obtain ⟨hv'_in, hh_in, hshape'_in⟩ := ValHoleHLLCUpdate.exists_of_shape (w := v_in) hshape hshape_vr hu_in
      have hplain_val := Val.isPlainVal_of_hasPlainTy hplain_vr
      have hnoBB' := Val.hasNoBorrowsOrBot_of_update hnoBorBot
        (Val.hasNoBorrowsOrBot_of_isPlainVal_local hplain_val) hu_in
      have hty' : v'_in.ty = τ_mb :=
        (Val.update_ty_eq hl_in hu_in (Val.ty_eq_of_hasPlainTy hplain_vr)).trans hty
      have hsize' : v'_in.sizeof = τ_mb.sizeof := by rw [← Val.sizeof_ty, hty']
      let As'_in := As_in.map (fun C => if C.absId == B_in.absId then { C with vals := B_in.vals.set idx_B w' } else C)
      have hnotMem' : absId ∉ As'_in.map RegionAbs.absId := by dsimp [As'_in]; rwa [map_updateAbs_absId]
      refine ⟨Hole.ValHole.prepend .borrowMut vh_in, .borrowMut ℓ_mb v'_in, hv'_in,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl_in,
        by rw [Val.update_prepend]; simp [hu_in], .borrowMut hh_in, fun ρ₂ => ?_⟩
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.map_nil, List.set_cons_succ, hsetB]
      let B₀ : RegionAbs := { absId := absId, regions := regions, vals := .borrowMut ℓ_mb (.ignored τ_mb) :: As_in.flatMap RegionAbs.vals }
      let B'₀ : RegionAbs := { absId := absId, regions := regions, vals := .borrowMut ℓ_mb (.ignored τ_mb) :: As'_in.flatMap RegionAbs.vals }
      have hB₀_def : (As_in.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped = B₀.loansMutTyped := rfl
      have hB'₀_def : (As'_in.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped = B'₀.loansMutTyped := rfl
      refine ⟨_, .mutBorrow absId regions hnoBB' hto'_in hnotMem' hsize' hty',
        fun _ hD hne => False.elim (hne (List.mem_singleton.mp hD ▸ rfl)),
        fun f' g ρ_r hno_r hf' hg hg_r => ClosureEquiv.of_pureEvalVal_app_iff fun arg out => ?_⟩
      rw [pureEvalVal_applyToAbsMutBorrowEnv_app hshape'_in hf', hB'₀_def,
          pureEvalVal_app_lam_val,
          pureEvalVal_mkReorgEndMutClosureBody_subst hno_r hg_r]
      refine exists_congr fun vs => and_congr_right fun ⟨hlen_vs, _⟩ => ?_
      rw [pureEvalVal_applyToAbsMutBorrowEnv_app (v_a := v_in) hshape hg, hB₀_def]
      dsimp only [B₀]
      simp only [unpacksTuple_mkTupleVal_map, exists_eq_left]
      have hB_lmt : B₀.loansMutTyped = v_in.activeLoansMutTyped := hinner.activeLoansMutTyped_eq
      have hB'_lmt : B'₀.loansMutTyped = v'_in.activeLoansMutTyped := hto'_in.activeLoansMutTyped_eq
      have hvr_lmt := (plain_activeLoans_borrows_nil hplain_val).1
      have hvr_loans : v_r.activeLoansMut = [] :=
        List.length_eq_zero_iff.mp ((activeLoansMutTyped_length v_r).symm.trans (by simp [hvr_lmt]))
      have hperm : ((ℓ, eraseTySharp τ) :: B'₀.loansMutTyped).Perm B₀.loansMutTyped := by
        rw [hB_lmt, hB'_lmt]; exact activeLoansMutTyped_perm_of_update_loanMut hl_in hu_in hvr_lmt
      have hzs := lookupLoanVal_zip_endMut hv_v hperm (nodup_of_nodup_map _ hnd_B) hlen_vs
      have hnd_fst := List.nodup_cons.mp ((hperm.map Prod.fst).nodup_iff.mpr hnd_B)
      exact Iff.of_eq (congrArg (out = ·) (evalReconstruct_update_loanMut hl_in hu_in hh_in hvr_loans hshape_vr hzs.1
        fun q hq => hzs.2 q fun he => hnd_fst.1 (by rw [← hB'_lmt] at hq; exact he ▸ List.mem_map_of_mem hq)))

theorem endMutBorrow_step_m_eq {m : Nat} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF)
    (hrel : StateRelMEnv m S_l S_r)
    (hstep : IsZeroOrOneEndMutBorrowEnv S_r S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv m S'_l S'_r := by
  induction hrel generalizing S'_r with
  | refl _ =>
    exact ⟨S'_r, hstep, .refl S'_r⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    let S_l : EnvState := { Ω := Ω, ρ := ρ₀ }
    let S_r : EnvState := { Ω := Ω, ρ := ρ₁ }
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, .inl rfl, .envEquiv hsym habs hlive htmp⟩
    · dsimp only [EnvState.lookup, S_r] at hloan hbor hupd₁ happly_r huniq_loan hty_r
      have hS_r : S_r.WF := (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
      have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
        (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r)
      obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_r h_loan τ hbor
      have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_r ρ'_l) :=
        .inr ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_l,
          hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_l,
          hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
      have hS'_l : (S_l.stepTo Ω'_r ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
      refine ⟨_, hs_l, StateRelMEnv.of_wf_sym_abs rfl hS'_l hS'_r (fun σ hnot => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_)⟩
      · have hnot₀ : ¬ Ω.FreshSym σ := by
          intro hf₀; apply hnot
          have hlook_vr : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor]
          exact State.FreshSym.of_update (State.FreshSym.of_update hf₀ hupd₁ rfl) hupd₂
            (hf₀.containsSym_false_of_lookup hlook_vr)
        obtain ⟨hv, h₀, h₁⟩ := hsym σ hnot₀
        dsimp [EnvState.stepTo]; rw [happly_l.lookup?_symVar, h₀, happly_r.lookup?_symVar, h₁]
      · by_cases hr : ∃ idx, h_loan.root = .abs B.absId idx
        · obtain ⟨idx, hr⟩ := hr
          obtain ⟨B₁, hB₁, hId₁⟩ := EnvState.abs_of_update hupd₂ hB
          obtain ⟨A₀, hA₀, hId₀⟩ := EnvState.abs_of_update hupd₁ hB₁
          have hfind₀ : (Ω.findAbs? B.absId).isSome = Bool.true :=
            List.find?_isSome.mpr ⟨A₀, hA₀, by simp [hId₀.symm.trans hId₁.symm]⟩
          have hfind' : (Ω'_r.findAbs? B.absId).isSome = Bool.true :=
            List.find?_isSome.mpr ⟨B, hB, by simp⟩
          have hin : h_loan.insideAbs = Bool.true := by
            suffices ∀ h : Hole, h.root = .abs B.absId idx → h.insideAbs = Bool.true from this h_loan hr
            intro h hh; induction h with | id _ => cases hh | abs _ _ => rfl | step _ _ ih => exact ih hh
          have hplain : v_r.isPlainVal = Bool.true := (Val.hasPlainTy_iff.mp (hplain_abs hin)).1
          cases happly_l with
          | envRoot hnot _ => exact False.elim (hnot _ _ hr)
          | absNone hr' hn =>
            rw [hr] at hr'; cases hr'
            rcases hn with h | h <;> simp [h] at hfind₀ hfind'
          | absSome hr_l hA_l hA'_l hev_l _ =>
            rw [hr] at hr_l; cases hr_l
            cases happly_r with
            | envRoot hnot _ => exact False.elim (hnot _ _ hr)
            | absNone hr' hn =>
              rw [hr] at hr'; cases hr'
              rcases hn with h | h <;> simp [h] at hfind₀ hfind'
            | absSome hr_r hA_r hA'_r hev_r _ =>
              rw [hr] at hr_r; cases hr_r
              rw [hA_l] at hA_r; cases hA_r; rw [hA'_l] at hA'_r; cases hA'_r
              obtain ⟨hv_v, rfl, hevp_l⟩ := hS_l.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hbor hev_l
              have hlook_vr : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor]
              have hev_vr := (EvalVal.of_evalValWithPrev_isPlainVal hplain hevp_l).of_isPlainVal
                (Ω₂ := Ω) hplain fun σ hc => by
                  obtain ⟨hv, h₀, h₁⟩ := hsym σ (fun hf => by
                    rw [hf.containsSym_false_of_lookup hlook_vr] at hc; cases hc)
                  exact h₁.trans h₀.symm
              cases EvalHoleOrVal.of_evalVal_some hev_vr hev_r
              obtain ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA_l
              obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hceq⟩ := habs _ hA_mem
              rw [hA_id] at h₀ h₁
              dsimp [EnvState.stepTo] at hf₀ hf₁
              simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq] at hf₀ hf₁
              subst hf₀ hf₁
              refine ClosureEquiv.of_lam_subst_iff fun arg v => ?_
              rw [pureEvalVal_mkReorgEndMutClosureBody_subst hS_l.no_tmp h₀,
                  pureEvalVal_mkReorgEndMutClosureBody_subst hS_r.no_tmp h₁]
              exact exists_congr fun _ => and_congr_right fun _ => by
                simpa [evalPureHLLC_some_iff] using hceq _ (some v)
        · obtain ⟨B₁, hB₁, hId₁⟩ := EnvState.abs_of_update hupd₂ hB
          obtain ⟨A₀, hA₀, hId₀⟩ := EnvState.abs_of_update hupd₁ hB₁
          obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hceq⟩ := habs A₀ hA₀
          dsimp [EnvState.stepTo] at hf₀ hf₁
          rw [happly_l.lookup?_backVar_of_ne (fun idx hc => hr ⟨idx, hc⟩), hId₁.trans hId₀, h₀] at hf₀
          rw [happly_r.lookup?_backVar_of_ne (fun idx hc => hr ⟨idx, hc⟩), hId₁.trans hId₀, h₁] at hf₁
          cases hf₀; cases hf₁; exact hceq
  | trans h₁ h₂ ih₁ ih₂ =>
    have hS₁ := h₁.preserves_wf hS_l
    obtain ⟨S'_mid, hs_mid, hr₂⟩ := ih₂ hS₁ hstep
    obtain ⟨S'_l, hs_l, hr₁⟩ := ih₁ hS_l hs_mid
    exact ⟨S'_l, hs_l, .trans hr₁ hr₂⟩
  | @toSymbolic S_l Ω_r h_sym v_sym σ τ_sym hv_sym hlook hplain hfresh hupd heval hsize hty huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelMEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq⟩
    · exact ReorgEnv.endMutBorrow_comm_toSymbolic_m hS_l
        hlook hplain hfresh hupd heval hsize hty huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r
  | @anonValue S_l u v_anon hv?_anon hfreshAnon hclear heval =>
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelMEnv.anonValue hfreshAnon hclear heval⟩
    · exact endMutBorrow_comm_anonValue hS_l
        hfreshAnon hclear heval hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r
  | @moveValue S_l Ω₁ h_mv v_mv u τ_mv hv?_mv ρ'_mv hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty_mv =>
    have hS_r := (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty_mv).preserves_wf hS_l
    exact endMutBorrow_comm_moveValue hS_l hS_r
      ⟨hnotInBor, hnotInAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, eqUpToRegions_stateValTy_iff.mp hty_mv, rfl⟩
      (fun σ => ((href.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _)).symm)
      (fun b => ((href.lookup?_backVar b).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u b).symm _)).symm)
      hstep
  | freshSharedBorrow hlook hfreshAnon heval hty_sb =>
    exact endMutBorrow_comm_freshSharedBorrow hS_l hlook hfreshAnon heval hty_sb hstep
  | clearAbs hA hempty huniq =>
    exact endMutBorrow_comm_clearAbs hS_l hA hempty huniq hstep
  | substLoan hfresh hvalid =>
    exact endMutBorrow_comm_substLoan hS_l hfresh hvalid hstep
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelMEnv.absClearValue hA hplain hvals huniq⟩
    · exact endMutBorrow_comm_absClearValue hS_l hA hplain hvals huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelMEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · exact endMutBorrow_comm_absDeconstructPair hS_l hA hvals hplain₀ hplain₁ huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r
  | @absDeconstructSum S_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelMEnv.absDeconstructSum hA hw hvals hplain huniq⟩
    · exact endMutBorrow_comm_absDeconstructSum hS_l hA hw hvals hplain huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r
  | @absPerm S_l A vals' hA hperm huniq =>
    exact endMutBorrow_comm_absPerm hS_l hA hperm huniq hstep
  | @toAbs S_l u v_u As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    let Ω_l := S_l.Ω
    let S_r := S_l.stepTo ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ_out
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelMEnv.toAbs hlook hsrc htoAbs hnodup hfresh⟩
    · dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hbor hupd₁ happly_r huniq_loan hty_r
      have hS_r : S_r.WF := (StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hS_l
      have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
        (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r)
      have hty_l : EqUpToRegions (stateValTy Ω_l v_r) τ :=
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty_r)
      have he_src : ∀ ρ : HLLCEnv, e_src.substMany ρ = e_src := by cases hsrc <;> intro _ <;> simp
      by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · let Ω_e := Ω_l.erase (.unnamed u)
        have hloan_e : Ω_e.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hloanNotAbs, hloan]
        have hbor_e : Ω_e.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs, hbor]
        obtain ⟨hupd₁_e, habs_u1⟩ :=
          State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs hupd₁
        obtain ⟨hupd₂_e, habs_u2⟩ :=
          State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_e.abs }) rfl hloanNotAbs hupd₂
        have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
          intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
          rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hloan_e
          cases hloan_e
        have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
          intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
          rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
          cases hbor_e
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rwa [State.lookup_erase_ne_root Ω_l hne_loan] at hloan_e
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
        rw [State.update_erase_ne_root Ω_l (.bot (.refMut 0 v_r.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁_e
        obtain ⟨Ω₁_l, hupd₁_l, h1_eq⟩ := hupd₁_e; rw [← h1_eq] at hupd₂_e
        rw [State.update_erase_ne_root Ω₁_l v_r hne_loan, Option.map_eq_some_iff] at hupd₂_e
        obtain ⟨Ω'_l, hupd₂_l, h'_eq⟩ := hupd₂_e
        have hlook_u' : Ω'_l (.unnamed u) = some v_u := by
          rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor]; exact hlook
        obtain ⟨_, hu1_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l
        obtain ⟨_, hu2_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_l) rfl hloanNotAbs hupd₂_l
        have habs'_l : Ω'_l.abs = Ω_l.abs := hu2_abs.trans hu1_abs
        have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
          hfresh A hA ⟨B, habs'_l ▸ hB, hid⟩
        have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
          apply State.ext
          · intro id; exact (congrArg (fun s : State => s id) h'_eq).symm
          · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u2.trans habs_u1
        have huniq_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
        obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
        have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
          Or.inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_r, ρ'_l,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
            hsize_r, hplain_abs, huniq_l, hty_l, rfl⟩
        have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
        have hu_eq : ρ'_l.lookup? (anonVar u) = S_l.ρ.lookup? (anonVar u) :=
          happly_l.lookup?_anonVar_of_ne_root hne_loan
        have hsrc' : ToAbsSourceExpr Ω'_l ρ'_l u v_u e_src := by
          cases hsrc with
          | bound hb => exact .bound (hu_eq.trans hb)
          | unbound hbot hu => exact .unbound hbot (hu_eq.trans hu)
        obtain ⟨ρ'_mid, htoAbs', hs_ta, hb_ta, hm_ta⟩ := htoAbs.reexec_closed he_src (ρ'_l.erase (anonVar u))
        have hstep_ta : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r ρ'_mid) := by
          have h := StateRelMEnv.toAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hlook_u' hsrc' htoAbs' hnodup hfreshAbs'
          dsimp only [EnvState.stepTo] at h; rwa [← hΩ'_r_eq] at h
        refine ⟨_, hs_l, hstep_ta.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
          (hstep_ta.preserves_wf hS'_l) hS'_r (fun σ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
        · dsimp [EnvState.stepTo]
          rw [(hs_ta σ).1, happly_r.lookup?_symVar, (hs_ta σ).2]
          simp [(anonVar_ne_symVar u σ).symm, happly_l.lookup?_symVar]
        · have hne_root : ∀ idx, h_loan.root ≠ .abs B.absId idx := fun idx hr => by
            have h := Hole.insideAbs_eq_true_of_root_abs hr; rw [hloanNotAbs] at h; cases h
          dsimp [EnvState.stepTo] at hf₀ hf₁
          rw [happly_r.lookup?_backVar_of_ne hne_root] at hf₁
          by_cases hex : ∃ C ∈ As, C.absId = B.absId
          · obtain ⟨C, hC, hEq⟩ := hex; have h := hm_ta C hC; rw [hEq] at h
            rw [h, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
          · have hnotB : ∀ C ∈ As, C.absId ≠ B.absId := fun C hC hEq => hex ⟨C, hC, hEq⟩
            rw [(hb_ta B.absId hnotB).1] at hf₀; rw [(hb_ta B.absId hnotB).2] at hf₁
            simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm, ↓reduceIte,
                       happly_l.lookup?_backVar_of_ne hne_root] at hf₀ hf₁
            rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
      · by_cases hne : ∀ B ∈ As, h_loan.absId? ≠ some B.absId
        · let Ω_e := Ω_l.erase (.unnamed u)
          have hloan_e : Ω_e.lookup h_loan = some (.loanMut ℓ τ) := by
            rw [← State.lookup_pushAbsList_of_ne_absId hne, hloan]
          have hbor_e : Ω_e.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs, hbor]
          obtain ⟨hupd₁_e, habs_u1⟩ :=
            State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs hupd₁
          have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          obtain ⟨vh_loan, heq_loan⟩ := Hole.exists_root_append h_loan
          cases hr_loan : h_loan.root with
          | id i => rw [heq_loan, hr_loan, Hole.insideAbs_append] at h_in; cases h_in
          | abs a idx =>
            have hne_loan : h_loan.root ≠ .id (.unnamed u) := by rw [hr_loan]; intro hc; cases hc
            have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
              intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
              rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
              cases hbor_e
            have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_erase_ne_root Ω_l hne_loan] at hloan_e
            have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
              rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
            rw [State.update_erase_ne_root Ω_l (.bot (.refMut 0 v_r.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁_e
            obtain ⟨Ω₁_l, hupd₁_l, h1_eq⟩ := hupd₁_e
            have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
              (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
            have hΩ₁_r_eq : Ω₁_r = (Ω₁_l.erase (.unnamed u)).pushAbsList As := by
              apply State.ext
              · intro id; exact (congrArg (fun s : State => s id) h1_eq).symm
              · simp only [State.pushAbsList, State.erase_abs, hu1_abs]; exact habs_u1
            rw [hΩ₁_r_eq, State.update_pushAbsList_of_ne_absId hne, Option.map_eq_some_iff] at hupd₂
            obtain ⟨Ω'_e, hupd₂_e, h'_eq⟩ := hupd₂
            rw [State.update_erase_ne_root Ω₁_l v_r hne_loan, Option.map_eq_some_iff] at hupd₂_e
            obtain ⟨Ω'_l, hupd₂_l, he_eq⟩ := hupd₂_e
            have hlook_u' : Ω'_l (.unnamed u) = some v_u := by
              rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor]; exact hlook
            have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := by
              intro A hA ⟨B, hB, hid⟩
              have hmem : A.absId ∈ Ω'_l.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, hid⟩
              rw [State.abs_map_absId_update hupd₂_l, State.abs_map_absId_update hupd₁_l] at hmem
              obtain ⟨B', hB', hid'⟩ := List.mem_map.mp hmem
              exact hfresh A hA ⟨B', hB', hid'⟩
            have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
              rw [he_eq, h'_eq]
            have huniq_l : h_loan.UniqueAbsIn Ω_l := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan
            obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
            have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
              Or.inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_r, ρ'_l,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
                hsize_r, hplain_abs, huniq_l, hty_l, rfl⟩
            have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
            have hu_eq : ρ'_l.lookup? (anonVar u) = S_l.ρ.lookup? (anonVar u) :=
              happly_l.lookup?_anonVar_of_ne_root hne_loan
            have hsrc' : ToAbsSourceExpr Ω'_l ρ'_l u v_u e_src := by
              cases hsrc with
              | bound hb => exact .bound (hu_eq.trans hb)
              | unbound hbot hu => exact .unbound hbot (hu_eq.trans hu)
            obtain ⟨ρ'_mid, htoAbs', hs_ta, hb_ta, hm_ta⟩ := htoAbs.reexec_closed he_src (ρ'_l.erase (anonVar u))
            have hstep_ta : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r ρ'_mid) := by
              have h := StateRelMEnv.toAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hlook_u' hsrc' htoAbs' hnodup hfreshAbs'
              dsimp only [EnvState.stepTo] at h; rwa [← hΩ'_r_eq] at h
            refine ⟨_, hs_l, hstep_ta.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
              (hstep_ta.preserves_wf hS'_l) hS'_r (fun σ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
            · dsimp [EnvState.stepTo]
              rw [(hs_ta σ).1, happly_r.lookup?_symVar, (hs_ta σ).2]
              simp [(anonVar_ne_symVar u σ).symm, happly_l.lookup?_symVar]
            · have ha_not_As : ∀ C ∈ As, C.absId ≠ a := fun C hC hEq =>
                hne C hC ((Hole.absId?_eq_some_iff.mpr ⟨idx, hr_loan⟩).trans (congrArg some hEq.symm))
              dsimp [EnvState.stepTo] at hf₀ hf₁
              by_cases hex : ∃ C ∈ As, C.absId = B.absId
              · obtain ⟨C, hC, hEq⟩ := hex
                have hne_root : ∀ idx', h_loan.root ≠ .abs B.absId idx' := fun idx' hr' => by
                  rw [hr_loan] at hr'; injection hr' with e _; exact ha_not_As C hC (hEq.trans e.symm)
                rw [happly_r.lookup?_backVar_of_ne hne_root] at hf₁
                have h := hm_ta C hC; rw [hEq] at h
                rw [h, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
              · have hnotB : ∀ C ∈ As, C.absId ≠ B.absId := fun C hC hEq => hex ⟨C, hC, hEq⟩
                rw [(hb_ta B.absId hnotB).1] at hf₀
                simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm, ↓reduceIte] at hf₀
                by_cases hb_eq : B.absId = a
                · rw [hb_eq] at hf₀ hf₁
                  have hfind_pre : S_r.Ω.findAbs? a = Ω_l.findAbs? a :=
                    findAbs?_pushAbsList_ne (Ω_l.erase (.unnamed u)) As ha_not_As
                  have hfind_post : Ω'_r.findAbs? a = Ω'_l.findAbs? a := by
                    rw [hΩ'_r_eq]; exact findAbs?_pushAbsList_ne (Ω'_l.erase (.unnamed u)) As ha_not_As
                  have hback_eq := ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq
                    hS_l hS_r hbor_l hnotInAbs happly_l happly_r hr_loan hr_loan rfl
                    (Val.hasPlainTy_iff.mp (hplain_abs h_in)).1
                    (fun σ _ => by
                      have h2 := (hs_ta σ).2
                      simp only [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u σ).symm, ↓reduceIte] at h2
                      exact h2.symm)
                    (by
                      have h2 := (hb_ta a ha_not_As).2
                      simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u a).symm, ↓reduceIte] at h2
                      exact h2.symm)
                    (by rw [hfind_pre]) (by rw [hfind_post])
                    (fun _ _ h₁ h₂ => by rw [hfind_pre, h₁] at h₂; cases h₂; rfl)
                    (fun _ _ h₁ h₂ => by rw [hfind_post, h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
                  rw [hback_eq, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
                · have hne_root : ∀ idx', h_loan.root ≠ .abs B.absId idx' := fun idx' hr' => by
                    rw [hr_loan] at hr'; injection hr' with e _; exact hb_eq e.symm
                  rw [happly_l.lookup?_backVar_of_ne hne_root] at hf₀
                  rw [happly_r.lookup?_backVar_of_ne hne_root, (hb_ta B.absId hnotB).2] at hf₁
                  simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm, ↓reduceIte] at hf₁
                  rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
        · obtain ⟨B, hB_neg⟩ := Classical.not_forall.mp hne
          obtain ⟨hB, hne_B⟩ := Classical.not_imp.mp hB_neg
          have heq_B : h_loan.absId? = some B.absId := Classical.not_not.mp hne_B
          let Ω_e := Ω_l.erase (.unnamed u)
          have hbor_e : Ω_e.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs, hbor]
          obtain ⟨hupd₁_e, habs_u1⟩ :=
            State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs hupd₁
          have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
            intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
            rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
            cases hbor_e
          have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
          rw [State.update_erase_ne_root Ω_l (.bot (.refMut 0 v_r.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁_e
          obtain ⟨Ω₁_l, hupd₁_l, h1_eq⟩ := hupd₁_e
          have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
            (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
          have hΩ₁_r_eq : Ω₁_r = (Ω₁_l.erase (.unnamed u)).pushAbsList As := by
            apply State.ext
            · intro id; exact (congrArg (fun s : State => s id) h1_eq).symm
            · simp only [State.pushAbsList, State.erase_abs, hu1_abs]; exact habs_u1
          have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          have hplain_vr : v_r.hasPlainTy τ = Bool.true := hplain_abs h_in
          rcases State.decompose_lookup hloan with
            ⟨id, v₀, vh, rfl, _, _⟩ | ⟨absId', idx, B_found, w, vh, rfl, hfind_B, hget_w, hw_look⟩
          · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_B; cases heq_B
          · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_B
            simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq_B
            subst heq_B
            have hfresh_e : ∀ A ∈ As, Ω_e.FreshAbsId A.absId := hfresh
            rw [findAbs?_pushAbsList_of_mem hfresh_e hnodup hB] at hfind_B
            injection hfind_B with hB_eq; subst hB_eq
            obtain ⟨w', hw'_upd, _⟩ := Val.update_lookup_self w vh hw_look v_r
            have hfresh_1e : ∀ A ∈ As, (Ω₁_l.erase (.unnamed u)).FreshAbsId A.absId := by
              intro A hA ⟨C, hC, hid⟩
              simp only [State.erase_abs, hu1_abs] at hC
              exact hfresh A hA ⟨C, hC, hid⟩
            have hfind₁_r : ((Ω₁_l.erase (.unnamed u)).pushAbsList As).findAbs? B.absId = some B :=
              findAbs?_pushAbsList_of_mem hfresh_1e hnodup hB
            have hlook₁_r : ((Ω₁_l.erase (.unnamed u)).pushAbsList As).lookup (.abs B.absId idx) = some w := by
              simp [State.lookup, hfind₁_r, hget_w]
            have hlt_w : idx < B.vals.length := (List.getElem?_eq_some_iff.mp hget_w).1
            rw [hΩ₁_r_eq, State.update_append hlook₁_r vh hw'_upd] at hupd₂
            simp only [State.update, hfind₁_r, hlt_w, ↓reduceIte,
              updateAbsVals_pushAbsList_of_fresh As _ (hfresh_1e B hB), Option.some.injEq] at hupd₂
            subst hupd₂
            have hb_u : v_u.isBot = Bool.false := by
              cases v_u <;> try rfl
              cases htoAbs.toToAbs with
              | empty _ => nomatch hB
              | plain _ _ hp => simp [Val.isPlainVal] at hp
            obtain ⟨hv_u, hlu_ρ, hevp_u⟩ := hS_l.val_coherent (.unnamed u) v_u hlook hb_u
            let B' : RegionAbs := { B with vals := B.vals.set idx w' }
            let As' := As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx w' } else C)
            have hnodup' : (As'.map RegionAbs.absId).Nodup := by
              rw [map_updateAbs_absId]; exact hnodup
            have hfresh_1e' : ∀ A ∈ As', (Ω₁_l.erase (.unnamed u)).FreshAbsId A.absId := by
              intro A hA ⟨C, hC, hid⟩
              have hmem : A.absId ∈ As.map RegionAbs.absId := by
                rw [← map_updateAbs_absId As B.absId (B.vals.set idx w')]
                exact List.mem_map.mpr ⟨A, hA, rfl⟩
              obtain ⟨A₀, hA₀, hidA⟩ := List.mem_map.mp hmem
              exact hfresh_1e A₀ hA₀ ⟨C, hC, hid.trans hidA.symm⟩
            have hfind_r : S_r.Ω.findAbs? B.absId = some B :=
              findAbs?_pushAbsList_of_mem hfresh_e hnodup hB
            have hfind'_r : ((Ω₁_l.erase (.unnamed u)).pushAbsList As').findAbs? B.absId = some B' :=
              findAbs?_pushAbsList_of_mem (B := B') hfresh_1e' hnodup' (List.mem_map.mpr ⟨B, hB, by simp; rfl⟩)
            have hplain_val := Val.isPlainVal_of_hasPlainTy hplain_vr
            obtain ⟨hv_v, hev_r, hback'_r⟩ := ApplyReorgEndMutEnv.evalVal_of_absSome hS_r hbor hnotInAbs
              happly_r (Hole.root_append _ _) hfind_r hfind'_r hplain_val
            obtain ⟨vh_u, v'_u, hv'_u, hl_u, hu_u, hh_u, hrec⟩ :=
              ToAbsEnv.update_loanMut htoAbs (hsrc.det (.bound hlu_ρ))
                (ValHLLCShape.of_evalValWithPrev hevp_u) (hS_l.loanShrClean.1 (.unnamed u) v_u hlook)
                hB (nodup_loansMutTyped_fst_of_wf hS_r.wf_Ω (State.mem_abs_of_findAbs? hfind_r).1)
                hget_w hw_look hw'_upd hplain_vr (ValHLLCShape.of_evalVal hev_r)
            let h_loan_l := (Hole.id (.unnamed u)).append vh_u
            have hlook_0u : Ω_l.lookup (.id (.unnamed u)) = some v_u := hlook
            have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
              rw [State.lookup_append hlook_0u vh_u, hl_u]
            have hlook_1u : Ω₁_l.lookup (.id (.unnamed u)) = some v_u := by
              change Ω₁_l (.unnamed u) = some v_u
              rw [State.update_apply_ne_root hupd₁_l hne_bor]; exact hlook
            let Ω'_l := Ω₁_l.set (.unnamed u) v'_u
            have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := by
              rw [State.update_append hlook_1u vh_u hu_u]; rfl
            have hfresh' : ∀ A ∈ As', Ω'_l.FreshAbsId A.absId := fun A hA ⟨C, hC, hid⟩ => by
              simp only [Ω'_l, State.set] at hC
              exact hfresh_1e' A hA ⟨C, hC, hid⟩
            obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan_l τ hbor_l
            have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
              Or.inr ⟨Ω₁_l, Ω'_l, h_loan_l, h_borrow, ℓ, τ, v_r, ρ'_l,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
                hsize_r, (fun _ => hplain_vr), hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan_l, hty_l, rfl⟩
            have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
            have hρ'_l_eq : ρ'_l = S_l.ρ.set (anonVar u) hv'_u := by
              cases happly_l with
              | absSome hr _ _ _ _ | absNone hr _ => simp [h_loan_l, Hole.root_append, Hole.root] at hr
              | envRoot _ hev_l =>
                obtain ⟨hv_l, rfl, hevp_l⟩ := hS_l.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hbor_l hev_l
                have hev_l_val := EvalVal.of_evalValWithPrev_isPlainVal hplain_val hevp_l
                cases EvalVal.det (hev_l_val.of_isPlainVal hplain_val fun σ _ => by
                  dsimp [S_r]; rw [htoAbs.lookup?_sym_back_ne.1 σ]
                  simp [(anonVar_ne_symVar u σ).symm]) hev_r
                simp [applyHoleUpdateEnv, h_loan_l,
                  holeUpdateVal?_of_valHoleHLLCUpdate hh_u (h₀ := .id (.unnamed u)) hlu_ρ,
                  holeUpdateVal?, identToHLLC]
            have hsrc' : ToAbsSourceExpr Ω'_l ρ'_l u v'_u (.val hv'_u) := .bound (by simp [hρ'_l_eq])
            obtain ⟨ρ'_mid, htoAbs'_env, hne_ta, heq_ta⟩ := hrec (ρ'_l.erase (anonVar u))
            have hstep_ta : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
                (S_l.stepTo ((Ω₁_l.erase (.unnamed u)).pushAbsList As') ρ'_mid) := by
              have hrel0 := StateRelMEnv.toAbs (S_l := S_l.stepTo Ω'_l ρ'_l)
                (State.set_self Ω₁_l (.unnamed u) v'_u) hsrc' htoAbs'_env hnodup' hfresh'
              dsimp only [EnvState.stepTo] at hrel0
              rwa [State.erase_set_self] at hrel0
            refine ⟨_, hs_l, hstep_ta.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
              (hstep_ta.preserves_wf hS'_l) hS'_r (fun σ _ => ?_) (fun D _ f₀ f₁ hf₀ hf₁ => ?_))⟩
            · dsimp [EnvState.stepTo]
              rw [(htoAbs'_env.lookup?_sym_back_ne.1 σ), happly_r.lookup?_symVar,
                  (htoAbs.lookup?_sym_back_ne.1 σ)]
              simp [(anonVar_ne_symVar u σ).symm, happly_l.lookup?_symVar]
            · by_cases hex : ∃ C ∈ As, C.absId = D.absId
              · obtain ⟨C, hC, hCD⟩ := hex
                dsimp [EnvState.stepTo] at hf₀ hf₁
                rw [← hCD] at hf₀ hf₁
                by_cases hCB : C.absId = B.absId
                · rw [hCB] at hf₀ hf₁
                  rw [hback'_r] at hf₁; injection hf₁ with ef₁; subst ef₁
                  obtain ⟨x_g, b_g, hg⟩ := hS_r.abs_bound B (State.mem_abs_of_findAbs? hfind_r).1
                  exact heq_ta f₀ (.lam x_g b_g) ρ_out hS_r.no_tmp hf₀ hg hg
                · have hne_r : ∀ i, (Hole.append (.abs B.absId idx) vh).root ≠ .abs C.absId i := by
                    intro i hc; simp only [Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
                    exact hCB hc.1.symm
                  rw [hne_ta C hC hCB] at hf₀
                  rw [happly_r.lookup?_backVar_of_ne hne_r, hf₀] at hf₁
                  injection hf₁ with e; subst e; exact .refl _
              · have hnot_As : ∀ C ∈ As, C.absId ≠ D.absId := fun C hC hEq => hex ⟨C, hC, hEq⟩
                have hnot_As' : ∀ C ∈ As', C.absId ≠ D.absId := by
                  intro C hC hEq
                  have hm : D.absId ∈ As'.map RegionAbs.absId := List.mem_map.mpr ⟨C, hC, hEq⟩
                  rw [map_updateAbs_absId] at hm
                  obtain ⟨C₀, hC₀, hEq₀⟩ := List.mem_map.mp hm
                  exact hnot_As C₀ hC₀ hEq₀
                have hne_l : ∀ i, h_loan_l.root ≠ .abs D.absId i := by
                  intro i hc; simp [h_loan_l, Hole.root_append, Hole.root] at hc
                have hne_r : ∀ i, (Hole.append (.abs B.absId idx) vh).root ≠ .abs D.absId i := by
                  intro i hc; simp only [Hole.root_append, Hole.root, HoleRoot.abs.injEq] at hc
                  exact hnot_As B hB hc.1
                dsimp [EnvState.stepTo] at hf₀ hf₁
                rw [htoAbs'_env.lookup?_sym_back_ne.2 D.absId hnot_As'] at hf₀
                rw [happly_r.lookup?_backVar_of_ne hne_r,
                    htoAbs.lookup?_sym_back_ne.2 D.absId hnot_As] at hf₁
                simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u D.absId).symm, ↓reduceIte,
                           happly_l.lookup?_backVar_of_ne hne_l] at hf₀ hf₁
                rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmergeEnv huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    cases hmergeEnv with
    | mk hmerge =>
    let Ω_l := S_l.Ω
    let S_r := S_l.stepTo (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
      (applyMergeAbsHLLC A₀ A₁ A S_l.ρ)
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelMEnv.mergeAbs hA₀ hA₁ hne (.mk hmerge) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
    · dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hbor hupd₁ happly_r huniq_loan hty_r
      have hS_r : S_r.WF := (StateRelEnv.mergeAbs hA₀ hA₁ hne (.mk hmerge) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l
      have hS'_r : (S_r.stepTo Ω'_r ρ'_r).WF := ReorgEnv.preserves_wf (m := .llbcPlus) hS_r
        (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r)
      have hty_l : EqUpToRegions (stateValTy Ω_l v_r) τ :=
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty_r)
      by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · have henv : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).env = Ω_l.env := rfl
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
        obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
        obtain ⟨hupd₂_l, habs₂⟩ :=
          State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
        let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
        obtain ⟨hupd₁_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hnotInAbs hupd₁_l
        obtain ⟨hupd₂_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := { Ω₁_r with abs := Ω_l.abs }) (Ω₂ := { Ω₁_r with abs := Ω_rem.abs }) rfl hloanNotAbs hupd₂_l
        have hnoDupMut' : ∀ ℓ' : Loan,
            A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
              (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ' ∧
                A.containsLoan ℓ' = Bool.false := by
          intro ℓ' h1 h2
          obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2
          have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor_l]
          have hlook_vr_rem : Ω_rem.lookup (.step h_borrow .borrowMut) = some v_r := by
            simp [State.lookup, hbor_rem]
          have hvr_no := hf0.containsLoan_false_of_lookup hlook_vr_rem
          have hf₁ := State.FreshLoan.of_update hf0 hupd₁_rem rfl
          have hf₂ := State.FreshLoan.of_update hf₁ hupd₂_rem hvr_no
          have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
              { Ω'_r with abs := Ω_rem.abs } := by
            apply State.ext
            · intro id; rfl
            · rfl
          exact ⟨hrem_eq.symm ▸ hf₂, hA_c⟩
        have hnoDupShr' : ∀ ℓ' : Loan,
            A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
              ¬ (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).containsLoanShr ℓ' := by
          intro ℓ' h1 h2
          have hno0 := hnoDupShr ℓ' h1 h2
          have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
              { Ω'_r with abs := Ω_rem.abs } := by
            apply State.ext
            · intro id; rfl
            · rfl
          rw [hrem_eq]
          have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
            rcases Hole.trichotomy_of_lookup_isAtomic hloan_l (Val.isAtomic_loanMut ℓ) hbor_l with
              ⟨vh, rfl⟩ | hdisj
            · exfalso
              rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
              · simp [Hole.append] at hloan_l; rw [hloan_l] at hbor_l; cases hbor_l
              · have hln := hloan_l
                rw [State.lookup_append hbor_l, Val.lookup_prepend] at hln
                cases δ <;> try (simp [Val.lookup] at hln)
                have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
                have hc := Val.canEndMutBor_of_lookup hvalid hv_look
                simp [Val.canEndMutBor] at hc
            · exact hdisj
          have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor_l]
          have hloan_l_rem : Ω_rem.lookup h_loan = some (.loanMut ℓ τ) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hloanNotAbs, hloan_l]
          have hloan_1rem : ({ Ω₁_r with abs := Ω_rem.abs } : State).lookup h_loan = some (.loanMut ℓ τ) := by
            rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_rem, hloan_l_rem]
          have huniq_bor_rem : h_borrow.UniqueAbsIn Ω_rem := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
          have huniq_loan_rem : h_loan.UniqueAbsIn { Ω₁_r with abs := Ω_rem.abs } := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
          have hv_ls : v_r.countLoanShr ℓ' = 0 := Val.countLoanShr_of_canEndMutBor hvalid ℓ'
          have hadd_ls := valHoleAdditive_countLoanShr ℓ'
          have hz0 : IsZeroOf (Val.countLoanShr ℓ') Ω_rem := isZeroOf_countLoanShr_iff.mpr hno0
          have hz₁ : IsZeroOf (Val.countLoanShr ℓ') { Ω₁_r with abs := Ω_rem.abs } :=
            (IsZeroOf.iff_of_update_eq hadd_ls hbor_rem hupd₁_rem huniq_bor_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz0
          have hz₂ : IsZeroOf (Val.countLoanShr ℓ') { Ω'_r with abs := Ω_rem.abs } :=
            (IsZeroOf.iff_of_update_eq hadd_ls hloan_1rem hupd₂_rem huniq_loan_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz₁
          exact isZeroOf_countLoanShr_iff.mp hz₂
        have hA₀' : ({ Ω'_r with abs := Ω_l.abs } : State).findAbs? A₀.absId = some A₀ := hA₀
        have hA₁' : ({ Ω'_r with abs := Ω_l.abs } : State).findAbs? A₁.absId = some A₁ := hA₁
        have hΩ'_eq : ((((({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)) = Ω'_r := by
          apply State.ext
          · intro _; rfl
          · simp only [State.pushAbs, State.removeAbs]; exact (habs₂.trans habs₁).symm
        obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l { Ω'_r with abs := Ω_l.abs } h_loan τ hbor_l
        have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l) :=
          Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω'_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v_r, ρ'_l,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l, hsize_r, hplain_abs,
            (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs), hty_l, rfl⟩
        have hS'_l : (S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
        have hstep_m : StateRelMEnv 1 (S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l)
            (S_l.stepTo Ω'_r (applyMergeAbsHLLC A₀ A₁ A ρ'_l)) := by
          have h := StateRelMEnv.mergeAbs (S_l := S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l)
            hA₀' hA₁' hne (.mk hmerge) (huniq₀ := huniq₀) (huniq₁ := huniq₁)
            (hfreshAbs := hfreshAbs) (hnoDupShr := hnoDupShr') (hnoDupMut := hnoDupMut')
          dsimp only [EnvState.stepTo] at h; rwa [hΩ'_eq] at h
        have hne_root : ∀ b idx, h_loan.root ≠ .abs b idx := fun _ _ hr => by
          have h := Hole.insideAbs_eq_true_of_root_abs hr; rw [hloanNotAbs] at h; cases h
        have hnotmp'_l : ρ'_l.NoTmpVars := hS'_l.toRhoWF.no_tmp
        have heq_m := applyMergeAbsHLLC_lookup?_eq A₀ A₁ A hnotmp'_l hS_l.toRhoWF.no_tmp
          (fun b => happly_l.lookup?_backVar_of_ne (hne_root b))
        exact ⟨_, hs_l, hstep_m.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
          (hstep_m.preserves_wf hS'_l) hS'_r
          (fun σ _ => by
            dsimp [EnvState.stepTo]
            rw [heq_m.1 σ, happly_l.lookup?_symVar, happly_r.lookup?_symVar,
                (applyMergeAbsHLLC_lookup?_eq A₀ A₁ A hS_l.toRhoWF.no_tmp hS_l.toRhoWF.no_tmp (fun _ => rfl)).1 σ])
          (fun B _ f₀ f₁ hf₀ hf₁ => by
            dsimp [EnvState.stepTo] at hf₀ hf₁
            rw [heq_m.2 B.absId] at hf₀
            rw [happly_r.lookup?_backVar_of_ne (hne_root B.absId)] at hf₁
            rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))⟩
      · by_cases hne_A : h_loan.absId? ≠ some A.absId
        · let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
          have hne_list : ∀ B ∈ [A], h_loan.absId? ≠ some B.absId := by
            intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact hne_A
          have hloan_rem : Ω_rem.lookup h_loan = some (.loanMut ℓ τ) := by
            rw [← State.lookup_pushAbsList_of_ne_absId (As := [A]) hne_list]
            exact hloan
          have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor]
          have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          obtain ⟨vh_loan, heq_loan⟩ := Hole.exists_root_append h_loan
          cases hr_loan : h_loan.root with
          | id i => rw [heq_loan, hr_loan, Hole.insideAbs_append] at h_in; cases h_in
          | abs a idx =>
            have hne_loan_A₁ : h_loan.root.absId? ≠ some A₁.absId :=
              Hole.root_absId?_ne_of_lookup_removeAbs hloan_rem
            have hloan_rem₀ : (Ω_l.removeAbs A₀.absId).lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_removeAbs_ne_root (Ω_l.removeAbs A₀.absId) hne_loan_A₁] at hloan_rem
            have hne_loan_A₀ : h_loan.root.absId? ≠ some A₀.absId :=
              Hole.root_absId?_ne_of_lookup_removeAbs hloan_rem₀
            have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_removeAbs_ne_root Ω_l hne_loan_A₀] at hloan_rem₀
            have hne_bor_A₁ : h_borrow.root.absId? ≠ some A₁.absId := by
              intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
            have hne_bor_A₀ : h_borrow.root.absId? ≠ some A₀.absId := by
              intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
            have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
              rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotInAbs, hbor]
            obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
            have hdisj : h_loan.Disjoint h_borrow :=
              Hole.Disjoint.of_insideAbs_neq h_in hnotInAbs
            have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rw [State.lookup_of_update_disjoint hdisj.symm hupd₁_l, hloan_l]
            obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
            have hne_bor_A : ∀ B ∈ [A], h_borrow.absId? ≠ some B.absId := by
              intro B hB; simp only [List.mem_singleton] at hB; subst hB
              rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
            have hupd₁_rem₀ := State.update_removeAbs_ne_root hne_bor_A₀ hupd₁_l
            have hupd₁_rem₁ := State.update_removeAbs_ne_root hne_bor_A₁ hupd₁_rem₀
            have hΩ₁_r : (Ω_rem.pushAbs A).update h_borrow (.bot (.refMut 0 v_r.ty)) = (Ω_rem.update h_borrow (.bot (.refMut 0 v_r.ty))).map (·.pushAbs A) :=
              State.update_pushAbsList_of_ne_absId (As := [A]) hne_bor_A
            rw [hupd₁_rem₁, Option.map_some] at hΩ₁_r
            rw [hupd₁] at hΩ₁_r; injection hΩ₁_r with hΩ₁_r_eq; subst hΩ₁_r_eq
            have hupd₂_rem₀ := State.update_removeAbs_ne_root hne_loan_A₀ hupd₂_l
            have hupd₂_rem₁ := State.update_removeAbs_ne_root hne_loan_A₁ hupd₂_rem₀
            have hΩ'_r : (((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update h_loan v_r =
                (((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).update h_loan v_r).map (·.pushAbs A) :=
              State.update_pushAbsList_of_ne_absId (As := [A]) hne_list
            rw [hupd₂_rem₁, Option.map_some] at hΩ'_r
            rw [hupd₂] at hΩ'_r; injection hΩ'_r with hΩ'_r_eq; subst hΩ'_r_eq
            have hA₀_1 : Ω₁_l.findAbs? A₀.absId = some A₀ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_bor_A₀ hupd₁_l]; exact hA₀
            have hA₁_1 : Ω₁_l.findAbs? A₁.absId = some A₁ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_bor_A₁ hupd₁_l]; exact hA₁
            have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_loan_A₀ hupd₂_l, hA₀_1]
            have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_loan_A₁ hupd₂_l, hA₁_1]
            have huniq₀' : Ω'_l.UniqueAbsAt A₀.absId := by
              dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq₀ ⊢
              rw [State.countP_absId_eq_of_update A₀.absId hupd₂_l, State.countP_absId_eq_of_update A₀.absId hupd₁_l]
              exact huniq₀
            have huniq₁' : Ω'_l.UniqueAbsAt A₁.absId := by
              dsimp only [EnvState.UniqueAbsAt, State.UniqueAbsAt] at huniq₁ ⊢
              rw [State.countP_absId_eq_of_update A₁.absId hupd₂_l, State.countP_absId_eq_of_update A₁.absId hupd₁_l]
              exact huniq₁
            have hfreshAbs' : ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by
              intro ⟨B, hB, hid⟩
              have hmem : A.absId ∈ ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.map RegionAbs.absId :=
                List.mem_map.mpr ⟨B, hB, hid⟩
              rw [State.abs_map_absId_update hupd₂_rem₁, State.abs_map_absId_update hupd₁_rem₁] at hmem
              obtain ⟨B', hB', hid'⟩ := List.mem_map.mp hmem
              exact hfreshAbs ⟨B', hB', hid'⟩
            have hplain_v : v_r.hasPlainTy τ = Bool.true := hplain_abs h_in
            have hnoDupMut' : ∀ ℓ' : Loan,
                A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
                  ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' ∧ A.containsLoan ℓ' = Bool.false := by
              intro ℓ' h1 h2
              obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2
              have hf₁ := State.FreshLoan.of_update hf0 hupd₁_rem₁ rfl
              have hvr_no : v_r.containsLoan ℓ' = Bool.false :=
                Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal' (Val.isPlainVal_of_hasPlainTy hplain_v)) ℓ'
              have hf₂ := State.FreshLoan.of_update hf₁ hupd₂_rem₁ hvr_no
              exact ⟨hf₂, hA_c⟩
            have hnoDupShr' : ∀ ℓ' : Loan,
                A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
                  ¬ ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
              intro ℓ' h1 h2
              have hno0 := hnoDupShr ℓ' h1 h2
              have hbor_rem' : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h_borrow = some (.borrowMut ℓ v_r) := hbor_rem
              have hloan_1rem' : ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h_loan = some (.loanMut ℓ τ) := by
                rw [State.lookup_of_update_disjoint hdisj.symm hupd₁_rem₁, hloan_rem]
              have huniq_bor_rem : h_borrow.UniqueAbsIn ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
              have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
                (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
              have h_abs_eq : ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).abs = ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs := by
                simp only [State.removeAbs, hu1_abs]
              have huniq_loan_rem : h_loan.UniqueAbsIn ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId) := by
                have h_eq : h_loan.UniqueAbsIn ((Ω_l.removeAbs A₀.absId |>.removeAbs A₁.absId).pushAbs A) ↔
                    h_loan.UniqueAbsIn (Ω_l.removeAbs A₀.absId |>.removeAbs A₁.absId) :=
                  Hole.uniqueAbsIn_pushAbsList_of_ne_absId (As := [A]) hne_list
                have hu' := huniq_loan
                rw [h_eq] at hu'
                unfold Hole.UniqueAbsIn State.UniqueAbsAt at hu' ⊢
                rwa [h_abs_eq]
              have hv_ls : v_r.countLoanShr ℓ' = 0 := Val.countLoanShr_of_canEndMutBor hvalid ℓ'
              have hadd_ls := valHoleAdditive_countLoanShr ℓ'
              have hz0 : IsZeroOf (Val.countLoanShr ℓ') ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                isZeroOf_countLoanShr_iff.mpr hno0
              have hz₁ : IsZeroOf (Val.countLoanShr ℓ') ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                (IsZeroOf.iff_of_update_eq hadd_ls hbor_rem' hupd₁_rem₁ huniq_bor_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz0
              have hz₂ : IsZeroOf (Val.countLoanShr ℓ') ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                (IsZeroOf.iff_of_update_eq hadd_ls hloan_1rem' hupd₂_rem₁ huniq_loan_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz₁
              exact isZeroOf_countLoanShr_iff.mp hz₂
            have huniq_l : h_loan.UniqueAbsIn Ω_l := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan
            obtain ⟨ρ'_l, happly_l⟩ := ApplyReorgEndMutEnv.exists_of_wf hS_l Ω'_l h_loan τ hbor_l
            have hs_l : IsZeroOrOneEndMutBorrowEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
              Or.inr ⟨Ω₁_l, Ω'_l, h_loan, h_borrow, ℓ, τ, v_r, ρ'_l,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, happly_l,
                hsize_r, hplain_abs, huniq_l, hty_l, rfl⟩
            have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
            have hstep_m : StateRelMEnv 1 (S_l.stepTo Ω'_l ρ'_l)
                (S_l.stepTo (((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
                  (applyMergeAbsHLLC A₀ A₁ A ρ'_l)) :=
              StateRelMEnv.mergeAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hA₀' hA₁' hne (.mk hmerge)
                huniq₀' huniq₁' hfreshAbs' hnoDupShr' hnoDupMut'
            have ha_ne_A₀ : a ≠ A₀.absId := fun heq => hne_loan_A₀ (by simp [hr_loan, HoleRoot.absId?, heq])
            have ha_ne_A₁ : a ≠ A₁.absId := fun heq => hne_loan_A₁ (by simp [hr_loan, HoleRoot.absId?, heq])
            have ha_ne_A : a ≠ A.absId := fun heq => hne_A
              (by rw [Hole.absId?_eq_root_absId?]; simp [hr_loan, HoleRoot.absId?, heq])
            have hne_root_of : ∀ b, b ≠ a → ∀ idx', h_loan.root ≠ .abs b idx' := fun b hba idx' hr' => by
              rw [hr_loan] at hr'; injection hr' with e _; exact hba e.symm
            have hnotmp'_l : ρ'_l.NoTmpVars := hS'_l.toRhoWF.no_tmp
            refine ⟨_, hs_l, hstep_m.trans_zero_right (StateRelMEnv.of_wf_sym_abs rfl
              (hstep_m.preserves_wf hS'_l) hS'_r
              (fun σ _ => by
                dsimp [EnvState.stepTo]
                rw [(applyMergeAbsHLLC_lookup?_eq A₀ A₁ A hnotmp'_l hnotmp'_l (fun _ => rfl)).1 σ,
                    happly_l.lookup?_symVar, happly_r.lookup?_symVar,
                    (applyMergeAbsHLLC_lookup?_eq A₀ A₁ A hS_l.toRhoWF.no_tmp hS_l.toRhoWF.no_tmp (fun _ => rfl)).1 σ])
              (fun B hB f₀ f₁ hf₀ hf₁ => ?_))⟩
            dsimp [EnvState.stepTo] at hB hf₀ hf₁
            by_cases hbA : B.absId = A.absId
            · rw [hbA, applyMergeAbsHLLC_lookup?_self A₀ A₁ A hnotmp'_l hS_l.toRhoWF.no_tmp
                    (happly_l.lookup?_backVar_of_ne (hne_root_of A₀.absId ha_ne_A₀.symm))
                    (happly_l.lookup?_backVar_of_ne (hne_root_of A₁.absId ha_ne_A₁.symm))] at hf₀
              rw [hbA, happly_r.lookup?_backVar_of_ne (hne_root_of A.absId ha_ne_A.symm)] at hf₁
              rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
            · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
              rcases hB with hB_rem | rfl
              · simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB_rem
                have hb0 : B.absId ≠ A₀.absId := hB_rem.1.2
                have hb1 : B.absId ≠ A₁.absId := hB_rem.2
                unfold applyMergeAbsHLLC at hf₀
                simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hbA, ↓reduceIte,
                  HLLCEnv.lookup?_erase, mt backVar_inj.mp hb1, mt backVar_inj.mp hb0] at hf₀
                by_cases hba : B.absId = a
                · rw [hba] at hf₀ hf₁
                  have hfind_m : ∀ Ω₀ : State,
                      (((Ω₀.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).findAbs? a = Ω₀.findAbs? a := by
                    intro Ω₀
                    change (((Ω₀.removeAbs A₀.absId).removeAbs A₁.absId).pushAbsList [A]).findAbs? a = _
                    rw [findAbs?_pushAbsList_ne _ [A]
                          (fun C hC => by simp only [List.mem_singleton] at hC; subst hC; exact ha_ne_A.symm),
                        State.findAbs?_removeAbs_ne _ ha_ne_A₁,
                        State.findAbs?_removeAbs_ne _ ha_ne_A₀]
                  have hback_eq := ApplyReorgEndMutEnv.lookup?_backVar_eq_of_loansMut_eq
                    hS_l hS_r hbor_l hnotInAbs happly_l happly_r hr_loan hr_loan rfl
                    (Val.hasPlainTy_iff.mp hplain_v).1
                    (fun σ _ => ((applyMergeAbsHLLC_lookup?_eq A₀ A₁ A hS_l.toRhoWF.no_tmp
                      hS_l.toRhoWF.no_tmp (fun _ => rfl)).1 σ).symm)
                    (by
                      dsimp [S_r, EnvState.stepTo]; unfold applyMergeAbsHLLC
                      simp [HLLCEnv.lookup?_set, mt backVar_inj.mp ha_ne_A,
                        HLLCEnv.lookup?_erase, mt backVar_inj.mp ha_ne_A₁, mt backVar_inj.mp ha_ne_A₀])
                    (by dsimp [S_r]; rw [hfind_m Ω_l])
                    (by rw [hfind_m Ω'_l])
                    (fun _ _ h₁ h₂ => by dsimp [S_r] at h₂; rw [hfind_m Ω_l, h₁] at h₂; cases h₂; rfl)
                    (fun _ _ h₁ h₂ => by rw [hfind_m Ω'_l, h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩)
                  rw [hback_eq, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
                · rw [happly_l.lookup?_backVar_of_ne (hne_root_of B.absId hba)] at hf₀
                  rw [happly_r.lookup?_backVar_of_ne (hne_root_of B.absId hba)] at hf₁
                  unfold applyMergeAbsHLLC at hf₁
                  simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hbA, ↓reduceIte,
                    HLLCEnv.lookup?_erase, mt backVar_inj.mp hb1, mt backVar_inj.mp hb0] at hf₁
                  rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
              · exact False.elim (hbA rfl)
        · have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          have heq_A : h_loan.absId? = some A.absId := Classical.not_not.mp hne_A
          exact endMutBorrow_comm_mergeAbs_eq hS_l hA₀ hA₁ hne (.mk hmerge) huniq₀ huniq₁ hfreshAbs
            hnoDupShr hnoDupMut hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r
            (hplain_abs h_in) huniq_loan heq_A hty_r
  | @freshMutLoan S_l Ω₁ h_m v_m ℓ_m τ_m u hv?_m ρ'_m hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty_m =>
    have hS_r := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty_m).preserves_wf hS_l
    exact endMutBorrow_comm_freshMutLoan hS_l hS_r
      ⟨hnotInShr, hnotInAbs, hfreshLoan, v_m, Ω₁, hlook, hupd, hfreshAnon, hsize, eqUpToRegions_stateValTy_iff.mp hty_m, rfl⟩
      (fun σ => ((href.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h_m v_m τ_m _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _))).symm)
      (fun b => ((href.lookup?_backVar b).trans ((initFreshMutLoanRootEnv_lookup?_backVar h_m v_m τ_m _ b).trans
        (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u b).symm _))).symm) hstep
  | @freshSharedLoan S_l Ω_r h_s v_s ℓ_s hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact endMutBorrow_comm_freshSharedLoan hS_l hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hstep
  | @reborrowMutBorrow S_l Ω₁ h_m ℓ₀ ℓ₁ v_m τ_m u hv?_m hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty_m =>
    exact endMutBorrow_comm_reborrowMutBorrow hS_l hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty_m hstep
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v_sl v_keep v_fresh splits absId regions hv? hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact endMutBorrow_comm_reborrowSharedLoan hS_l hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | @absEndSharedLoan S_l Ω_r h_a ℓ_a v_a hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact endMutBorrow_comm_absEndSharedLoan hS_l hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
  | @absEndDupSharedBorrow S_l A ℓ_d τ₁ τ₂ pre suf hA hvals hloan_d huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v_r, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize_r, hplain_abs, huniq_loan, hty_r, rfl⟩
    · exact ⟨S_l, .inl rfl, .absEndDupSharedBorrow hA hvals hloan_d huniq⟩
    · exact endMutBorrow_comm_absEndDupSharedBorrow hS_l hA hvals hloan_d huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize_r hplain_abs huniq_loan hty_r
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v_sb v_keep v_fresh splits absId regions hv? hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact endMutBorrow_comm_reborrowSharedBorrow hS_l hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | @botCongr S_l Ω_r h_c τ₁ τ₂ hlook hupd hty_c huniq =>
    exact endMutBorrow_comm_atomicCongr_m hS_l hlook hupd huniq Val.isAtomic_bot
      (fun _ _ => by rintro ⟨⟩) (fun _ _ => by rintro ⟨⟩) rfl (fun _ => rfl)
      (sizeof_eq_of_eqUpToRegions hty_c.symm) hty_c.symm rfl rfl
      (fun hl hu hq => StateRelMEnv.botCongr hl hu hty_c hq) hstep
  | @borrowCongr S_l Ω_r h_c ℓ_c τ₁ τ₂ v₁ v₂ hv hlook hupd hty_c huniq =>
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact endMutBorrow_comm_atomicCongr_m hS_l hlook hupd huniq (Val.isAtomic_borrowShr ℓ_c)
        (fun _ _ => by rintro ⟨⟩) (fun _ _ => by rintro ⟨⟩) rfl (fun _ => rfl)
        rfl (.ref 0 0 hty_c.symm) rfl rfl
        (fun hl hu hq => StateRelMEnv.borrowCongr (Or.inl ⟨rfl, rfl⟩) hl hu hty_c hq) hstep
    · exact endMutBorrow_comm_atomicCongr_m hS_l hlook hupd huniq (Val.isAtomic_borrowRes ℓ_c)
        (fun _ _ => by rintro ⟨⟩) (fun _ _ => by rintro ⟨⟩) rfl (fun h => by cases h)
        rfl (.refMut 0 0 hty_c.symm) rfl rfl
        (fun hl hu hq => StateRelMEnv.borrowCongr (Or.inr ⟨rfl, rfl⟩) hl hu hty_c hq) hstep

theorem endMutBorrow_step_m {m : Nat} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF)
    (hrel : StateRelMEnv m S_l S_r)
    (hstep : IsZeroOrOneEndMutBorrowEnv S_r S'_r) :
    ∃ m' S'_l, m' ≤ m ∧ IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelMEnv m' S'_l S'_r := by
  obtain ⟨S'_l, hs_l, hrel'⟩ := endMutBorrow_step_m_eq hS_l hrel hstep
  exact ⟨m, S'_l, Nat.le_refl m, hs_l, hrel'⟩

theorem endMutBorrow_step {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hstep : IsZeroOrOneEndMutBorrowEnv S_r S'_r) :
    ∃ S'_l, IsZeroOrOneEndMutBorrowEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  obtain ⟨m, hrel_m⟩ := hrel.to_stateRelMEnv
  obtain ⟨S'_l, hs_l, hrel'_m⟩ := endMutBorrow_step_m_eq hS_l hrel_m hstep
  exact ⟨S'_l, hs_l, hrel'_m.to_stateRelEnv⟩

theorem ReorgEnv.endMutBorrow_r2l_m
    {m : Nat} {S_l S_r : EnvState} {Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hrel : StateRelMEnv m S_l S_r)
    (hloan : S_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : S_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : S_r.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv S_r.Ω Ω'_r h_loan h_borrow ℓ τ v S_r.ρ ρ'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn S_r.Ω)
    (hty : EqUpToRegions (stateValTy S_r.Ω v) τ) :
    ∃ m' S'_l, m' ≤ m ∧ ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelMEnv m' S'_l (S_r.stepTo Ω'_r ρ'_r) := by
  have hstep : IsZeroOrOneEndMutBorrowEnv S_r (S_r.stepTo Ω'_r ρ'_r) :=
    Or.inr ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize, hplain_abs, huniq_loan, hty, rfl⟩
  obtain ⟨S'_l, hstep_l, hrel'⟩ := endMutBorrow_step_m_eq hS_l hrel hstep
  exact ⟨m, S'_l, Nat.le_refl m, hstep_l.toReorgEnv, hrel'⟩

theorem ReorgEnv.endMutBorrow_r2l
    {S_l S_r : EnvState} {Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hloan : S_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : S_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : S_r.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv S_r.Ω Ω'_r h_loan h_borrow ℓ τ v S_r.ρ ρ'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn S_r.Ω)
    (hty : EqUpToRegions (stateValTy S_r.Ω v) τ) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r ρ'_r) := by
  have hstep : IsZeroOrOneEndMutBorrowEnv S_r (S_r.stepTo Ω'_r ρ'_r) :=
    Or.inr ⟨Ω₁_r, Ω'_r, h_loan, h_borrow, ℓ, τ, v, ρ'_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, happly_r, hsize, hplain_abs, huniq_loan, hty, rfl⟩
  obtain ⟨S'_l, hstep_l, hrel'⟩ := endMutBorrow_step hS_l hrel hstep
  exact ⟨S'_l, hstep_l.toReorgEnv, hrel'⟩

end LeanDev.LLBCSharp
