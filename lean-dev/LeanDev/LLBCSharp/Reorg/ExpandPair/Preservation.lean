import LeanDev.LLBCSharp.Reorg.ExpandPair.Helpers
import LeanDev.LLBCSharp.Reorg.ExpandPair.Reborrow

namespace LeanDev.LLBCSharp

theorem expandPair_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF)
    (hrel_orig : StateRelEnv S_l S_r)
    (hm : MoveValueRel h_mv u τ_mv S_l.Ω S_r.Ω)
    (hsym_eq : ∀ s, S_r.ρ.lookup? (symVar s) = S_l.ρ.lookup? (symVar s))
    (hback_eq : ∀ a, S_r.ρ.lookup? (backVar a) = S_l.ρ.lookup? (backVar a))
    (hstep : IsZeroOrOneExpandPairEnv S_r S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact ⟨S_l, Or.inl rfl, hrel_orig⟩
  · change S_r.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change S_r.Ω.FreshSym σ₀ at hfresh₀
    change S_r.Ω.FreshSym σ₁ at hfresh₁
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := (hsym_eq σ).symm.trans hlook_ρ
    have hbot_guard : ∀ vh, (Val.sym σ (.pair τ₀ τ₁)).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hl
      cases heq
    have hsize_w : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).sizeof = (Val.sym σ (.pair τ₀ τ₁)).sizeof := by
      simp [Val.sizeof, Ty.sizeof]
    have houter_w : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).hasOuterLoan = Bool.false ∨
        (Val.sym σ (.pair τ₀ τ₁)).hasOuterLoan = Bool.true :=
      Or.inl (by simp [Val.hasOuterLoan])
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ :=
      hm.step_pullback hlook hupd hbot_guard hsize_w houter_w
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      Or.inr ⟨Ω'_l, h.replaceIdRoot (.unnamed u) h_mv, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁,
        hlook_l, hlook_ρ_l, hm.freshSym hfresh₀, hm.freshSym hfresh₁, hne, hupd_l, hm.uniqueAbsIn huniq, rfl⟩
    have hs_r : IsZeroOrOneExpandPairEnv S_r (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    refine ⟨S'_l, hs_l, hm'.toStateRelEnv (ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv)
      (ReorgEnv.preserves_wf (hrel_orig.preserves_wf hS_l) hs_r.toReorgEnv)
      (fun s _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)⟩
    · dsimp only [S'_l, EnvState.stepTo]
      by_cases h1 : s = σ₁
      · subst s; simp
      · by_cases h0 : s = σ₀
        · subst s; simp [mt symVar_inj.mp h1]
        · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, hsym_eq s]
    · dsimp only [S'_l, EnvState.stepTo] at hf₀ hf₁
      simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar _ B.absId).symm, ↓reduceIte, hback_eq B.absId] at hf₀ hf₁
      rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

theorem expandPair_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF)
    (hrel_orig : StateRelEnv S_l S_r)
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u S_l.Ω S_r.Ω)
    (hsym_eq : ∀ s, S_r.ρ.lookup? (symVar s) = S_l.ρ.lookup? (symVar s))
    (hback_eq : ∀ a, S_r.ρ.lookup? (backVar a) = S_l.ρ.lookup? (backVar a))
    (hstep : IsZeroOrOneExpandPairEnv S_r S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact ⟨S_l, Or.inl rfl, hrel_orig⟩
  · change S_r.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change S_r.Ω.FreshSym σ₀ at hfresh₀
    change S_r.Ω.FreshSym σ₁ at hfresh₁
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := (hsym_eq σ).symm.trans hlook_ρ
    have hne_u : h ≠ .id (.unnamed u) := by
      intro heq; subst h
      obtain ⟨_, _, _, v_m, Ω₁, _, _, _, _, _, hΩ_eq⟩ := hm
      have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ_m v_m)
      rw [hΩ_eq, hlook_u] at hlook; cases hlook
    have hlm_guard : ∀ vh, (Val.sym σ (.pair τ₀ τ₁)).lookup vh = some (.loanMut ℓ_m τ_m) →
        vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
      intro vh hl
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hl
      cases heq
    have hsize_w : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).sizeof = (Val.sym σ (.pair τ₀ τ₁)).sizeof := by
      simp [Val.sizeof, Ty.sizeof]
    have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ_m = Bool.false := by
      simp [Val.containsLoan]
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ :=
      hm.step_pullback hlook hupd hne_u hlm_guard hsize_w hw_noLoan
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      Or.inr ⟨Ω'_l, h.unwrapIdBorrowMut (.unnamed u) h_m, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁,
        hlook_l, hlook_ρ_l, hm.freshSym hfresh₀, hm.freshSym hfresh₁, hne, hupd_l, hm.uniqueAbsIn huniq, rfl⟩
    have hs_r : IsZeroOrOneExpandPairEnv S_r (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    refine ⟨S'_l, hs_l, hm'.toStateRelEnv (ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv)
      (ReorgEnv.preserves_wf (hrel_orig.preserves_wf hS_l) hs_r.toReorgEnv)
      (fun s _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)⟩
    · dsimp only [S'_l, EnvState.stepTo]
      by_cases h1 : s = σ₁
      · subst s; simp
      · by_cases h0 : s = σ₀
        · subst s; simp [mt symVar_inj.mp h1]
        · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, hsym_eq s]
    · dsimp only [S'_l, EnvState.stepTo] at hf₀ hf₁
      simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar _ B.absId).symm, ↓reduceIte, hback_eq B.absId] at hf₀ hf₁
      rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

theorem State.FreshSym.of_set_none {Ω : State} {u : Unnamed} {v : Val} {σ : SymId}
    (hfresh_u : Ω (.unnamed u) = none)
    (hfresh : (Ω.set (.unnamed u) v).FreshSym σ) : Ω.FreshSym σ := by
  rintro (⟨id', w, hg, hc⟩ | hA)
  · by_cases hid : id' = .unnamed u
    · subst hid; rw [hfresh_u] at hg; cases hg
    · exact hfresh (Or.inl ⟨id', w, by rw [State.set_ne Ω _ hid, hg], hc⟩)
  · exact hfresh (Or.inr hA)

theorem BorrowMutTagRel.freshSym {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {Ω_l Ω₁ : State} {σ : SymId}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ Ω_l Ω₁) (hf₁ : Ω₁.FreshSym σ) : Ω_l.FreshSym σ := by
  obtain ⟨huniq_m, _, v_m, hlook_m, hupd_m, _⟩ := hm
  have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  have hcon_no : (Val.borrowMut ℓ₁ v_m).containsSym σ = Bool.false :=
    hf₁.containsSym_false_of_lookup hlook_m₁
  have hu : (Val.borrowMut ℓ₀ v_m).containsSym σ = Bool.false := by
    simpa [Val.containsSym] using hcon_no
  have huniq_cnt := Hole.uniqueAbsIn_iff_countP.mp huniq_m
  exact State.FreshSym.of_lookup_false_update hlook_m hupd_m hu huniq_cnt hf₁

theorem expandPair_comm_reborrowMutBorrow
    {S_l S'_r : EnvState} {Ω₁ : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ : Ty} {u : Unnamed}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook_m : S_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd_m : S_l.Ω.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfresh_u : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_m v_m hv?)
    (hsize_m : v_m.sizeof = τ.sizeof)
    (huniq_m : h_m.UniqueAbsIn S_l.Ω)
    (hty_m : EqUpToRegions (stateValTy S_l.Ω v_m) τ)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let v_bor := Val.borrowMut ℓ₀ (.loanMut ℓ₁ τ)
  let S_r := S_l.stepTo (Ω₁.set (.unnamed u) v_bor) (S_l.ρ.setOpt (anonVar u) hv?)
  have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ S_l.Ω Ω₁ :=
    ⟨huniq_m, hfreshLoan, v_m, hlook_m, hupd_m, hsize_m, eqUpToRegions_stateValTy_iff.mp hty_m⟩
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.reborrowMutBorrow hlook_m hfreshLoan hupd_m hfresh_u heval hsize_m huniq_m hty_m⟩
  · have hS_r : S_r.WF :=
      (StateRelEnv.reborrowMutBorrow hlook_m hfreshLoan hupd_m hfresh_u heval hsize_m huniq_m hty_m).preserves_wf hS_l
    have hs_r : IsZeroOrOneExpandPairEnv S_r (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    have hS'_r : (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)).WF :=
      ReorgEnv.preserves_wf hS_r hs_r.toReorgEnv
    change (Ω₁.set (.unnamed u) v_bor).lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change (Ω₁.set (.unnamed u) v_bor).FreshSym σ₀ at hfresh₀
    change (Ω₁.set (.unnamed u) v_bor).FreshSym σ₁ at hfresh₁
    change (Ω₁.set (.unnamed u) v_bor).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      dsimp only [S_r, EnvState.stepTo] at hlook_ρ
      rwa [HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?] at hlook_ρ
    have hroot : h.root ≠ .id (.unnamed u) := by
      intro hr
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h
      rw [hr, Hole.ofRoot] at heq
      have hl_u : (Ω₁.set (.unnamed u) v_bor).lookup (.id (.unnamed u)) = some v_bor :=
        State.set_self Ω₁ (.unnamed u) v_bor
      have hl : v_bor.lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have := hlook; rw [heq, State.lookup_append hl_u] at this; exact this
      have hcon : v_bor.containsSym σ = Bool.true :=
        Val.containsSym_of_lookup hl (by simp [Val.containsSym])
      revert hcon; simp [v_bor, Val.containsSym]
    have hlook₁ : Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rwa [State.lookup_set_ne_root Ω₁ v_bor hroot] at hlook
    rw [State.update_set_ne_root Ω₁ v_bor _ hroot] at hupd
    obtain ⟨Ω'₁, hupd₁, rfl⟩ := Option.map_eq_some_iff.mp hupd
    have hnot_pref : ¬ h.IsPrefixOf h_m := by
      intro hp
      obtain ⟨vh, heq_m⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
      rw [heq_m, State.lookup_append hlook₁ vh] at hlook_m₁
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_m₁
      cases heq
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ :=
      hm.step_pullback hlook₁ hupd₁ hnot_pref (by simp [Val.sizeof, Ty.sizeof]) (by simp [Val.containsLoan])
    have hfresh_u' : Ω'₁ (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd₁ hroot, hfresh_u]
    have hfresh₀_l : S_l.Ω.FreshSym σ₀ := hm.freshSym (State.FreshSym.of_set_none hfresh_u hfresh₀)
    have hfresh₁_l : S_l.Ω.FreshSym σ₁ := hm.freshSym (State.FreshSym.of_set_none hfresh_u hfresh₁)
    have huniq_l : h.UniqueAbsIn S_l.Ω :=
      (Hole.uniqueAbsIn_iff_of_update hupd_m).mpr ((Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) v_bor).mp huniq)
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
    have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    obtain ⟨huniq_m', hfresh₁', v'_m, hlook_m', hupd_m', hsize_m', hty_m'⟩ := hm'
    obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h_m fun ℓ' hc =>
      containsBorrowShrRes_of_lookup hlook_m' (by simpa [Val.containsBorrowShrRes] using hc)
    have hrel_reb : StateRelEnv S'_l (S'_l.stepTo (Ω'₁.set (.unnamed u) v_bor) (S'_l.ρ.setOpt (anonVar u) hv?')) :=
      StateRelEnv.reborrowMutBorrow hlook_m' hfresh₁' hupd_m' hfresh_u' heval' hsize_m' huniq_m'
        (eqUpToRegions_stateValTy_iff.mpr hty_m')
    refine ⟨S'_l, hs_l, hrel_reb.trans (StateRelEnv.of_wf_sym_abs rfl (hrel_reb.preserves_wf hS'_l) hS'_r
      (fun s _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
    · dsimp only [S'_l, S_r, EnvState.stepTo]
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u s).symm hv?']
      by_cases h1 : s = σ₁
      · subst s; simp
      · by_cases h0 : s = σ₀
        · subst s; simp [mt symVar_inj.mp h1]
        · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u s).symm hv?]
    · dsimp only [S'_l, S_r, EnvState.stepTo] at hf₀ hf₁
      simp only [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm,
        HLLCEnv.lookup?_set, (symVar_ne_backVar _ B.absId).symm, ↓reduceIte] at hf₀ hf₁
      rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

theorem Val.substLoan_eq_sym {v : Val} {ℓ_new ℓ_old : Loan} {σ : SymId} {τ : Ty}
    (h : v.substLoan ℓ_new ℓ_old = .sym σ τ) : v = .sym σ τ := by
  cases v <;> simp [Val.substLoan] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem expandPair_comm_freshSharedBorrow
    {S_l S'_r : EnvState} {h_s : Hole} {ℓ : Loan} {v : Val} {τ_b : Ty} {u : Unnamed}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook_s : S_l.lookup h_s = some (.loanShr ℓ v))
    (hfreshAnon : S_l (.unnamed u) = none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_s v hv?)
    (hty : EqUpToRegions v.ty τ_b)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ_b)) (S_l.ρ.setOpt (anonVar u) hv?)) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let v_bor : Val := .borrowShr ℓ τ_b
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) v_bor) (S_l.ρ.setOpt (anonVar u) hv?)
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.freshSharedBorrow hlook_s hfreshAnon heval hty⟩
  · have hS_r : S_r.WF :=
      (StateRelEnv.freshSharedBorrow hlook_s hfreshAnon heval hty).preserves_wf hS_l
    have hs_r : IsZeroOrOneExpandPairEnv S_r (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    have hS'_r : (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)).WF :=
      ReorgEnv.preserves_wf hS_r hs_r.toReorgEnv
    change S_l.Ω.lookup h_s = some (.loanShr ℓ v) at hlook_s
    change S_l.Ω (.unnamed u) = none at hfreshAnon
    change (S_l.Ω.set (.unnamed u) v_bor).lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change (S_l.Ω.set (.unnamed u) v_bor).FreshSym σ₀ at hfresh₀
    change (S_l.Ω.set (.unnamed u) v_bor).FreshSym σ₁ at hfresh₁
    change (S_l.Ω.set (.unnamed u) v_bor).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      dsimp only [S_r, EnvState.stepTo] at hlook_ρ
      rwa [HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?] at hlook_ρ
    have hroot : h.root ≠ .id (.unnamed u) := by
      intro hr
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h
      rw [hr, Hole.ofRoot] at heq
      have hl_u : (S_l.Ω.set (.unnamed u) v_bor).lookup (.id (.unnamed u)) = some v_bor :=
        State.set_self S_l.Ω (.unnamed u) v_bor
      have hl : v_bor.lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have := hlook; rw [heq, State.lookup_append hl_u] at this; exact this
      obtain ⟨_, heq_at⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl
      cases heq_at
    have hlook_l : S_l.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rwa [State.lookup_set_ne_root S_l.Ω v_bor hroot] at hlook
    rw [State.update_set_ne_root S_l.Ω v_bor _ hroot] at hupd
    obtain ⟨Ω'_l, hupd_l, rfl⟩ := Option.map_eq_some_iff.mp hupd
    have hfresh₀_l : S_l.Ω.FreshSym σ₀ := State.FreshSym.of_set_none hfreshAnon hfresh₀
    have hfresh₁_l : S_l.Ω.FreshSym σ₁ := State.FreshSym.of_set_none hfreshAnon hfresh₁
    have huniq_l : h.UniqueAbsIn S_l.Ω := (Hole.uniqueAbsIn_set h S_l.Ω (.unnamed u) v_bor).mp huniq
    have hfreshAnon' : Ω'_l (.unnamed u) = none := by
      rw [State.update_apply_ne_root hupd_l hroot, hfreshAnon]
    have hex : ∃ v'_l, Ω'_l.lookup h_s = some (.loanShr ℓ v'_l) ∧ v'_l.ty = v.ty := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_l (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_s with
        ⟨vh, heq⟩ | hdisj
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · rw [Hole.append] at heq; subst h; rw [hlook_s] at hlook_l; cases hlook_l
        · rw [heq, State.lookup_append hlook_s, Val.lookup_prepend] at hlook_l
          cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_l <;> try contradiction
          obtain ⟨v'_l, hv_upd, _⟩ := Val.update_lookup_self v vh' hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          have hw_upd : (Val.loanShr ℓ v).update (Hole.ValHole.prepend .loanShr vh')
              (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some (.loanShr ℓ v'_l) := by
            rw [Val.update_prepend]; simp [hv_upd]
          rw [heq, State.update_append hlook_s _ hw_upd] at hupd_l
          exact ⟨v'_l, State.lookup_of_update hupd_l, Val.update_ty_eq hlook_l hv_upd rfl⟩
      · exact ⟨v, by rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook_s], rfl⟩
    obtain ⟨v'_l, hl', hty_eq⟩ := hex
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
    have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h_s fun ℓ' hc =>
      containsBorrowShrRes_of_lookup hl' (by simpa [Val.containsBorrowShrRes] using hc)
    have hrel_fsb : StateRelEnv S'_l (S'_l.stepTo (Ω'_l.set (.unnamed u) v_bor) (S'_l.ρ.setOpt (anonVar u) hv?')) :=
      StateRelEnv.freshSharedBorrow hl' hfreshAnon' heval' (hty_eq ▸ hty)
    refine ⟨S'_l, hs_l, hrel_fsb.trans (StateRelEnv.of_wf_sym_abs rfl (hrel_fsb.preserves_wf hS'_l) hS'_r
      (fun s _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
    · dsimp only [S'_l, S_r, EnvState.stepTo]
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u s).symm hv?']
      by_cases h1 : s = σ₁
      · subst s; simp
      · by_cases h0 : s = σ₀
        · subst s; simp [mt symVar_inj.mp h1]
        · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u s).symm hv?]
    · dsimp only [S'_l, S_r, EnvState.stepTo] at hf₀ hf₁
      simp only [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm,
        HLLCEnv.lookup?_set, (symVar_ne_backVar _ B.absId).symm, ↓reduceIte] at hf₀ hf₁
      rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

theorem expandPair_comm_substLoan
    {S_l S'_r : EnvState} {ℓ_new ℓ_old : Loan}
    (hfresh : S_l.FreshLoan ℓ_new)
    (hvalid : S_l.ValidSubstLoan ℓ_old)
    (hstep : IsZeroOrOneExpandPairEnv (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.substLoan hfresh hvalid⟩
  · change S_l.Ω.FreshLoan ℓ_new at hfresh
    change S_l.Ω.ValidSubstLoan ℓ_old at hvalid
    have hlook_sub : (S_l.Ω.substLoan ℓ_new ℓ_old).lookup h = some (.sym σ (.pair τ₀ τ₁)) := hlook
    rw [State.lookup_substLoan] at hlook_sub
    obtain ⟨v, hlook_l, heq_v⟩ := Option.map_eq_some_iff.mp hlook_sub
    have heq_sym := Val.substLoan_eq_sym heq_v
    subst v
    have hw_subst : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).substLoan ℓ_new ℓ_old =
        Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁) := by rfl
    have hupd_sub : (S_l.Ω.substLoan ℓ_new ℓ_old).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r := hupd
    rw [← hw_subst, State.update_substLoan] at hupd_sub
    obtain ⟨Ω'_l, hupd_l, rfl⟩ := Option.map_eq_some_iff.mp hupd_sub
    have hfresh₀_l : S_l.Ω.FreshSym σ₀ := State.FreshSym.substLoan_iff.mp hfresh₀
    have hfresh₁_l : S_l.Ω.FreshSym σ₁ := State.FreshSym.substLoan_iff.mp hfresh₁
    have huniq_l : h.UniqueAbsIn S_l.Ω := (Hole.uniqueAbsIn_substLoan ℓ_new ℓ_old).mp huniq
    have hfresh' : Ω'_l.FreshLoan ℓ_new :=
      State.FreshLoan.of_update hfresh hupd_l (by simp [Val.containsLoan])
    have hvalid' : Ω'_l.ValidSubstLoan ℓ_old :=
      State.ValidSubstLoan.of_update_eq hvalid hlook_l hupd_l huniq_l rfl rfl rfl rfl
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    exact ⟨S'_l,
      Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩,
      StateRelEnv.substLoan (S_l := S'_l) hfresh' hvalid'⟩


private theorem applyAbsPermHLLC_lookup?_symVar (A : RegionAbs) (vals' : List Val) (ρ : HLLCEnv) (s : SymId) :
    (applyAbsPermHLLC A vals' ρ).lookup? (symVar s) = ρ.lookup? (symVar s) := by
  unfold applyAbsPermHLLC
  simp [symVar_ne_backVar s A.absId]

private theorem applyAbsPermHLLC_congr {A₁ A₂ : RegionAbs} {vals₁' vals₂' : List Val} (ρ : HLLCEnv)
    (hid : A₁.absId = A₂.absId)
    (hl : A₁.loansMutTyped = A₂.loansMutTyped)
    (hb : A₁.borrowsMutTyped = A₂.borrowsMutTyped)
    (hl' : ({ A₁ with vals := vals₁' } : RegionAbs).loansMutTyped =
           ({ A₂ with vals := vals₂' } : RegionAbs).loansMutTyped)
    (hb' : ({ A₁ with vals := vals₁' } : RegionAbs).borrowsMutTyped =
           ({ A₂ with vals := vals₂' } : RegionAbs).borrowsMutTyped) :
    applyAbsPermHLLC A₁ vals₁' ρ = applyAbsPermHLLC A₂ vals₂' ρ := by
  unfold RegionAbs.loansMutTyped at hl hl'
  unfold RegionAbs.borrowsMutTyped at hb hb'
  simp only [applyAbsPermHLLC, RegionAbs.loansMutTyped, RegionAbs.borrowsMutTyped, hid, hl, hb, hl', hb']

private theorem findAbs?_expandPair_invariance {Ω Ω' : State} {a : AbsId} {B B' : RegionAbs}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hB : Ω.findAbs? a = some B)
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
    (hB' : Ω'.findAbs? a = some B') :
    B'.loansMutTyped = B.loansMutTyped ∧ B'.borrowsMutTyped = B.borrowsMutTyped := by
  by_cases hroot : h.root.absId? = some a
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id _ => rw [hr] at hroot; cases hroot
    | abs b idx =>
      rw [hr] at hroot; injection hroot with hb_eq; subst b
      have hBid : B.absId = a := (State.mem_abs_of_findAbs? hB).2; subst a
      have heq_h : h = Hole.append (.abs B.absId idx) vh := by rw [h_eq, hr, Hole.ofRoot]
      rw [heq_h, State.lookup_abs_append hB idx vh] at hlook
      cases hget : B.vals[idx]? with
      | none => rw [hget] at hlook; cases hlook
      | some u =>
        rw [hget] at hlook
        obtain ⟨u', hu_upd, _⟩ := Val.update_lookup_self u vh hlook (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
        rw [heq_h, State.update_abs_append hB idx vh hget hu_upd] at hupd
        injection hupd with hΩ'_eq; subst Ω'
        rw [State.findAbs?_updateAbsVals_self hB] at hB'
        injection hB' with hB'_eq; subst B'
        obtain ⟨_, _, hlt, hbt, _⟩ := RegionAbs.set_expandPair_invariance B hget hlook hu_upd
        exact ⟨hlt, hbt⟩
  · rw [State.findAbs?_of_update_ne_root_absId hroot hupd, hB] at hB'
    injection hB' with hB'_eq; subst B'; exact ⟨rfl, rfl⟩

theorem expandPair_comm_absPerm
    {S_l S'_r : EnvState} {A : RegionAbs} {vals' : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals')
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPairEnv (S_l.permAbsVals A vals') S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  let S_r := S_l.permAbsVals A vals'
  change Ω_l.findAbs? A.absId = some A at hA
  change Ω_l.UniqueAbsAt A.absId at huniq
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.absPerm hA hperm huniq⟩
  · have hS_r : S_r.WF := (StateRelEnv.absPerm hA hperm huniq).preserves_wf hS_l
    have hs_r : IsZeroOrOneExpandPairEnv S_r (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
    have hS'_r : (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)).WF :=
      ReorgEnv.preserves_wf hS_r hs_r.toReorgEnv
    let Ω_r := Ω_l.updateAbsVals A.absId vals'
    change Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change Ω_r.FreshSym σ₀ at hfresh₀
    change Ω_r.FreshSym σ₁ at hfresh₁
    change Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
    change h.UniqueAbsIn Ω_r at huniq_h
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      dsimp only [S_r, EnvState.permAbsVals, EnvState.stepTo] at hlook_ρ
      rwa [applyAbsPermHLLC_lookup?_symVar] at hlook_ρ
    have hA_r : Ω_r.findAbs? A.absId = some { A with vals := vals' } :=
      State.findAbs?_updateAbsVals_self hA vals'
    have hperm' : ({ A with vals := vals' } : RegionAbs).vals.Perm A.vals := hperm.symm
    obtain ⟨h_l, habs_eq, _, _, _, _, hlook_l_r, hupd_rel⟩ :=
      State.lookup_update_of_perm_absVals hA_r hperm' hlook
    have hΩ_l_eq : Ω_r.updateAbsVals A.absId A.vals = Ω_l := by
      change (Ω_l.updateAbsVals A.absId vals').updateAbsVals A.absId A.vals = Ω_l
      rw [State.updateAbsVals_updateAbsVals, State.updateAbsVals_self_of_findAbs? hA huniq]
    rw [hΩ_l_eq] at hlook_l_r
    obtain ⟨A₁, vals₁', hA₁_upd, hperm₁, hupd_l_eq⟩ := hupd_rel (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) Ω'_r hupd
    rw [hΩ_l_eq] at hupd_l_eq
    let Ω'_l := Ω'_r.updateAbsVals A.absId vals₁'
    have hupd_l : Ω_l.update h_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := hupd_l_eq
    have hfresh₀_l : Ω_l.FreshSym σ₀ := by
      rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hfresh₀ (Or.inl ⟨id, v, hg, hc⟩)
      · by_cases hB_id : (B.absId == A.absId) = Bool.true
        · have hBeq : B = A := State.UniqueAbsAt.eq_of_findAbs? huniq hA B hB hB_id
          have : ∃ w ∈ vals', w.containsSym σ₀ = Bool.true := by
            rw [hBeq] at hc
            simp only [RegionAbs.containsSym, List.any_eq_true] at hc
            obtain ⟨w, hw, hwc⟩ := hc
            exact ⟨w, hperm.mem_iff.mp hw, hwc⟩
          obtain ⟨w, hw, hwc⟩ := this
          have hA_r_mem : ({ A with vals := vals' } : RegionAbs) ∈ Ω_r.abs :=
            (State.mem_abs_of_findAbs? hA_r).1
          have hc_r : ({ A with vals := vals' } : RegionAbs).containsSym σ₀ = Bool.true := by
            simp only [RegionAbs.containsSym, List.any_eq_true]
            exact ⟨w, hw, hwc⟩
          exact hfresh₀ (Or.inr ⟨{ A with vals := vals' }, hA_r_mem, hc_r⟩)
        · have hB_ne_id : B.absId ≠ A.absId := by
            intro h; apply hB_id; simp [h]
          have hB_r : B ∈ Ω_r.abs := by
            simp only [Ω_r, State.updateAbsVals, List.mem_map]
            refine ⟨B, hB, ?_⟩
            have : (B.absId == A.absId) = false := beq_false_of_ne hB_ne_id
            simp [this]
          exact hfresh₀ (Or.inr ⟨B, hB_r, hc⟩)
    have hfresh₁_l : Ω_l.FreshSym σ₁ := by
      rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hfresh₁ (Or.inl ⟨id, v, hg, hc⟩)
      · by_cases hB_id : (B.absId == A.absId) = Bool.true
        · have hBeq : B = A := State.UniqueAbsAt.eq_of_findAbs? huniq hA B hB hB_id
          have : ∃ w ∈ vals', w.containsSym σ₁ = Bool.true := by
            rw [hBeq] at hc
            simp only [RegionAbs.containsSym, List.any_eq_true] at hc
            obtain ⟨w, hw, hwc⟩ := hc
            exact ⟨w, hperm.mem_iff.mp hw, hwc⟩
          obtain ⟨w, hw, hwc⟩ := this
          have hA_r_mem : ({ A with vals := vals' } : RegionAbs) ∈ Ω_r.abs :=
            (State.mem_abs_of_findAbs? hA_r).1
          have hc_r : ({ A with vals := vals' } : RegionAbs).containsSym σ₁ = Bool.true := by
            simp only [RegionAbs.containsSym, List.any_eq_true]
            exact ⟨w, hw, hwc⟩
          exact hfresh₁ (Or.inr ⟨{ A with vals := vals' }, hA_r_mem, hc_r⟩)
        · have hB_ne_id : B.absId ≠ A.absId := by
            intro h; apply hB_id; simp [h]
          have hB_r : B ∈ Ω_r.abs := by
            simp only [Ω_r, State.updateAbsVals, List.mem_map]
            refine ⟨B, hB, ?_⟩
            have : (B.absId == A.absId) = false := beq_false_of_ne hB_ne_id
            simp [this]
          exact hfresh₁ (Or.inr ⟨B, hB_r, hc⟩)
    have huniq_l : h_l.UniqueAbsIn Ω_l := by
      unfold Hole.UniqueAbsIn at huniq_h ⊢
      rw [habs_eq]
      cases habs : h.absId? with
      | none => trivial
      | some a =>
        rw [habs] at huniq_h
        dsimp only at huniq_h ⊢
        rwa [State.uniqueAbsAt_updateAbsVals] at huniq_h
    have huniq_r : Ω'_r.UniqueAbsAt A.absId := by
      unfold State.UniqueAbsAt
      rw [State.countP_absId_eq_of_update A.absId hupd]
      exact (State.uniqueAbsAt_updateAbsVals Ω_l A.absId vals' A.absId).mpr huniq
    have hA₁_id : A₁.absId = A.absId := (State.mem_abs_of_findAbs? hA₁_upd).2
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      Or.inr ⟨Ω'_l, h_l, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l_r, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
    have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    let A_new : RegionAbs := { A₁ with vals := vals₁' }
    have hfind_upd : Ω'_l.findAbs? A.absId = some A_new :=
      State.findAbs?_updateAbsVals_self hA₁_upd vals₁'
    have huniq_upd : Ω'_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω'_r A.absId vals₁' A.absId).mpr huniq_r
    have hfind_upd' : S'_l.findAbs? A_new.absId = some A_new := by
      change Ω'_l.findAbs? A₁.absId = some A_new
      rw [hA₁_id]; exact hfind_upd
    have huniq_upd' : S'_l.UniqueAbsAt A_new.absId := by
      change Ω'_l.UniqueAbsAt A₁.absId
      rw [hA₁_id]; exact huniq_upd
    have hperm_step : StateRelEnv S'_l (S'_l.permAbsVals A_new A₁.vals) :=
      StateRelEnv.absPerm hfind_upd' hperm₁.symm huniq_upd'
    have hupd_eq : Ω'_l.updateAbsVals A_new.absId A₁.vals = Ω'_r := by
      change (Ω'_r.updateAbsVals A.absId vals₁').updateAbsVals A₁.absId A₁.vals = Ω'_r
      rw [hA₁_id, State.updateAbsVals_updateAbsVals]
      have hA₁_upd' : Ω'_r.findAbs? A₁.absId = some A₁ := by rw [hA₁_id]; exact hA₁_upd
      have huniq_r' : Ω'_r.UniqueAbsAt A₁.absId := by rw [hA₁_id]; exact huniq_r
      have h_self := State.updateAbsVals_self_of_findAbs? hA₁_upd' huniq_r'
      rwa [hA₁_id] at h_self
    obtain ⟨hlt_l, hbt_l⟩ := findAbs?_expandPair_invariance hA hlook_l_r hupd_l hfind_upd
    obtain ⟨hlt_r, hbt_r⟩ := findAbs?_expandPair_invariance hA_r hlook hupd hA₁_upd
    have hcongr := applyAbsPermHLLC_congr (A₁ := A_new) (A₂ := A) S'_l.ρ hA₁_id hlt_l hbt_l hlt_r hbt_r
    refine ⟨S'_l, hs_l, hperm_step.trans (StateRelEnv.of_wf_sym_abs hupd_eq (hperm_step.preserves_wf hS'_l) hS'_r
      (fun s _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
    · dsimp only [EnvState.permAbsVals, EnvState.stepTo, S'_l, S_r]
      rw [applyAbsPermHLLC_lookup?_symVar]
      by_cases h1 : s = σ₁
      · subst s; simp
      · by_cases h0 : s = σ₀
        · subst s; simp [mt symVar_inj.mp h1]
        · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, applyAbsPermHLLC_lookup?_symVar]
    · dsimp only [EnvState.permAbsVals, EnvState.stepTo, S_r] at hf₀ hf₁
      simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar _ B.absId).symm, ↓reduceIte] at hf₁
      rw [hcongr, applyAbsPermHLLC_lookup?_eq A vals' hS'_l.no_tmp hS_l.no_tmp
        (by simp [S'_l, (symVar_ne_backVar _ A.absId).symm]) B.absId] at hf₀
      rw [applyAbsPermHLLC_lookup?_eq A vals' hS_l.no_tmp hS_l.no_tmp rfl B.absId] at hf₁
      by_cases hB : B.absId = A.absId
      · simp only [hB, ↓reduceIte] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _
      · simp only [hB, ↓reduceIte, S'_l, EnvState.stepTo, HLLCEnv.lookup?_set,
          (symVar_ne_backVar _ B.absId).symm] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

theorem State.FreshSym.of_removeAbs_empty {Ω : State} {A : RegionAbs} {σ : SymId}
    (hA : Ω.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : Ω.UniqueAbsAt A.absId)
    (hfresh : (Ω.removeAbs A.absId).FreshSym σ) :
    Ω.FreshSym σ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · by_cases hB_id : (B.absId == A.absId) = Bool.true
    · have hBeq : B = A := State.UniqueAbsAt.eq_of_findAbs? huniq hA B hB hB_id
      subst hBeq
      simp [RegionAbs.containsSym, hempty] at hcon
    · have hB_ne : (B.absId != A.absId) = Bool.true := by
        simp [bne, hB_id]
      have hB_mem : B ∈ (Ω.removeAbs A.absId).abs := by
        simp only [State.removeAbs, List.mem_filter, hB, hB_ne, and_self]
      exact hfresh (Or.inr ⟨B, hB_mem, hcon⟩)

theorem expandPair_comm_clearAbs
    {S_l S'_r : EnvState} {A : RegionAbs}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId))) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  let S_r := S_l.stepTo (Ω_l.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId))
  change Ω_l.findAbs? A.absId = some A at hA
  change Ω_l.UniqueAbsAt A.absId at huniq
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.clearAbs hA hempty huniq⟩
  · have hS_r : S_r.WF := (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS_l
    have hs_r : IsZeroOrOneExpandPairEnv S_r (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
    have hS'_r : (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)).WF :=
      ReorgEnv.preserves_wf hS_r hs_r.toReorgEnv
    change (Ω_l.removeAbs A.absId).lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change (Ω_l.removeAbs A.absId).FreshSym σ₀ at hfresh₀
    change (Ω_l.removeAbs A.absId).FreshSym σ₁ at hfresh₁
    change (Ω_l.removeAbs A.absId).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
    change h.UniqueAbsIn (Ω_l.removeAbs A.absId) at huniq_h
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      dsimp only [S_r, EnvState.stepTo] at hlook_ρ
      rwa [HLLCEnv.lookup?_erase, ite_eq_right (symVar_ne_backVar σ A.absId)] at hlook_ρ
    have hne_A : h.root.absId? ≠ some A.absId :=
      Hole.root_absId?_ne_of_lookup_removeAbs hlook
    have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rw [← State.lookup_removeAbs_ne_root Ω_l hne_A]; exact hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
    have hupd_rem := State.update_removeAbs_ne_root hne_A hupd_l
    rw [hupd] at hupd_rem
    injection hupd_rem with hΩ'_eq
    subst Ω'_r
    have hfresh₀_l : Ω_l.FreshSym σ₀ := State.FreshSym.of_removeAbs_empty hA hempty huniq hfresh₀
    have hfresh₁_l : Ω_l.FreshSym σ₁ := State.FreshSym.of_removeAbs_empty hA hempty huniq hfresh₁
    have huniq_l : h.UniqueAbsIn Ω_l := by
      unfold Hole.UniqueAbsIn State.UniqueAbsAt at huniq_h ⊢
      cases habs : h.absId? with
      | none => trivial
      | some a =>
        rw [habs] at huniq_h
        dsimp only at huniq_h ⊢
        have hne_a : a ≠ A.absId := by
          intro heq; subst a
          rw [Hole.absId?_eq_root_absId?] at habs
          exact hne_A habs
        have hcnt : (Ω_l.removeAbs A.absId).abs.countP (fun B => B.absId == a) =
            Ω_l.abs.countP (fun B => B.absId == a) := by
          simp only [State.removeAbs, List.countP_filter]
          apply List.countP_congr
          intro B _
          by_cases hB : B.absId == a
          · simp only [hB, Bool.true_and]
            have hEq_b : B.absId = a := eq_of_beq hB
            have : (B.absId != A.absId) = Bool.true := by rw [hEq_b]; exact bne_iff_ne.mpr hne_a
            simp [this]
          · simp [hB]
        rw [hcnt] at huniq_h
        exact huniq_h
    let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
    have hs_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
      Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
    have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv
    have hA' : S'_l.findAbs? A.absId = some A := by
      change Ω'_l.findAbs? A.absId = some A
      rw [State.findAbs?_of_update_ne_root_absId hne_A hupd_l, hA]
    have huniq' : S'_l.UniqueAbsAt A.absId := by
      change Ω'_l.UniqueAbsAt A.absId
      unfold State.UniqueAbsAt
      rw [State.countP_absId_eq_of_update A.absId hupd_l]
      exact huniq
    have hrel_clr : StateRelEnv S'_l (S'_l.stepTo (Ω'_l.removeAbs A.absId) (S'_l.ρ.erase (backVar A.absId))) :=
      StateRelEnv.clearAbs hA' hempty huniq'
    refine ⟨S'_l, hs_l, hrel_clr.trans (StateRelEnv.of_wf_sym_abs rfl (hrel_clr.preserves_wf hS'_l) hS'_r
      (fun s _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
    · dsimp only [S'_l, S_r, EnvState.stepTo]
      rw [HLLCEnv.lookup?_erase, ite_eq_right (symVar_ne_backVar s A.absId)]
      by_cases h1 : s = σ₁
      · subst s; simp
      · by_cases h0 : s = σ₀
        · subst s; simp [mt symVar_inj.mp h1]
        · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, HLLCEnv.lookup?_erase, symVar_ne_backVar s A.absId]
    · dsimp only [S'_l, S_r, EnvState.stepTo] at hf₀ hf₁
      simp only [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_set,
        (symVar_ne_backVar _ B.absId).symm, ↓reduceIte] at hf₀ hf₁
      by_cases hB : backVar B.absId = backVar A.absId
      · simp [hB] at hf₁
      · simp only [hB, ↓reduceIte] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

private theorem canTakeImmBor_update {v w v' : Val} {vh : ValHole}
    (hv : v.canTakeImmBor = Bool.true)
    (hw : w.canTakeImmBor = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.canTakeImmBor = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | sym _ _ | borrowShr _ _ | borrowRes _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.update] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd; cases δ₀ <;> simp at hupd
  | bot _ | loanMut _ _ | ignored _ =>
    simp [Val.canTakeImmBor] at hv
  | borrowMut _ v₀ ih | loanShr _ v₀ ih | left v₀ _ ih | right v₀ _ ih =>
    simp only [Val.canTakeImmBor] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.update] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simp [Val.canTakeImmBor, ih hv hupd₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.update] at hupd; subst hupd; exact hw
    · rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        simp [Val.canTakeImmBor, ih₀ hv.1 hupd₀, hv.2]
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        simp [Val.canTakeImmBor, hv.1, ih₁ hv.2 hupd₁]

theorem expandPair_comm_freshSharedLoan
    {S_l S'_r : EnvState} {Ω_r : State} {h_s : Hole} {v_s : Val} {ℓ : Loan}
    (hlook_s : S_l.lookup h_s = some v_s)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd_s : S_l.Ω.update h_s (.loanShr ℓ v_s) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v_s ≠ .loanShr ℓ₀ w)
    (huniq_s : h_s.UniqueAbsIn S_l.Ω)
    (hnotStepShr : ∀ h', h_s ≠ .step h' .loanShr)
    (hcan : v_s.canTakeImmBor = Bool.true)
    (hstep : IsZeroOrOneExpandPairEnv (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  change Ω_l.lookup h_s = some v_s at hlook_s
  change Ω_l.FreshLoan ℓ at hfreshLoan
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.freshSharedLoan hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s hnotStepShr hcan⟩
  · change Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) at hlook_ρ
    change Ω_r.FreshSym σ₀ at hfresh₀
    change Ω_r.FreshSym σ₁ at hfresh₁
    change Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
    change h.UniqueAbsIn Ω_r at huniq
    have hlook_s_r : Ω_r.lookup h_s = some (.loanShr ℓ v_s) := State.lookup_of_update hupd_s
    have hatom : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hlook_s_r with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · rw [Hole.append] at heq; subst heq
        rw [hlook_s_r] at hlook; cases hlook
      · rw [heq, State.lookup_append hlook_s_r, Val.lookup_prepend] at hlook
        cases δ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
        obtain ⟨v'_s, hv_upd, hv_look⟩ :=
          Val.update_lookup_self v_s vh' hlook (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
        have hlook_l_in : Ω_l.lookup (h_s.append vh') = some (.sym σ (.pair τ₀ τ₁)) := by
          rw [State.lookup_append hlook_s, hlook]
        obtain ⟨Ω'_l, hupd_s_v', _⟩ := State.update_lookup_self hlook_s v'_s
        have hupd_l : Ω_l.update (h_s.append vh') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
          rw [State.update_append hlook_s vh' hv_upd, hupd_s_v']
        have hlook'_s : Ω'_l.lookup h_s = some v'_s := State.lookup_of_update hupd_s_v'
        obtain ⟨Ω'_target, hupd'_s, _⟩ := State.update_lookup_self hlook'_s (.loanShr ℓ v'_s)
        have hw_upd : (Val.loanShr ℓ v_s).update (Hole.ValHole.prepend .loanShr vh') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
            some (.loanShr ℓ v'_s) := by
          rw [Val.update_prepend]
          simp [hv_upd]
        have hupd_r_eq : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = Ω_r.update h_s (.loanShr ℓ v'_s) := by
          rw [heq]
          exact State.update_append hlook_s_r (Hole.ValHole.prepend .loanShr vh') hw_upd
        rw [hupd_r_eq] at hupd
        have hupd_r_idem := State.update_idem hupd_s (.loanShr ℓ v'_s)
        have hupd'_l_idem := State.update_idem hupd_s_v' (.loanShr ℓ v'_s)
        have hΩ'_eq : Ω'_target = Ω'_r := by
          rw [hupd'_l_idem, ← hupd_r_idem, hupd] at hupd'_s
          cases hupd'_s
          rfl
        subst hΩ'_eq
        have hnotLoanShr' : ∀ ℓ₀ w, v'_s ≠ .loanShr ℓ₀ w := by
          intro ℓ₀ w hw
          rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', vh'', rfl⟩
          · simp only [Val.update, Option.some.injEq] at hv_upd; rw [← hv_upd] at hw; cases hw
          · rw [Val.update_prepend] at hv_upd
            cases δ' <;> cases v_s <;> simp at hv_upd
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · exact hnotLoanShr _ _ rfl
        have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ = Bool.false := by
          simp [Val.containsLoan]
        have hfreshLoan' : Ω'_l.FreshLoan ℓ :=
          State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
        have huniq'_s : h_s.UniqueAbsIn Ω'_l := huniq_s.of_update hupd_l
        have huniq_l : (h_s.append vh').UniqueAbsIn Ω_l := by
          have hroot_eq : (h_s.append vh').root = h.root := by
            rw [heq, Hole.root_append, Hole.root_append]
          have habs_eq : (h_s.append vh').absId? = h.absId? := by
            simp only [Hole.absId?_eq_root_absId?, hroot_eq]
          have hu := (Hole.uniqueAbsIn_iff_of_update hupd_s).mpr huniq
          unfold Hole.UniqueAbsIn at hu ⊢
          rw [habs_eq]
          exact hu
        have hfresh₀_l : Ω_l.FreshSym σ₀ :=
          State.FreshSym.of_lookup_false_update hlook_s hupd_s
            (by simpa [Val.containsSym] using hfresh₀.containsSym_false_of_lookup hlook_s_r)
            (Hole.uniqueAbsIn_iff_countP.mp huniq_s) hfresh₀
        have hfresh₁_l : Ω_l.FreshSym σ₁ :=
          State.FreshSym.of_lookup_false_update hlook_s hupd_s
            (by simpa [Val.containsSym] using hfresh₁.containsSym_false_of_lookup hlook_s_r)
            (Hole.uniqueAbsIn_iff_countP.mp huniq_s) hfresh₁
        have hcan' : v'_s.canTakeImmBor = Bool.true := canTakeImmBor_update hcan rfl hv_upd
        let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
        exact ⟨S'_l,
          Or.inr ⟨Ω'_l, h_s.append vh', σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l_in, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩,
          StateRelEnv.freshSharedLoan (S_l := S'_l) hlook'_s hfreshLoan' hupd'_s hnotLoanShr' huniq'_s hnotStepShr hcan'⟩
    · have hdisj' : h_s.Disjoint h := hdisj.symm
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_s, hlook]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_s hupd_l
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_s : Ω'_l.lookup h_s = some v_s := by
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook_s]
      have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ = Bool.false := by
        simp [Val.containsLoan]
      have hfreshLoan' : Ω'_l.FreshLoan ℓ :=
        State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
      have huniq'_s : h_s.UniqueAbsIn Ω'_l := huniq_s.of_update hupd_l
      have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd_s).mpr huniq
      have hfresh₀_l : Ω_l.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_s hupd_s
          (by simpa [Val.containsSym] using hfresh₀.containsSym_false_of_lookup hlook_s_r)
          (Hole.uniqueAbsIn_iff_countP.mp huniq_s) hfresh₀
      have hfresh₁_l : Ω_l.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_s hupd_s
          (by simpa [Val.containsSym] using hfresh₁.containsSym_false_of_lookup hlook_s_r)
          (Hole.uniqueAbsIn_iff_countP.mp huniq_s) hfresh₁
      let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
      exact ⟨S'_l,
        Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩,
        StateRelEnv.freshSharedLoan (S_l := S'_l) hlook'_s hfreshLoan' hc₂ hnotLoanShr huniq'_s hnotStepShr hcan⟩

theorem expandPair_comm_absEndSharedLoan
    {S_l S'_r : EnvState} {Ω_r : State} {h_a : Hole} {ℓ : Loan} {v : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : S_l.lookup h_a = some (.loanShr ℓ v))
    (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
    (hupd_a : S_l.Ω.update h_a v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq_a : h_a.UniqueAbsIn S_l.Ω)
    (hstep : IsZeroOrOneExpandPairEnv (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  change Ω_l.lookup h_a = some (.loanShr ℓ v) at hlook_a
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a⟩
  · change Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) at hlook_ρ
    change Ω_r.FreshSym σ₀ at hfresh₀
    change Ω_r.FreshSym σ₁ at hfresh₁
    change Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
    change h.UniqueAbsIn Ω_r at huniq
    have hlook_a_r : Ω_r.lookup h_a = some v := State.lookup_of_update hupd_a
    have hatom : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hlook_a_r with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hlook_a_r] at hlook
      obtain ⟨v', hv_upd, hv_look⟩ :=
        Val.update_lookup_self v vh hlook (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      have hw_upd : (Val.loanShr ℓ v).update (Hole.ValHole.prepend .loanShr vh) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
          some (.loanShr ℓ v') := by
        rw [Val.update_prepend]
        simp [hv_upd]
      have hlook_l_in : Ω_l.lookup (h_a.append (Hole.ValHole.prepend .loanShr vh)) = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [State.lookup_append hlook_a, Val.lookup_prepend]
        simp [Val.lookup, hlook]
      obtain ⟨Ω'_l, hupd_a_v', _⟩ := State.update_lookup_self hlook_a (.loanShr ℓ v')
      have hupd_l : Ω_l.update (h_a.append (Hole.ValHole.prepend .loanShr vh)) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
        rw [State.update_append hlook_a (Hole.ValHole.prepend .loanShr vh) hw_upd, hupd_a_v']
      have hlook'_a : Ω'_l.lookup h_a = some (.loanShr ℓ v') := State.lookup_of_update hupd_a_v'
      obtain ⟨Ω'_target, hupd'_a, _⟩ := State.update_lookup_self hlook'_a v'
      have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ = Bool.false := by
        simp [Val.containsLoan]
      have hfreshLoan' : Ω'_r.FreshLoan ℓ :=
        State.FreshLoan.of_update hfreshLoan hupd hw_noLoan
      have hupd_r_eq : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = Ω_r.update h_a v' := by
        rw [heq]
        exact State.update_append hlook_a_r vh hv_upd
      rw [hupd_r_eq] at hupd
      have hupd_r_idem := State.update_idem hupd_a v'
      have hupd'_l_idem := State.update_idem hupd_a_v' v'
      have hΩ'_eq : Ω'_target = Ω'_r := by
        rw [hupd'_l_idem, ← hupd_r_idem, hupd] at hupd'_a
        cases hupd'_a
        rfl
      subst hΩ'_eq
      have hw_noBor : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsBorrowShrRes ℓ = Bool.false := by
        simp [Val.containsBorrowShrRes]
      have hnoBor' : ¬ Ω'_l.containsBorrowShrRes ℓ :=
        State.not_containsBorrowShrRes_of_update hnoBor hupd_l hw_noBor
      have huniq'_a : h_a.UniqueAbsIn Ω'_l := huniq_a.of_update hupd_l
      have huniq_l : (h_a.append (Hole.ValHole.prepend .loanShr vh)).UniqueAbsIn Ω_l := by
        have hroot_eq : (h_a.append (Hole.ValHole.prepend .loanShr vh)).root = h.root := by
          rw [heq, Hole.root_append, Hole.root_append]
        have habs_eq : (h_a.append (Hole.ValHole.prepend .loanShr vh)).absId? = h.absId? := by
          simp only [Hole.absId?_eq_root_absId?, hroot_eq]
        have hu := (Hole.uniqueAbsIn_iff_of_update hupd_a).mpr huniq
        unfold Hole.UniqueAbsIn at hu ⊢
        rw [habs_eq]
        exact hu
      have hfresh₀_l : Ω_l.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_a hupd_a
          (by simpa [Val.containsSym] using hfresh₀.containsSym_false_of_lookup hlook_a_r)
          (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hfresh₀
      have hfresh₁_l : Ω_l.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_a hupd_a
          (by simpa [Val.containsSym] using hfresh₁.containsSym_false_of_lookup hlook_a_r)
          (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hfresh₁
      let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
      exact ⟨S'_l,
        Or.inr ⟨Ω'_l, h_a.append (Hole.ValHole.prepend .loanShr vh), σ, σ₀, σ₁, τ₀, τ₁,
          hv₀, hv₁, hlook_l_in, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩,
        StateRelEnv.absEndSharedLoan (S_l := S'_l) hinAbs hlook'_a hnoBor' hupd'_a hfreshLoan' huniq'_a⟩
    · have hdisj' : h_a.Disjoint h := hdisj.symm
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_a, hlook]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_a hupd_l
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_a : Ω'_l.lookup h_a = some (.loanShr ℓ v) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook_a]
      have hw_noBor : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsBorrowShrRes ℓ = Bool.false := by
        simp [Val.containsBorrowShrRes]
      have hnoBor' : ¬ Ω'_l.containsBorrowShrRes ℓ :=
        State.not_containsBorrowShrRes_of_update hnoBor hupd_l hw_noBor
      have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ = Bool.false := by
        simp [Val.containsLoan]
      have hfreshLoan' : Ω'_r.FreshLoan ℓ :=
        State.FreshLoan.of_update hfreshLoan hupd hw_noLoan
      have huniq'_a : h_a.UniqueAbsIn Ω'_l := huniq_a.of_update hupd_l
      have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd_a).mpr huniq
      have hfresh₀_l : Ω_l.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_a hupd_a
          (by simpa [Val.containsSym] using hfresh₀.containsSym_false_of_lookup hlook_a_r)
          (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hfresh₀
      have hfresh₁_l : Ω_l.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_a hupd_a
          (by simpa [Val.containsSym] using hfresh₁.containsSym_false_of_lookup hlook_a_r)
          (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hfresh₁
      let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
      exact ⟨S'_l,
        Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩,
        StateRelEnv.absEndSharedLoan (S_l := S'_l) hinAbs hlook'_a hnoBor' hc₂ hfreshLoan' huniq'_a⟩

private theorem getElem?_append_clear {α : Type} (pre suf : List α) (v : α) (idx : Nat) :
    (pre ++ [v] ++ suf)[if idx < pre.length then idx else idx + 1]? = (pre ++ suf)[idx]? := by
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    have hlen : idx < (pre ++ [v]).length := by simp; omega
    rw [List.getElem?_append_left hlen, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [ite_eq_right hlt]
    have hle₁ : (pre ++ [v]).length ≤ idx + 1 := by simp; omega
    have hle₂ : pre.length ≤ idx := by omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    have hsub : idx + 1 - (pre ++ [v]).length = idx - pre.length := by simp
    rw [hsub]

private theorem set_append_clear {α : Type} (pre suf : List α) (v u : α) (idx : Nat) :
    ∃ pre' suf',
      (pre ++ [v] ++ suf).set (if idx < pre.length then idx else idx + 1) u = pre' ++ [v] ++ suf' ∧
      (pre ++ suf).set idx u = pre' ++ suf' := by
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    refine ⟨pre.set idx u, suf, ?_, List.set_append_left idx u (s := pre) hlt⟩
    rw [List.append_assoc pre [v] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [ite_eq_right hlt]
    have hle₁ : (pre ++ [v]).length ≤ idx + 1 := by simp; omega
    have hle₂ : pre.length ≤ idx := by omega
    refine ⟨pre, suf.set (idx - pre.length) u, ?_, List.set_append_right idx u (s := pre) (t := suf) hle₂⟩
    have hrew := List.set_append_right (idx + 1) u (s := pre ++ [v]) (t := suf) hle₁
    simp only [List.length_append, List.length_singleton] at hrew
    have hsub : idx + 1 - (pre.length + 1) = idx - pre.length := by omega
    rw [hrew, hsub]

theorem expandPair_comm_absClearValue
    {S_l S'_r : EnvState} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPairEnv (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ suf)
  let S_r := S_l.stepTo Ω_r S_l.ρ
  change Ω_l.findAbs? A.absId = some A at hA
  change Ω_l.UniqueAbsAt A.absId at huniq
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.absClearValue hA hplain hvals huniq⟩
  · have hS_r : S_r.WF := (StateRelEnv.absClearValue hA hplain hvals huniq).preserves_wf hS_l
    change Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
    change S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) at hlook_ρ
    change Ω_r.FreshSym σ₀ at hfresh₀
    change Ω_r.FreshSym σ₁ at hfresh₁
    change Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
    change h.UniqueAbsIn Ω_r at huniq_h
    by_cases hnotAbs : h.insideAbs = Bool.false
    · exact ReorgEnv.expandPair_comm_abs_only hS_l hnotAbs hlook hlook_ρ hfresh₀ hfresh₁ hne hupd rfl
        (fun x σ₀' σ₁' => StateRelEnv.absClearValue
          (S_l := S_l.stepTo { x with abs := Ω_l.abs } ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
          hA hplain hvals huniq)
    · obtain ⟨σ₀', σ₁', hne', hfr₀'_l, hfr₁'_l, hfr₀'_r, hfr₁'_r, hfr₀'_r', hfr₁'_r'⟩ :=
        exists_fresh_sym_pair₃ Ω_l Ω_r Ω'_r
      let w' := Val.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)
      let ρ' := (S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁
      obtain ⟨Ω'_r_prime, hupd', _⟩ := State.update_lookup_self hlook w'
      obtain ⟨_, hrel_refine⟩ := StateRelEnv.expandPair_refine_wf hS_r hlook hlook_ρ hupd'
        hfr₀'_r hfr₁'_r hne' hfr₀'_r' hfr₁'_r' hfresh₀ hfresh₁ hne hupd huniq_h
      have hinAbs : h.insideAbs = Bool.true := by cases hc : h.insideAbs <;> simp_all
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
      cases hr : h.root with
      | id i => rw [h_eq, hr, Hole.ofRoot, Hole.insideAbs_append] at hinAbs; simp [Hole.insideAbs] at hinAbs
      | abs absId idx =>
        have heq_h : h = Hole.append (.abs absId idx) vh := by rw [h_eq, hr, Hole.ofRoot]
        have hroot_id : h.absId? = some absId := by rw [Hole.absId?_eq_root_absId?, hr, HoleRoot.absId?]
        by_cases heq_abs : absId = A.absId
        · subst absId
          have hlook_app : Ω_r.lookup (Hole.append (.abs A.absId idx) vh) = some (.sym σ (.pair τ₀ τ₁)) := by
            rwa [← heq_h]
          rw [State.lookup_abs_append_self hA] at hlook_app
          cases hu : (pre ++ suf)[idx]? with
          | none => rw [hu] at hlook_app; contradiction
          | some u =>
            rw [hu] at hlook_app; dsimp only at hlook_app
            let idx_l := if idx < pre.length then idx else idx + 1
            have hu_l : (pre ++ [v] ++ suf)[idx_l]? = some u := (getElem?_append_clear pre suf v idx).trans hu
            let h_l := Hole.append (.abs A.absId idx_l) vh
            have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
              rw [State.lookup_abs_append hA idx_l vh, hvals, hu_l]; exact hlook_app
            obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh hlook_app w'
            obtain ⟨pre', suf', hset_l, hset_r⟩ := set_append_clear pre suf v u' idx
            let Ω'_l := Ω_l.updateAbsVals A.absId (pre' ++ [v] ++ suf')
            have hupd_l : Ω_l.update h_l w' = some Ω'_l := by
              rw [State.update_abs_append hA idx_l vh (by rw [hvals]; exact hu_l) hu'_upd, hvals, hset_l]
            have hupd_r_eq : Ω_r.update h w' = some (Ω_l.updateAbsVals A.absId (pre' ++ suf')) := by
              rw [heq_h, State.update_abs_append_self hA _ idx vh hu hu'_upd, hset_r]
            rw [hupd'] at hupd_r_eq; injection hupd_r_eq with heq_r; subst heq_r
            have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [v] ++ suf' } :=
              State.findAbs?_updateAbsVals_self hA _
            have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
              unfold State.UniqueAbsAt at huniq ⊢; rw [State.countP_absId_eq_of_update A.absId hupd_l]; exact huniq
            have hrel_clr := StateRelEnv.absClearValue (S_l := S_l.stepTo Ω'_l ρ')
              (A := { A with vals := pre' ++ [v] ++ suf' }) hA'_l hplain rfl huniq'_l
            dsimp only [EnvState.stepTo, Ω'_l] at hrel_clr; rw [State.updateAbsVals_updateAbsVals] at hrel_clr
            have huniq_l : h_l.UniqueAbsIn Ω_l := by unfold Hole.UniqueAbsIn; rw [Hole.absId?_append]; exact huniq
            exact ⟨_, Or.inr ⟨Ω'_l, h_l, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfr₀'_l, hfr₁'_l, hne', hupd_l, huniq_l, rfl⟩,
              hrel_clr.trans hrel_refine⟩
        · have hne_abs : h.absId? ≠ some A.absId := by rw [hroot_id]; intro hc; injection hc with e; exact heq_abs e
          have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [← State.lookup_updateAbsVals_ne_absId (vals' := pre ++ suf) hne_abs, hlook]
          obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w'
          have hupd_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ suf) hne_abs hupd_l
          rw [hupd'] at hupd_r'; injection hupd_r' with heq_r; subst heq_r
          have hA'_l : Ω'_l.findAbs? A.absId = some A := by
            have hne_root : h.root.absId? ≠ some A.absId := by rwa [← Hole.absId?_eq_root_absId?]
            rw [State.findAbs?_of_update_ne_root_absId hne_root hupd_l, hA]
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            unfold State.UniqueAbsAt at huniq ⊢; rw [State.countP_absId_eq_of_update A.absId hupd_l]; exact huniq
          have hrel_clr := StateRelEnv.absClearValue (S_l := S_l.stepTo Ω'_l ρ') hA'_l hplain hvals huniq'_l
          have huniq_l : h.UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn at huniq_h ⊢; rw [hroot_id] at huniq_h ⊢; dsimp only at huniq_h ⊢
            rwa [State.uniqueAbsAt_updateAbsVals] at huniq_h
          exact ⟨_, Or.inr ⟨Ω'_l, h, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfr₀'_l, hfr₁'_l, hne', hupd_l, huniq_l, rfl⟩,
            hrel_clr.trans hrel_refine⟩

theorem expandPair_step {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hstep : IsZeroOrOneExpandPairEnv S_r S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  induction hrel generalizing S'_r with
  | refl _ =>
    exact ⟨S'_r, hstep, .refl S'_r⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    let S₀ : EnvState := { Ω := Ω, ρ := ρ₀ }
    let S₁ : EnvState := { Ω := Ω, ρ := ρ₁ }
    rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    · exact ⟨S₀, Or.inl rfl, .envEquiv hsym habs hlive htmp⟩
    · have hS₁ : S₁.WF := (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
      change Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
      change ρ₁.lookup? (symVar σ) = some (.pair hv₀ hv₁) at hlook_ρ
      have hnotFresh : ¬ Ω.FreshSym σ := fun hf => by
        have hc := hf.containsSym_false_of_lookup hlook; simp [Val.containsSym] at hc
      obtain ⟨_, hρ₀, hρ₁⟩ := hsym σ hnotFresh
      rw [hlook_ρ] at hρ₁; injection hρ₁ with hEq; subst hEq
      let S'_l := S₀.stepTo Ω'_r ((ρ₀.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
      let S'_r := S₁.stepTo Ω'_r ((ρ₁.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
      have hs_l : IsZeroOrOneExpandPairEnv S₀ S'_l :=
        Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hρ₀, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
      have hs_r : IsZeroOrOneExpandPairEnv S₁ S'_r :=
        Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
      refine ⟨S'_l, hs_l, StateRelEnv.of_wf_sym_abs rfl
        (ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv) (ReorgEnv.preserves_wf hS₁ hs_r.toReorgEnv)
        (fun s hnot_r => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_)⟩
      · dsimp only [S'_l, S'_r, EnvState.stepTo]
        by_cases h1 : s = σ₁
        · subst s; simp
        · by_cases h0 : s = σ₀
          · subst s; simp [mt symVar_inj.mp h1]
          · simp only [HLLCEnv.lookup?_set, mt symVar_inj.mp h1, mt symVar_inj.mp h0, ↓reduceIte]
            have hnot_l : ¬ Ω.FreshSym s := fun hf =>
              hnot_r (State.FreshSym.of_update hf hupd (by simp [Val.containsSym, h0, h1]))
            obtain ⟨hv_s, hs₀, hs₁⟩ := hsym s hnot_l
            rw [hs₀, hs₁]
      · dsimp only [S'_l, S'_r, EnvState.stepTo] at hf₀ hf₁
        simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar _ B.absId).symm, ↓reduceIte] at hf₀ hf₁
        obtain ⟨B₀, hB₀, hid_eq⟩ := EnvState.abs_of_update hupd hB
        obtain ⟨x₀, b₀, x₁, b₁, hb₀, hb₁, hceq⟩ := habs B₀ hB₀
        rw [← hid_eq, hf₀] at hb₀; rw [← hid_eq, hf₁] at hb₁
        injection hb₀ with e₀; injection hb₁ with e₁; rw [e₀, e₁]; exact hceq
  | trans h₁ h₂ ih₁ ih₂ =>
    have hS₁ := h₁.preserves_wf hS_l
    obtain ⟨S'_mid, hs_mid, hr₂⟩ := ih₂ hS₁ hstep
    obtain ⟨S'_l, hs_l, hr₁⟩ := ih₁ hS_l hs_mid
    exact ⟨S'_l, hs_l, .trans hr₁ hr₂⟩
  | @toSymbolic S_l Ω_r h_sym v_sym σ_s τ_s hv_sym hlook_sym hplain_sym hfresh_sym hupd_sym heval_sym hsize_sym hty_sym huniq_sym =>
    rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelEnv.toSymbolic hlook_sym hplain_sym hfresh_sym hupd_sym heval_sym hsize_sym hty_sym huniq_sym⟩
    · have huniq_cnt := Hole.uniqueAbsIn_iff_countP.mp huniq_sym
      have hu_l : h.UniqueAbsIn S_l.Ω := (Hole.uniqueAbsIn_iff_of_update hupd_sym).mpr huniq
      have huniq_h_cnt := Hole.uniqueAbsIn_iff_countP.mp hu_l
      exact ReorgEnv.expandPair_comm_toSymbolic hS_l
        hlook_sym hplain_sym hfresh_sym hupd_sym heval_sym hsize_sym hty_sym huniq_cnt huniq_h_cnt
        hlook hlook_ρ hfresh₀ hfresh₁ hne hupd
  | @moveValue S_l Ω₁ h_mv v_mv u τ_mv hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    exact expandPair_comm_moveValue hS_l
      (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty)
      ⟨hnotInBor, hnotInAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize,
        eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
      (fun s => (href.lookup?_symVar s).trans (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u s).symm hv?))
      (fun a => (href.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm hv?))
      hstep
  | @freshMutLoan S_l Ω₁ h_m v_m ℓ_m τ_m u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    exact expandPair_comm_freshMutLoan hS_l
      (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty)
      ⟨hnotInShr, hnotInAbs, hfreshLoan, v_m, Ω₁, hlook, hupd, hfreshAnon, hsize,
        eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
      (fun s => (href.lookup?_symVar s).trans ((initFreshMutLoanRootEnv_lookup?_symVar h_m v_m τ_m _ s).trans
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u s).symm hv?)))
      (fun a => (href.lookup?_backVar a).trans ((initFreshMutLoanRootEnv_lookup?_backVar h_m v_m τ_m _ a).trans
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm hv?)))
      hstep
  | @reborrowMutBorrow S_l Ω₁ h_m ℓ₀ ℓ₁ v_m τ_m u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    exact expandPair_comm_reborrowMutBorrow hS_l hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty hstep
  | @freshSharedBorrow S_l h_s ℓ v u τ_b hv? hlook_s hfreshAnon heval hty =>
    exact expandPair_comm_freshSharedBorrow hS_l hlook_s hfreshAnon heval hty hstep
  | @anonValue S_l u v_anon hv?_anon hfreshAnon hclear heval_anon =>
    rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelEnv.anonValue hfreshAnon hclear heval_anon⟩
    · exact ReorgEnv.expandPair_comm_anonValue hS_l hfreshAnon hclear heval_anon hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    exact expandPair_comm_substLoan hfresh hvalid hstep
  | @clearAbs S_l A hA hempty huniq =>
    exact expandPair_comm_clearAbs hS_l hA hempty huniq hstep
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    exact expandPair_comm_absClearValue hS_l hA hplain hvals huniq hstep
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    exact expandPair_comm_absDeconstructPair hS_l hA hvals hplain₀ hplain₁ huniq hstep
  | @absDeconstructSum S_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    exact expandPair_comm_absDeconstructSum hS_l hA hw hvals hplain huniq hstep
  | @absEndDupSharedBorrow S_l A ℓ τ_b₁ τ_b₂ pre suf hA hvals hloan huniq =>
    exact expandPair_comm_absEndDupSharedBorrow hA hvals hloan huniq hstep
  | @absPerm S_l A vals' hA hperm huniq =>
    exact expandPair_comm_absPerm hS_l hA hperm huniq hstep
  | @freshSharedLoan S_l Ω_r h_s v_s ℓ hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s hnotStepShr hcan =>
    exact expandPair_comm_freshSharedLoan hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s hnotStepShr hcan hstep
  | @absEndSharedLoan S_l Ω_r h_a ℓ v hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a =>
    exact expandPair_comm_absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a hstep
  | @toAbs S_l u v_u As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    exact expandPair_comm_toAbs hS_l hlook hsrc htoAbs hnodup hfresh hstep
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact expandPair_comm_mergeAbs hS_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hstep
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v_sl v_keep v_fresh splits absId regions hv? hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact expandPair_comm_reborrowSharedLoan hS_l hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v_sb v_keep v_fresh splits absId regions hv? hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact expandPair_comm_reborrowSharedBorrow hS_l hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | @botCongr S_l Ω_r h_c τ_c₁ τ_c₂ hlook_c hupd_c hty_c huniq_c =>
    let Ω_l := S_l.Ω
    change Ω_l.lookup h_c = some (.bot τ_c₁) at hlook_c
    rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelEnv.botCongr hlook_c hupd_c hty_c huniq_c⟩
    · change Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
      change S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) at hlook_ρ
      change Ω_r.FreshSym σ₀ at hfresh₀
      change Ω_r.FreshSym σ₁ at hfresh₁
      change Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
      change h.UniqueAbsIn Ω_r at huniq
      have hlook_c_r : Ω_r.lookup h_c = some (.bot τ_c₂) := State.lookup_of_update hupd_c
      have hdisj : h_c.Disjoint h := by
        rcases Hole.trichotomy_of_lookup_isAtomic hlook (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_c_r with
          ⟨vh, heq⟩ | hdisj
        · rw [heq, State.lookup_append hlook_c_r vh] at hlook
          obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook
          cases heq'
        · exact hdisj.symm
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj hupd_c, hlook]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_c hupd_l
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_c : Ω'_l.lookup h_c = some (.bot τ_c₁) := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_c]
      have hfresh₀_l : Ω_l.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_c hupd_c rfl
          (Hole.uniqueAbsIn_iff_countP.mp huniq_c) hfresh₀
      have hfresh₁_l : Ω_l.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_c hupd_c rfl
          (Hole.uniqueAbsIn_iff_countP.mp huniq_c) hfresh₁
      have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd_c).mpr huniq
      let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
      exact ⟨S'_l,
        Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩,
        StateRelEnv.botCongr (S_l := S'_l) hlook'_c hc₂ hty_c (huniq_c.of_update hupd_l)⟩
  | @borrowCongr S_l Ω_r h_c ℓ_c τ_c₁ τ_c₂ v₁_c v₂_c hv_c hlook_c hupd_c hty_c huniq_c =>
    let Ω_l := S_l.Ω
    change Ω_l.lookup h_c = some v₁_c at hlook_c
    rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
    · exact ⟨S_l, Or.inl rfl, StateRelEnv.borrowCongr hv_c hlook_c hupd_c hty_c huniq_c⟩
    · change Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook
      change S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) at hlook_ρ
      change Ω_r.FreshSym σ₀ at hfresh₀
      change Ω_r.FreshSym σ₁ at hfresh₁
      change Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd
      change h.UniqueAbsIn Ω_r at huniq
      have hlook_c_r : Ω_r.lookup h_c = some v₂_c := State.lookup_of_update hupd_c
      have hatom₂ : v₂_c.IsAtomic := by
        rcases hv_c with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Val.isAtomic_borrowShr ℓ_c
        · exact Val.isAtomic_borrowRes ℓ_c
      have hdisj : h_c.Disjoint h := by
        rcases Hole.trichotomy_of_lookup_isAtomic hlook (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_c_r with
          ⟨vh, heq⟩ | hdisj
        · rw [heq, State.lookup_append hlook_c_r vh] at hlook
          obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic hatom₂ hlook
          rcases hv_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases heq'
        · exact hdisj.symm
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj hupd_c, hlook]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_c hupd_l
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_c : Ω'_l.lookup h_c = some v₁_c := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_c]
      have hno₀ : v₁_c.containsSym σ₀ = Bool.false := by rcases hv_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      have hno₁ : v₁_c.containsSym σ₁ = Bool.false := by rcases hv_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      have hfresh₀_l : Ω_l.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_c hupd_c hno₀
          (Hole.uniqueAbsIn_iff_countP.mp huniq_c) hfresh₀
      have hfresh₁_l : Ω_l.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_c hupd_c hno₁
          (Hole.uniqueAbsIn_iff_countP.mp huniq_c) hfresh₁
      have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd_c).mpr huniq
      let S'_l := S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)
      exact ⟨S'_l,
        Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩,
        StateRelEnv.borrowCongr (S_l := S'_l) hv_c hlook'_c hc₂ hty_c (huniq_c.of_update hupd_l)⟩

theorem ReorgEnv.expandPair_r2l
    {S_l S_r : EnvState} {Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hlook : S_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ : S_r.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hfresh₀ : S_r.FreshSym σ₀)
    (hfresh₁ : S_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : S_r.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn S_r.Ω) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  have hstep : IsZeroOrOneExpandPairEnv S_r
      (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
    Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq, rfl⟩
  obtain ⟨S'_l, hs_l, hrel'⟩ := expandPair_step hS_l hrel hstep
  exact ⟨S'_l, hs_l.toReorgEnv, hrel'⟩

end LeanDev.LLBCSharp
